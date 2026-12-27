import Mathlib

namespace HqqShort
noncomputable section

open WeierstrassCurve Affine

variable {F L : Type*} [Field F] [Field L]

def C (d : F) : Affine F := ⟨0, 0, 0, -d^2, 0⟩

variable {d : F} {e : L}

lemma smooth (h : d ≠ 0) (h₂ : (2 : F) ≠ 0) : (C d).IsElliptic := by
  constructor
  rw [isUnit_iff_ne_zero, show (C d).Δ = (2*d)^6 by
    simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, C]
    ring]
  exact pow_ne_zero _ (mul_ne_zero h₂ h)

lemma on_curve {x y : F} (h : (C d).Nonsingular x y) : y^2 = x*(x^2-d^2) := by
  have he := (equation_iff _ _).mp h.1
  simp only [C, zero_mul, add_zero] at he
  linear_combination he

lemma mk_curve [(C d).IsElliptic] {x y : F} (h : y^2 = x*(x^2-d^2)) :
    (C d).Nonsingular x y := by
  rw [← (C d).equation_iff_nonsingular, equation_iff]
  simp only [C, zero_mul, add_zero]
  linear_combination h

@[simp] lemma ny (x y : F) : (C d).negY x y = -y := by simp [C, negY]

@[simp] lemma ax (x u l : F) : (C d).addX x u l = l^2-x-u := by simp [C, addX]

@[simp] lemma ay (x u y l : F) : (C d).addY x u y l = -(l*((l^2-x-u)-x)+y) := by
  simp only [addY, negAddY, ax, ny]

variable [DecidableEq F] [DecidableEq L]

lemma secant {x u y v : F} (hne : x ≠ u) :
    (C d).slope x u y v = (y-v)/(x-u) :=
  slope_of_X_ne hne

lemma tangent {x u y v : F} (hx : x = u) (hy : y ≠ -v) :
    (C d).slope x u y v = (3*x^2-d^2)/(2*y) := by
  rw [slope_of_Y_ne hx (by rwa [ny]), ny]
  simp only [C]
  congr 1 <;> ring

section Scale

variable (f : F →+* L) (w : L) (hw : w ≠ 0) (hd : e^2 = w^4 * f d ^ 2)

omit [DecidableEq F] [DecidableEq L] in
include hd in
lemma transformed [(C e).IsElliptic] {x y : F} (h : (C d).Nonsingular x y) :
    (C e).Nonsingular (w^2 * f x) (w^3 * f y) := by
  apply mk_curve
  rw [mul_pow, ← map_pow, on_curve h, map_mul, map_sub, map_pow, map_pow, hd]
  ring

omit [DecidableEq F] [DecidableEq L] in
include hw in
lemma vertical_iff (x u y v : F) :
    (w^2*f x = w^2*f u ∧ w^3*f y = (C e).negY (w^2*f u) (w^3*f v)) ↔
    (x = u ∧ y = (C d).negY u v) := by
  rw [ny, ny, ← mul_neg, ← map_neg, mul_right_inj' (pow_ne_zero 2 hw),
    mul_right_inj' (pow_ne_zero 3 hw), f.injective.eq_iff, f.injective.eq_iff]

include hw hd in
theorem scaled_slope {x u y v : F} (h : ¬(x = u ∧ y = (C d).negY u v)) :
    (C e).slope (w^2*f x) (w^2*f u) (w^3*f y) (w^3*f v) = w*f ((C d).slope x u y v) := by
  by_cases hx : x = u
  · have hy : y ≠ -v := fun hy => h ⟨hx, by rwa [ny]⟩
    have hy' : w^3*f y ≠ -(w^3*f v) := by
      rw [← mul_neg, ← map_neg, ne_eq, mul_right_inj' (pow_ne_zero 3 hw), f.injective.eq_iff]
      exact hy
    rw [tangent (congrArg (fun t => w^2*f t) hx) hy', tangent hx hy, hd, map_div₀,
      map_sub, map_mul, map_mul, map_pow, map_pow, map_ofNat, map_ofNat,
      show 3*(w^2*f x)^2-w^4*f d^2 = w^3*(w*(3*f x^2-f d^2)) by ring,
      show 2*(w^3*f y) = w^3*(2*f y) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 3 hw), mul_div_assoc]
  · have hx' : w^2*f x ≠ w^2*f u := by
      rw [ne_eq, mul_right_inj' (pow_ne_zero 2 hw), f.injective.eq_iff]
      exact hx
    rw [secant hx', secant hx, map_div₀, map_sub, map_sub, ← mul_sub, ← mul_sub,
      show w^3 = w^2*w by ring, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 hw), mul_div_assoc]

variable [(C e).IsElliptic]

def scalePoint (hd : e^2 = w^4 * f d ^ 2) : (C d).Point → (C e).Point
  | 0 => 0
  | .some x y h => .some (w^2*f x) (w^3*f y) (transformed f w hd h)

def scale (hw : w ≠ 0) (hd : e^2 = w^4 * f d ^ 2) : (C d).Point →+ (C e).Point where
  toFun := scalePoint f w hd
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x,y,hp⟩) (_ | ⟨u,v,hq⟩)
    any_goals rfl
    have hh := vertical_iff (d := d) (e := e) f w hw x u y v
    by_cases h : x = u ∧ y = (C d).negY u v
    · rw [Point.add_of_Y_eq h.1 h.2]
      simp only [scalePoint, Point.add_of_Y_eq (hh.mpr h).1 (hh.mpr h).2]
    · simp only [Point.add_some h, scalePoint, Point.add_some (mt hh.mp h),
        Point.some.injEq, ax, ay, scaled_slope f w hw hd h, map_mul, map_pow, map_sub, map_neg, map_add]
      constructor <;> ring

theorem scale_some (hw : w ≠ 0) (hd : e^2 = w^4 * f d ^ 2)
    {x y : F} (h : (C d).Nonsingular x y) :
    scale f w hw hd (.some x y h) = .some (w^2*f x) (w^3*f y) (transformed f w hd h) := rfl

end Scale

def base (d : F) (f : F →+* L) [(C (f d)).IsElliptic] :
    (C d).Point →+ (C (f d)).Point := scale f 1 one_ne_zero (by simp)

lemma base_some (f : F →+* L) [(C (f d)).IsElliptic] {x y : F} (h : (C d).Nonsingular x y) :
    ∃ h' : (C (f d)).Nonsingular (f x) (f y),
      base d f (.some x y h) = .some (f x) (f y) h' := by
  have h' := mk_curve (d := f d) (x := f x) (y := f y) (by
    rw [← map_pow, on_curve h, map_mul, map_sub, map_pow, map_pow])
  exact ⟨h', by simp only [base, scale_some, one_pow, one_mul]⟩

def spin (d i : F) (hi : i^2 = -1) [(C d).IsElliptic] : (C d).Point →+ (C d).Point :=
  scale (RingHom.id F) (-i) (by
    intro h
    rw [neg_eq_zero.mp h] at hi
    simp at hi) (by rw [show (-i)^4 = (i^2)^2 by ring, hi]; simp)

lemma spin_some (i : F) (hi : i^2 = -1) [(C d).IsElliptic]
    {x y : F} (h : (C d).Nonsingular x y) :
    ∃ h' : (C d).Nonsingular (-x) (i*y), spin d i hi (.some x y h) = .some (-x) (i*y) h' := by
  have h' : (C d).Nonsingular (-x) (i*y) := mk_curve (by rw [mul_pow, hi, on_curve h]; ring)
  have hc : (-i)^3 = i := by linear_combination -i * hi
  refine ⟨h', ?_⟩
  simp [spin, scale_some, hc, hi]

lemma spin_sq (i : F) (hi : i^2 = -1) [(C d).IsElliptic] (P : (C d).Point) :
    spin d i hi (spin d i hi P) = -P := by
  cases P with
  | zero => rfl
  | some x y h =>
    obtain ⟨h', he⟩ := spin_some i hi h
    obtain ⟨h'', he'⟩ := spin_some i hi h'
    rw [he, he', Point.neg_some, Point.some.injEq, ny]
    exact ⟨neg_neg _, by rw [← mul_assoc, ← sq, hi, neg_one_mul]⟩

end
end HqqShort

namespace HqqShort
noncomputable section

open WeierstrassCurve Affine

variable {F : Type*} [Field F] [DecidableEq F] {d x u y v : F}

/-- The secant or tangent has equation y = m x + b. The relations below
are the elementary symmetric functions of the three abscissas. -/
structure Intersections (d m b x u z : F) : Prop where
  sum : x+u+z = m^2
  pair : x*u+(x+u)*z = -d^2-2*m*b
  prod : x*u*z = b^2

lemma line {m b : F} (hp : (C d).Nonsingular x y) (hq : (C d).Nonsingular u v)
    (hn : ¬(x = u ∧ y = (C d).negY u v))
    (hm : m = (C d).slope x u y v) (hb : b = y-m*x) :
    m*u+b = v ∧ m*(y+v) = x^2+x*u+u^2-d^2 := by
  have he := on_curve hp
  have hf := on_curve hq
  by_cases hx : x = u
  · subst u
    have hy : y ≠ -v := fun hy => hn ⟨rfl, by rwa [ny]⟩
    have hyv := (sq_eq_sq_iff_eq_or_eq_neg.mp (he.trans hf.symm)).resolve_right hy
    subst v
    rw [tangent rfl hy] at hm
    have hn₀ : 2*y ≠ 0 := by rw [two_mul, Ne, add_eq_zero_iff_eq_neg]; exact hy
    constructor
    · rw [hb]; ring
    · linear_combination (eq_div_iff hn₀).mp hm
  · rw [secant hx] at hm
    have hm' := (eq_div_iff (sub_ne_zero.mpr hx)).mp hm
    constructor
    · rw [hb]; linear_combination -hm'
    · apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
      linear_combination (y+v)*hm' + he - hf

omit [DecidableEq F] in
lemma cubic {m b z : F} (he : y^2 = x*(x^2-d^2)) (hb : b = y-m*x)
    (hv : m*u+b = v) (hm : m*(y+v) = x^2+x*u+u^2-d^2) (hz : z = m^2-x-u) :
    Intersections d m b x u z := by
  have hpair : x*u+(x+u)*z = -d^2-2*m*b := by
    linear_combination (x+u)*hz + hm + m*hv + m*hb
  refine ⟨by linear_combination hz, hpair, ?_⟩
  have eq : x+u+z = m^2 := by linear_combination hz
  have hy : y = m*x+b := by linear_combination -hb
  rw [hy] at he
  linear_combination x * hpair - x^2 * eq - he

omit [DecidableEq F] in
lemma Intersections.ordinates {m b z : F} (h : Intersections d m b x u z) :
    (m*x+b)*(m*u+b)*(m*z+b) = b*(b^2-m^2*d^2) := by
  linear_combination m*b^2*h.sum + m^2*b*h.pair + m^3*h.prod

omit [DecidableEq F] in
lemma Intersections.parameters {m b z : F} (h : Intersections d m b x u z) :
    x*(m*u+b)*(m*z+b)+u*(m*x+b)*(m*z+b)+z*(m*x+b)*(m*u+b) = -2*m*b*d^2 := by
  linear_combination b^2*h.sum + 2*m*b*h.pair + 3*m^2*h.prod

def t (x y : F) := -x/y
def s (y : F) := -1/y

omit [DecidableEq F] in
lemma parameter {m b z : F} (h : Intersections d m b x u z)
    (hx : m*x+b ≠ 0) (hu : m*u+b ≠ 0) (hz : m*z+b ≠ 0)
    (hb : b^2-m^2*d^2 ≠ 0) :
    t x (m*x+b)+t u (m*u+b)-t z (-(m*z+b)) = 2*m*d^2/(b^2-m^2*d^2) := by
  unfold t
  rw [div_neg, sub_neg_eq_add, div_add_div _ _ hx hu,
    div_add_div _ _ (mul_ne_zero hx hu) hz, div_eq_div_iff
      (mul_ne_zero (mul_ne_zero hx hu) hz) hb, h.ordinates]
  linear_combination -(b^2-m^2*d^2) * h.parameters

end
end HqqShort

namespace HqqShort
noncomputable section

open WeierstrassCurve Affine

variable {F : Type*} [Field F] {d x u y v m b : F}

def A (d a b c : F) := 1+d^2*a*(b+c)
def B (d a b c : F) := a^2+a*b+b^2-d^2*c^2

lemma plane_eq (he : y^2 = x*(x^2-d^2)) (hy : y ≠ 0) :
    s y = (t x y)^3-d^2*(t x y)*(s y)^2 := by
  unfold t s
  field_simp
  linear_combination -he

lemma change_chart (hm : m*x+b = y) (hy : y ≠ 0) :
    m*t x y+b*s y = -1 := by
  unfold t s
  field_simp
  linear_combination -hm

lemma difference (he : y^2 = x*(x^2-d^2)) (hf : v^2 = u*(u^2-d^2))
    (hy : y ≠ 0) (hv : v ≠ 0) :
    (s y-s v)*A d (t x y) (s y) (s v) =
      (t x y-t u v)*B d (t x y) (t u v) (s v) := by
  unfold A B
  linear_combination plane_eq he hy - plane_eq hf hv

lemma tangent_relation (he : y^2 = x*(x^2-d^2)) (hy : y ≠ 0)
    (hm : m*(y+y) = x^2+x*x+x^2-d^2) (hb : b = y-m*x) :
    m*A d (t x y) (s y) (s y) + b*B d (t x y) (t x y) (s y) = 0 := by
  rw [hb]
  unfold A B s t
  field_simp
  linear_combination 3*m*he - y*hm

/-- The bounded slope in the chart at infinity is -m/b. This identity
also covers coincident endpoints, avoiding division by a small difference. -/
lemma chart_slope (he : y^2 = x*(x^2-d^2)) (hf : v^2 = u*(u^2-d^2))
    (hy : y ≠ 0) (hv : v ≠ 0) (hb : b = y-m*x) (hu : m*u+b = v)
    (hm : m*(y+v) = x^2+x*u+u^2-d^2)
    (ha : A d (t x y) (s y) (s v) ≠ 0) :
    m*A d (t x y) (s y) (s v) + b*B d (t x y) (t u v) (s v) = 0 := by
  have hd := difference he hf hy hv
  by_cases ht : t x y = t u v
  · rw [ht, sub_self, zero_mul] at hd
    have hs : s y = s v := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right (ht ▸ ha))
    have hyv : y = v := by simpa [s, div_eq_mul_inv] using hs
    rw [← hyv] at ht hm ⊢
    have hxu : x = u := by simpa only [t, div_left_inj₀ hy, neg_inj] using ht
    subst u
    exact tangent_relation he hy hm hb
  · have h₁ := change_chart (m := m) (b := b) (by rw [hb]; ring : m*x+b = y) hy
    have h₂ := change_chart hu hv
    apply mul_left_cancel₀ (sub_ne_zero.mpr ht)
    linear_combination A d (t x y) (s y) (s v)*(h₁-h₂) - b*hd

lemma nonzero_intercept
    (hc : m*t x y+b*s y = -1)
    (hs : m*A d (t x y) (s y) (s v) + b*B d (t x y) (t u v) (s v) = 0)
    (ha : A d (t x y) (s y) (s v) ≠ 0) : b ≠ 0 := by
  intro h
  rw [h, zero_mul, add_zero] at hs
  have hm := (mul_eq_zero.mp hs).resolve_right ha
  simp [hm,h] at hc

end
end HqqShort

namespace HqqShort
noncomputable section

open WeierstrassCurve Affine

variable {F : Type*} [NormedField F] [IsUltrametricDist F] {r : ℝ}
variable {a b d x u y v m z : F}

lemma plus (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a+b‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

lemma minus (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a-b‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact plus ha (by rwa [norm_neg])

lemma smaller (ha : ‖a‖ < r) (hb : ‖b‖ < r) : ‖a+b‖ < r :=
  lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max a b) (max_lt ha hb)

lemma diff_lt (ha : ‖a‖ < r) (hb : ‖b‖ < r) : ‖a-b‖ < r := by
  rw [sub_eq_add_neg]
  exact smaller ha (by rwa [norm_neg])

lemma norm_plus (h : ‖b‖ < ‖a‖) : ‖a+b‖ = ‖a‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

lemma norm_minus (h : ‖b‖ < ‖a‖) : ‖a-b‖ = ‖a‖ := by
  rw [sub_eq_add_neg]
  exact norm_plus (by rwa [norm_neg])

section
omit [IsUltrametricDist F]

lemma unit_mul (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ r) : ‖a*b‖ ≤ r := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hb

lemma unit_lt (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < r) : ‖a*b‖ < r := by
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ha) hb

lemma small_mul (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ r) (hr : 0 < r) : ‖a*b‖ < r := by
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_lt (mul_lt_of_lt_one_left hr ha)

lemma sq_unit (ha : ‖a‖ ≤ 1) : ‖a^2‖ ≤ 1 := by rw [sq]; exact unit_mul ha ha

lemma sq_lt (ha : ‖a‖ < 1) : ‖a^2‖ < 1 := by rw [sq]; exact unit_lt ha.le ha

end

lemma chart_unit (hd : ‖d‖ ≤ 1) (ht : ‖t x y‖ < 1) (hs : ‖s y‖ < 1) (hv : ‖s v‖ < 1) :
    ‖A d (t x y) (s y) (s v)‖ = 1 := by
  rw [A, norm_plus, norm_one]
  rw [norm_one]
  exact unit_lt (unit_mul (sq_unit hd) ht.le) (smaller hs hv)

lemma chart_small (hd : ‖d‖ ≤ 1) (ht : ‖t x y‖ < 1) (hu : ‖t u v‖ < 1) (hv : ‖s v‖ < 1) :
    ‖B d (t x y) (t u v) (s v)‖ < 1 :=
  diff_lt (smaller (smaller (sq_lt ht) (unit_lt ht.le hu)) (sq_lt hu))
    (unit_lt (sq_unit hd) (sq_lt hv))

lemma slope_small (hd : ‖d‖ ≤ 1) (hr : r < 1)
    (ht : ‖t x y‖ ≤ r) (hs : ‖s y‖ ≤ r) (hu : ‖t u v‖ ≤ r) (hv : ‖s v‖ ≤ r)
    (hc : m*t x y+b*s y = -1)
    (he : m*A d (t x y) (s y) (s v)+b*B d (t x y) (t u v) (s v) = 0) :
    b ≠ 0 ∧ ‖m/b‖ < 1 ∧ ‖b⁻¹‖ ≤ r := by
  have ha := chart_unit hd (ht.trans_lt hr) (hs.trans_lt hr) (hv.trans_lt hr)
  have hA := norm_ne_zero_iff.mp (ne_zero_of_eq_one ha)
  have hb := nonzero_intercept hc he hA
  have hB := chart_small hd (ht.trans_lt hr) (hu.trans_lt hr) (hv.trans_lt hr)
  have hl : ‖m/b‖ < 1 := by
    have e := congrArg (‖·‖) (eq_neg_of_add_eq_zero_left he)
    rw [norm_mul, ha, mul_one, norm_neg, norm_mul] at e
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hb), e]
    exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hb) hB
  refine ⟨hb, hl, ?_⟩
  have e : -(b⁻¹) = m/b*t x y+s y := by
    field_simp
    linear_combination -hc
  rw [← norm_neg, e]
  exact plus (unit_mul hl.le ht) hs

lemma secant_error (hd : ‖d‖ ≤ 1) (hr : 0 < r)
    (hb : b ≠ 0) (hl : ‖m/b‖ < 1) (hk : ‖b⁻¹‖ ≤ r) :
    b^2-m^2*d^2 ≠ 0 ∧ ‖2*m*d^2/(b^2-m^2*d^2)‖ < r := by
  have ht : ‖(m/b)^2*d^2‖ < 1 := small_mul (sq_lt hl) (sq_unit hd) zero_lt_one
  have ha : ‖1-(m/b)^2*d^2‖ = 1 := by
    rw [norm_minus (by simpa using ht), norm_one]
  have e : b^2-m^2*d^2 = b^2*(1-(m/b)^2*d^2) := by field_simp
  refine ⟨?_, ?_⟩
  · rw [e]
    exact mul_ne_zero (pow_ne_zero 2 hb) (norm_ne_zero_iff.mp (ne_zero_of_eq_one ha))
  have h : 2*m*d^2/(b^2-m^2*d^2) = 2*((m/b)*d^2)*b⁻¹/(1-(m/b)^2*d^2) := by
    rw [e, div_mul_eq_div_div]
    congr 1
    field_simp
  rw [h, norm_div, ha, div_one]
  have ht₂ : ‖(2 : F)‖ ≤ 1 := by
    rw [show (2 : F) = 1+1 from one_add_one_eq_two.symm]
    exact plus norm_one.le norm_one.le
  exact small_mul (unit_lt ht₂ (small_mul hl (sq_unit hd) zero_lt_one)) hk hr

lemma last_small (hb : b ≠ 0) (hl : ‖m/b‖ < 1) (hk : ‖b⁻¹‖ ≤ r) (hz : m*z+b ≠ 0)
    (ht : ‖t z (-(m*z+b))‖ ≤ r) : ‖s (-(m*z+b))‖ ≤ r := by
  have e : s (-(m*z+b)) = b⁻¹ - m/b*t z (-(m*z+b)) := by
    unfold s t
    field_simp
    ring
  rw [e]
  exact minus hk (unit_mul hl.le ht)

end
end HqqShort

namespace HqqShort
noncomputable section

open WeierstrassCurve Affine

variable {F : Type*} [NormedField F] [IsUltrametricDist F] [DecidableEq F]
variable {d x y u v : F} {r : ℝ}

/-- Both coordinates in the chart Y = -1 stay in the disk of radius r. -/
def Disk (r : ℝ) : (C d).Point → Prop
  | 0 => True
  | .some x y _ => y ≠ 0 ∧ ‖t x y‖ ≤ r ∧ ‖s y‖ ≤ r

def par : (C d).Point → F
  | 0 => 0
  | .some x y _ => t x y

section
omit [IsUltrametricDist F] [DecidableEq F]

@[simp] lemma par_zero : par (0 : (C d).Point) = 0 := rfl
@[simp] lemma par_some (h : (C d).Nonsingular x y) : par (.some x y h) = t x y := rfl
@[simp] lemma disk_zero : Disk r (0 : (C d).Point) := trivial

lemma par_le {P : (C d).Point} (hr : 0 ≤ r) (h : Disk r P) : ‖par P‖ ≤ r := by
  cases P with
  | zero => simpa [← Point.zero_def] using hr
  | some x y h' => exact h.2.1

@[simp] lemma par_neg (P : (C d).Point) : par (-P) = -par P := by
  cases P with
  | zero => simp [← Point.zero_def]
  | some x y h => rw [Point.neg_some, par_some, par_some, ny, t, t, div_neg]

lemma disk_neg {P : (C d).Point} (hp : Disk r P) : Disk r (-P) := by
  cases P with
  | zero => simp [← Point.zero_def]
  | some x y h =>
    simp only [Point.neg_some, Disk, ny, t, s, div_neg, norm_neg, neg_ne_zero] at *
    exact hp

end

lemma chord_disk (hd : ‖d‖ ≤ 1) (hr : 0 < r) (hr' : r < 1)
    (hp : (C d).Nonsingular x y) (hq : (C d).Nonsingular u v)
    (hy : y ≠ 0) (ht : ‖t x y‖ ≤ r) (hs : ‖s y‖ ≤ r)
    (hv : v ≠ 0) (hu : ‖t u v‖ ≤ r) (hw : ‖s v‖ ≤ r)
    (hn : ¬(x = u ∧ y = (C d).negY u v)) :
    let m := (C d).slope x u y v
    let z := m^2-x-u
    let w := -(m*(z-x)+y)
    (w ≠ 0 ∧ ‖t z w‖ ≤ r ∧ ‖s w‖ ≤ r) ∧ ‖t x y+t u v-t z w‖ < r := by
  intro m z w
  let b := y-m*x
  have hx : m*x+b = y := by dsimp [b]; ring
  obtain ⟨hv', hm⟩ := line (b := b) hp hq hn (rfl : m = _) rfl
  have ha := chart_unit hd (ht.trans_lt hr') (hs.trans_lt hr') (hw.trans_lt hr')
  have he := chart_slope (on_curve hp) (on_curve hq) hy hv (rfl : b = _) hv' hm
    (norm_ne_zero_iff.mp (ne_zero_of_eq_one ha))
  obtain ⟨hb, hl, hk⟩ := slope_small hd hr' ht hs hu hw (change_chart hx hy) he
  obtain ⟨hc, herr⟩ := secant_error hd hr hb hl hk
  have h := cubic (on_curve hp) (rfl : b = _) hv' hm (rfl : z = _)
  have hn₀ : m*z+b ≠ 0 :=
    right_ne_zero_of_mul (h.ordinates.symm ▸ mul_ne_zero hb hc)
  have hw' : w = -(m*z+b) := by unfold w b; ring
  have heq := parameter h (hx.symm ▸ hy) (hv'.symm ▸ hv) hn₀ hc
  rw [hx, hv', ← hw'] at heq
  have herr' : ‖t x y+t u v-t z w‖ < r := by rwa [heq]
  have ht' : ‖t z w‖ ≤ r := by
    have hsum := minus (plus ht hu) herr'.le
    rwa [sub_sub_cancel] at hsum
  refine ⟨⟨by rwa [hw', neg_ne_zero], ht', ?_⟩, herr'⟩
  rw [hw'] at ht' ⊢
  exact last_small hb hl hk hn₀ ht'

variable {P Q : (C d).Point}

theorem linear_add (hd : ‖d‖ ≤ 1) (hr : 0 < r) (hr' : r < 1)
    (hp : Disk r P) (hq : Disk r Q) :
    Disk r (P+Q) ∧ ‖par P + par Q - par (P+Q)‖ < r := by
  cases P with
  | zero => simpa [← Point.zero_def, hr] using hq
  | some x y h =>
    cases Q with
    | zero => simpa [← Point.zero_def, hr] using hp
    | some u v k =>
      by_cases hn : x = u ∧ y = (C d).negY u v
      · have he : Point.some x y h = -Point.some u v k := by
          rw [Point.neg_some, Point.some.injEq]
          exact hn
        rw [he, neg_add_cancel, par_neg]
        simp [hr]
      rw [Point.add_some hn]
      simpa only [Disk, par, ax, ay] using
        chord_disk hd hr hr' h k hp.1 hp.2.1 hp.2.2 hq.1 hq.2.1 hq.2.2 hn

theorem linear_nat (hd : ‖d‖ ≤ 1) (hr : 0 < r) (hr' : r < 1)
    (hp : Disk r P) (n : ℕ) : Disk r (n • P) ∧ ‖(n : F)*par P-par (n • P)‖ < r := by
  induction n with
  | zero => simp [hr]
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_succ]
    obtain ⟨hs, he⟩ := linear_add hd hr hr' ih.1 hp
    refine ⟨hs, ?_⟩
    convert smaller ih.2 he using 2
    ring

theorem linear_int (hd : ‖d‖ ≤ 1) (hr : 0 < r) (hr' : r < 1)
    (hp : Disk r P) (n : ℤ) : Disk r (n • P) ∧ ‖(n : F)*par P-par (n • P)‖ < r := by
  have hs := linear_nat hd hr hr' hp n.natAbs
  rcases Int.natAbs_eq n with h | h
  · rw [h, Int.cast_natCast, natCast_zsmul]
    exact hs
  · rw [h, Int.cast_neg, Int.cast_natCast, neg_smul, natCast_zsmul, par_neg, neg_mul,
      neg_sub_neg, norm_sub_rev]
    exact ⟨disk_neg hs.1, hs.2⟩

end
end HqqShort

namespace HqqShort
noncomputable section

open WeierstrassCurve Affine

variable {F : Type*} [NormedField F] [IsUltrametricDist F] [DecidableEq F]
variable {d i : F} {r : ℝ} {P Q : (C d).Point}

omit [DecidableEq F] in
lemma in_disk {x y : F} (hd : ‖d‖ ≤ 1) (h : (C d).Nonsingular x y) (hx : 1 < ‖x‖) :
    y ≠ 0 ∧ 0 < ‖t x y‖ ∧ ‖t x y‖ < 1 ∧ Disk ‖t x y‖ (.some x y h) := by
  have hxx : 1 < ‖x^2‖ := by rw [norm_pow]; exact one_lt_pow₀ hx two_ne_zero
  have hxy : ‖x‖ < ‖y‖ := by
    have he : ‖y‖^2 = ‖x‖*‖x^2‖ := by
      rw [← norm_pow, on_curve h, norm_mul, norm_minus ((sq_unit hd).trans_lt hxx)]
    have hh : ‖x‖^2 < ‖y‖^2 := by
      rw [he, ← norm_pow]
      exact lt_mul_of_one_lt_left (by positivity) hx
    nlinarith [norm_nonneg x, norm_nonneg y]
  have hy : 0 < ‖y‖ := (norm_nonneg _).trans_lt hxy
  have hne := norm_pos_iff.mp hy
  have ht : 0 < ‖t x y‖ := norm_pos_iff.mpr (div_ne_zero
    (neg_ne_zero.mpr (norm_pos_iff.mp (zero_lt_one.trans hx))) hne)
  refine ⟨hne, ht, ?_, hne, le_rfl, ?_⟩
  · rwa [t, norm_div, norm_neg, div_lt_one hy]
  · rw [s, t, norm_div, norm_div, norm_neg, norm_neg, norm_one]
    exact div_le_div_of_nonneg_right hx.le hy.le

omit [DecidableEq F] [IsUltrametricDist F] in
lemma spin_norm (hi : i^2 = -1) : ‖i‖ = 1 := by
  have h : ‖i‖^2 = 1 := by rw [← norm_pow, hi, norm_neg, norm_one]
  nlinarith [norm_nonneg i]

variable [(C d).IsElliptic]

omit [IsUltrametricDist F] in
lemma spin_formula (hi : i^2 = -1) (P : (C d).Point) :
    par (spin d i hi P) = i*par P := by
  cases P with
  | zero => simp [← Point.zero_def]
  | some x y h =>
    obtain ⟨k, he⟩ := spin_some i hi h
    rw [he, par_some, par_some, t, t, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    have hinv : i⁻¹ = -i := inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← sq, hi, neg_neg])
    rw [hinv]
    ring

omit [IsUltrametricDist F] in
lemma disk_spin (hi : i^2 = -1) (h : Disk r P) : Disk r (spin d i hi P) := by
  have hin := spin_norm hi
  cases P with
  | zero => simp [← Point.zero_def]
  | some x y k =>
    obtain ⟨k', he⟩ := spin_some i hi k
    rw [he]
    refine ⟨mul_ne_zero (norm_ne_zero_iff.mp (ne_zero_of_eq_one hin)) h.1, ?_, ?_⟩
    · simpa only [t, norm_div, norm_mul, hin, norm_neg, one_mul] using h.2.1
    · simpa only [s, norm_div, norm_mul, hin, one_mul] using h.2.2

lemma linear_pair (hd : ‖d‖ ≤ 1) (hi : i^2 = -1) (hr : 0 < r) (hr' : r < 1)
    (hp : Disk r P) (a b : ℤ) :
    ‖((a : F)+(b : F)*i)*par P - par (a • P + b • spin d i hi P)‖ < r := by
  obtain ⟨ha, ea⟩ := linear_int hd hr hr' hp a
  obtain ⟨hb, eb⟩ := linear_int hd hr hr' (disk_spin hi hp) b
  rw [spin_formula] at eb
  have he := (linear_add hd hr hr' ha hb).2
  convert smaller (smaller ea eb) he using 2
  ring

omit [DecidableEq F] in
lemma coeff_le (hi : i^2 = -1) (a b : ℤ) : ‖(a : F)+(b : F)*i‖ ≤ 1 :=
  plus (IsUltrametricDist.norm_intCast_le_one F a) (unit_mul
    (IsUltrametricDist.norm_intCast_le_one F b) (spin_norm hi).le)

omit [DecidableEq F] in
lemma compare_algebra {s₀ s₁ a b u v x : F} (hs : 0 < ‖s₀‖)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (hl : ‖b*s₁-a*s₀‖ < ‖s₀‖)
    (he : ‖u*s₁-x‖ < ‖s₁‖) (hf : ‖v*s₀-x‖ < ‖s₀‖) :
    ‖a*u-b*v‖ < 1 := by
  have hbs : ‖b*s₁‖ ≤ ‖s₀‖ := by
    have hh := plus hl.le (unit_mul ha (le_refl ‖s₀‖))
    rwa [sub_add_cancel] at hh
  have he' : ‖b*(u*s₁-x)‖ < ‖s₀‖ := by
    by_cases h : b = 0
    · simpa [h] using hs
    rw [norm_mul] at hbs ⊢
    exact (mul_lt_mul_of_pos_left he (norm_pos_iff.mpr h)).trans_le hbs
  have h : ‖(a*u-b*v)*s₀‖ < ‖s₀‖ := by
    convert diff_lt (diff_lt he' (unit_lt hb hf)) (unit_lt hu hl) using 2
    ring
  rwa [norm_mul, mul_lt_iff_lt_one_left hs] at h

theorem compare (hd : ‖d‖ ≤ 1) (hi : i^2 = -1)
    (hp : Disk ‖par P‖ P) (hq : Disk ‖par Q‖ Q)
    (hp₀ : 0 < ‖par P‖) (hq₀ : 0 < ‖par Q‖)
    (hp₁ : ‖par P‖ < 1) (hq₁ : ‖par Q‖ < 1)
    (u v w z : ℤ) (a b : ℤ)
    (h : u • Q + v • spin d i hi Q = w • P + z • spin d i hi P)
    (hl : ‖(b : F)*par Q-(a : F)*par P‖ < ‖par P‖) :
    ‖(a : F)*((u : F)+v*i)-(b : F)*((w : F)+z*i)‖ < 1 := by
  have he := linear_pair hd hi hq₀ hq₁ hq u v
  rw [h] at he
  exact compare_algebra hp₀ (IsUltrametricDist.norm_intCast_le_one F a)
    (IsUltrametricDist.norm_intCast_le_one F b) (coeff_le hi u v) hl he
    (linear_pair hd hi hp₀ hp₁ hp w z)

end
end HqqShort

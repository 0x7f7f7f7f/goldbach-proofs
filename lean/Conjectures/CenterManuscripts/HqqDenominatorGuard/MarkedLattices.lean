import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.PrimePairs

section
namespace HqqTwin.CM
noncomputable section

open Matrix UpperHalfPlane
open scoped MatrixGroups

abbrev IM := Matrix (Fin 2) (Fin 2) ℤ
abbrev FM (p : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod p)
abbrev vec (p : ℕ) := Fin 2 → ZMod p
def red (p : ℕ) : IM →+* FM p := (Int.castRingHom (ZMod p)).mapMatrix

@[simp] lemma red_at (p : ℕ) (X : IM) (i j : Fin 2) : red p X i j = (X i j : ZMod p) :=
  rfl

lemma red_det (p : ℕ) (X : IM) : (red p X).det = X.det := (Int.cast_det X).symm

def rad (d : ℕ) : ℂ := Complex.I * ↑(Real.sqrt d)
def alpha (d : ℕ) : ℂ := (1+rad d)/2

lemma rad_im (d : ℕ) : (rad d).im = Real.sqrt d := by simp [rad]
lemma rad_sq (d : ℕ) : (rad d)^2 = -(d : ℂ) := by
  rw [rad, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  simp

lemma alpha_relation (d : ℕ) : 4 * alpha d ^ 2 - 4 * alpha d + (d : ℂ) + 1 = 0 := by
  unfold alpha
  linear_combination rad_sq d

lemma alpha_im {d : ℕ} (h : 0 < d) : 0 < (alpha d).im := by
  simp [alpha, rad]
  positivity

lemma alpha_ne {d : ℕ} (h : 0 < d) : alpha d ≠ 0 :=
  fun he => (alpha_im h).ne' (by rw [he, Complex.zero_im])

/-- The matrix sends the column (z,1) to u times (w,1). -/
structure Move (X : IM) (z w : ℍ) (u : ℂ) : Prop where
  top : (X 0 0 : ℂ) * z + X 0 1 = u * w
  bot : (X 1 0 : ℂ) * z + X 1 1 = u

abbrev Mark (d : ℕ) (z : ℍ) (X : IM) := Move X z z (alpha d)

variable {X Y Z H : IM} {z w v : ℍ} {s u : ℂ} {d p q : ℕ}

private lemma mul_entry (X Y : IM) (i j : Fin 2) :
    ((X*Y) i j : ℂ) = (X i 0 : ℂ)*Y 0 j + (X i 1 : ℂ)*Y 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, Int.cast_mul]

lemma Move.comp (hY : Move Y w v u) (hX : Move X z w s) : Move (Y*X) z v (u*s) := by
  constructor
  · rw [mul_entry, mul_entry]
    linear_combination (Y 0 0 : ℂ)*hX.top + (Y 0 1 : ℂ)*hX.bot + s*hY.top
  · rw [mul_entry, mul_entry]
    linear_combination (Y 1 0 : ℂ)*hX.top + (Y 1 1 : ℂ)*hX.bot + s*hY.bot

private lemma row_eq {a b c e : ℤ} (h : (a : ℂ) * z + b = (c : ℂ) * z + e) :
    a = c ∧ b = e := by
  have hm := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, add_zero, coe_im] at hm
  have he : (a : ℝ) = c := mul_right_cancel₀ z.im_pos.ne' hm
  have hac : a = c := by exact_mod_cast he
  rw [hac] at h
  exact ⟨hac,by exact_mod_cast add_left_cancel h⟩

lemma Move.unique (hX : Move X z w u) (hY : Move Y z w u) : X = Y := by
  obtain ⟨e₁,e₂⟩ := row_eq (hX.top.trans hY.top.symm)
  obtain ⟨e₃,e₄⟩ := row_eq (hX.bot.trans hY.bot.symm)
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

lemma Move.intertwine (hX : Move X z z s) (hY : Move Y w w s) (h : Move H z w u) :
    H*X = Y*H := by
  have h₁ := h.comp hX
  rw [mul_comm] at h₁
  exact h₁.unique (hY.comp h)

lemma Move.transport (hX : Move X z z s) (h : Move H z w u) (hu : u ≠ 0)
    (int : H * X = Y * H) : Move Y w w s := by
  have h₁ := h.comp hX
  rw [int] at h₁
  obtain ⟨ht,hb⟩ := h₁
  rw [mul_entry, mul_entry] at ht hb
  constructor
  · apply mul_left_cancel₀ hu
    linear_combination ht - (Y 0 0 : ℂ)*h.top - (Y 0 1 : ℂ)*h.bot
  · apply mul_left_cancel₀ hu
    linear_combination hb - (Y 1 0 : ℂ)*h.top - (Y 1 1 : ℂ)*h.bot

lemma Move.characteristic (h : Move X z z u) :
    u^2 - (X.trace : ℂ)*u + X.det = 0 := by
  rw [trace_fin_two, det_fin_two]
  push_cast
  linear_combination -(X 1 0 : ℂ)*h.top + ((X 0 0 : ℂ) - u)*h.bot

lemma trace_det (hd : 0 < d) (h : Mark d z X) : X.trace = 1 ∧ 4 * X.det = (d : ℤ) + 1 := by
  have he : (4 * (X.trace : ℂ) - 4) * alpha d = 4 * X.det - d - (1 : ℂ) := by
    linear_combination alpha_relation d - 4 * h.characteristic
  have hi := congrArg Complex.im he
  have h₁ : (4 : ℂ).re = 4 := by norm_num
  have h₂ : (4 : ℂ).im = 0 := by norm_num
  simp only [Complex.mul_im, Complex.sub_im, Complex.sub_re, Complex.intCast_re,
    Complex.intCast_im, Complex.natCast_im, Complex.one_im, h₁, h₂, Complex.mul_re,
    mul_zero, zero_mul, sub_zero, add_zero] at hi
  have htr := (mul_eq_zero.mp hi).resolve_right (alpha_im hd).ne'
  have ht : X.trace = 1 := by exact_mod_cast (show (X.trace : ℝ) = 1 by linarith)
  rw [ht, Int.cast_one] at he
  exact ⟨ht, by exact_mod_cast (show 4 * (X.det : ℂ) = d + (1 : ℂ) by linear_combination -he)⟩

lemma mark_shape (hd : 0 < d) (h : Mark d z X) :
    0 < X 1 0 ∧ 4 * X 1 0 * (-X 0 1) = (X 1 1 - X 0 0)^2 + (d : ℤ) ∧
    2 * (X 1 0 : ℂ) * z + ((X 1 1 - X 0 0 : ℤ) : ℂ) = rad d := by
  obtain ⟨ht,hd'⟩ := trace_det hd h
  rw [trace_fin_two] at ht
  rw [det_fin_two] at hd'
  have hroot : 2 * (X 1 0 : ℂ) * z + ((X 1 1 - X 0 0 : ℤ) : ℂ) = rad d := by
    have he : (X 0 0 : ℂ) + X 1 1 = 1 := by exact_mod_cast ht
    have hb := h.bot
    rw [alpha] at hb
    rw [Int.cast_sub]
    linear_combination 2*hb - he
  refine ⟨?_,?_,hroot⟩
  · have hi := congrArg Complex.im hroot
    simp [rad_im, Complex.mul_im] at hi
    have hpos : 0 < Real.sqrt d := by positivity
    by_contra! hn
    have hn' : (X 1 0 : ℝ) ≤ 0 := by exact_mod_cast hn
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hn' z.im_pos.le]
  · linear_combination hd' - (X 0 0 + X 1 1 + 1) * ht

/-- The matrix of (1+√(-d))/2 for a form of discriminant -d. -/
def formMatrix (a b c : ℤ) : IM := !![(1-b)/2, -c; a, (1+b)/2]

lemma mark_of_form {a b c : ℤ} (ha : 0 < a) (hb : b % 2 = 1)
    (he : 4*a*c = b^2 + (d : ℤ)) (hz : 2 * (a : ℂ) * z + b = rad d) :
    Mark d z (formMatrix a b c) := by
  have hq : (a : ℂ) * (z : ℂ)^2 + b*z + c = 0 := by
    have hc : 4 * (a : ℂ) * c = (b : ℂ)^2 + d := by exact_mod_cast he
    apply mul_left_cancel₀ (show 4*(a : ℂ) ≠ 0 from
      mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr ha.ne'))
    linear_combination ((2*(a:ℂ)*z+b)+rad d) * hz + rad_sq d + hc
  have e₁ : 2 * ((↑((1-b)/2 : ℤ)) : ℂ) = 1-b := by
    exact_mod_cast (show 2*((1-b)/2) = 1-b by omega)
  have e₂ : 2 * ((↑((1+b)/2 : ℤ)) : ℂ) = 1+b := by
    exact_mod_cast (show 2*((1+b)/2) = 1+b by omega)
  constructor
  · simp only [formMatrix, of_apply, cons_val_zero, cons_val_one, Int.cast_neg, alpha]
    linear_combination (z:ℂ)/2 * e₁ + (z:ℂ)/2 * hz - hq
  · simp only [formMatrix, of_apply, cons_val_zero, cons_val_one, alpha]
    linear_combination e₂/2 + hz/2

lemma prod_mod (h : Pair p q) : (p*q) % 8 = 7 := by
  rw [Nat.mul_mod, h.p8, h.q8]

lemma prod_pos (h : Pair p q) : 0 < p*q := Nat.mul_pos h.pp.pos h.qp.pos

lemma distinct (h : Pair p q) : p ≠ q := by
  intro e
  have hv := h.p8
  rw [e,h.q8] at hv
  contradiction

end
end HqqTwin.CM
end

section
namespace HqqTwin.CM
noncomputable section

open Matrix UpperHalfPlane

variable {p q : ℕ} {X Y : IM} {z w : ℍ}

/-- The value of the binary quadratic form associated to a marked matrix. -/
def area (R : FM p) (v : vec p) : ZMod p :=
  v 0 * (R *ᵥ v) 1 - v 1 * (R *ᵥ v) 0

lemma area_eq (R : FM p) (v : vec p) :
    area R v = R 1 0 * v 0 ^ 2 + (R 1 1 - R 0 0) * v 0 * v 1 - R 0 1 * v 1 ^ 2 := by
  simp only [area, mulVec, dotProduct, Fin.sum_univ_two]
  ring

lemma area_change {R U V : FM p} (h : R * U = V * R) (v : vec p) :
    area V (R *ᵥ v) = R.det * area U v := by
  rw [area, mulVec_mulVec, ← h, ← mulVec_mulVec, area, det_fin_two]
  generalize (U *ᵥ v) = u
  simp only [mulVec, dotProduct, Fin.sum_univ_two]
  ring

lemma area_complement (U : FM p) (v : vec p) : area (1-U) v = -area U v := by
  rw [area, sub_mulVec, one_mulVec, area]
  simp only [Pi.sub_apply]
  ring

lemma discr (h : Pair p q) (hx : Mark (p*q) z X) :
    (X 1 1 - X 0 0)^2 + 4 * X 1 0 * X 0 1 = -((p : ℤ)*q) := by
  have he := (mark_shape (prod_pos h) hx).2.1
  rw [Nat.cast_mul] at he
  linear_combination -he

lemma area_some (h : Pair p q) (hx : Mark (p*q) z X) :
    ∃ v : vec p, area (red p X) v ≠ 0 := by
  by_contra! hz
  have e₁ := hz ![1,0]
  have e₂ := hz ![0,1]
  have e₃ := hz ![1,1]
  simp [area_eq] at e₁ e₂ e₃
  have e : ((X 1 1 - X 0 0 : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_sub]
    simpa [e₁,e₂] using e₃
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp e₁
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp e₂
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp e
  have hd := discr h hx
  rw [ha,hb,hc] at hd
  have hdiv : (p : ℤ) ∣ q := by
    refine ⟨-(c^2 + 4*a*b),?_⟩
    apply mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast h.pp.ne_zero)
    linear_combination hd
  have hdiv' : p ∣ q := by exact_mod_cast hdiv
  exact distinct h ((Nat.prime_dvd_prime_iff_eq h.pp h.qp).mp hdiv')

lemma area_product (h : Pair p q) (hx : Mark (p*q) z X) (u v : vec p) :
    IsSquare ((2 : ZMod p)^2 * area (red p X) u * area (red p X) v) := by
  let R := red p X
  have hd : (R 1 1 - R 0 0)^2 + 4 * R 1 0 * R 0 1 = 0 := by
    have he := congrArg (Int.castRingHom (ZMod p)) (discr h hx)
    simpa [R] using he
  rw [area_eq, area_eq]
  refine ⟨2 * R 1 0 * u 0 * v 0 + (R 1 1 - R 0 0) * (u 0*v 1 + u 1*v 0) -
    2 * R 0 1 * u 1 * v 1, ?_⟩
  change 2^2 * (R 1 0 * u 0 ^ 2 + (R 1 1 - R 0 0) * u 0 * u 1 - R 0 1 * u 1 ^ 2) *
    (R 1 0 * v 0 ^ 2 + (R 1 1 - R 0 0) * v 0 * v 1 - R 0 1 * v 1 ^ 2) = _
  linear_combination -(u 0 * v 1 - u 1 * v 0)^2 * hd

variable [Fact p.Prime]

def Bright (p : ℕ) [Fact p.Prime] (X : IM) : Prop :=
  ∃ v : vec p, quadraticChar (ZMod p) (area (red p X) v) = 1

lemma two_ne (h : Pair p q) : (2 : ZMod p) ≠ 0 := by
  have hn := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (lt_trans (by decide) h.lp)
  simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp hn

lemma bright_at (h : Pair p q) (hx : Mark (p*q) z X) {v : vec p}
    (hv : area (red p X) v ≠ 0) :
    Bright p X ↔ quadraticChar (ZMod p) (area (red p X) v) = 1 := by
  refine ⟨?_,fun e => ⟨v,e⟩⟩
  rintro ⟨u,hu⟩
  have hn : area (red p X) u ≠ 0 := by
    intro he
    rw [he,quadraticChar_zero] at hu
    contradiction
  have hi := (quadraticChar_one_iff_isSquare
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (two_ne h)) hn) hv)).mpr
    (area_product h hx u v)
  rwa [map_mul,map_mul,hu,quadraticChar_sq_one' (two_ne h),one_mul,one_mul] at hi

lemma bright_first (h : Pair p q) (hx : Mark (p*q) z X) (ha : (X 1 0 : ZMod p) ≠ 0) :
    Bright p X ↔ IsSquare (X 1 0 : ZMod p) := by
  have he : area (red p X) ![1,0] = (X 1 0 : ZMod p) := by simp [area_eq]
  rw [bright_at h hx (v := ![1,0]) (he ▸ ha), he, quadraticChar_one_iff_isSquare ha]

lemma bright_iff (h : Pair p q) (hx : Mark (p*q) z X) (hy : Mark (p*q) w Y)
    {R : FM p} (hn : R.det ≠ 0)
    (he : R * red p X = red p Y * R ∨ R * red p X = (1 - red p Y) * R) :
    Bright p Y ↔ (IsSquare R.det ↔ Bright p X) := by
  obtain ⟨v,hv⟩ := area_some h hx
  have hf : ∃ k : ZMod p, IsSquare k ∧ k ≠ 0 ∧
      area (red p Y) (R *ᵥ v) = k * (R.det * area (red p X) v) := by
    rcases he with he|he
    · exact ⟨1,IsSquare.one,one_ne_zero, by rw [one_mul, area_change he]⟩
    · have hms : IsSquare (-1 : ZMod p) := by
        rw [FiniteField.isSquare_neg_one_iff, ZMod.card]
        have := h.p8
        omega
      refine ⟨-1,hms,neg_ne_zero.mpr one_ne_zero,?_⟩
      rw [neg_one_mul, ← area_change he, area_complement, neg_neg]
  obtain ⟨k,hk,hk',hk''⟩ := hf
  have hne : area (red p Y) (R *ᵥ v) ≠ 0 := by
    rw [hk'']
    exact mul_ne_zero hk' (mul_ne_zero hn hv)
  rw [bright_at h hx hv, bright_at h hy hne, hk'', map_mul, map_mul,
    (quadraticChar_one_iff_isSquare hk').mpr hk, one_mul, ← quadraticChar_one_iff_isSquare hn]
  rcases quadraticChar_dichotomy hn with hi|hi <;>
    rcases quadraticChar_dichotomy hv with hj|hj <;> simp [hi,hj]

lemma bright_step (h : Pair p q) (hx : Mark (p*q) z X) (hy : Mark (p*q) w Y)
    (H : IM) (hd : H.det = 2) (hi : H*X = Y*H) : Bright p Y ↔ ¬Bright p X := by
  have hdet : (red p H).det = 2 := by rw [red_det, hd]; norm_num
  have hn : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff (by have := h.lp; omega)]
    have := h.p8
    omega
  rw [bright_iff h hx hy (R := red p H) (by rw [hdet]; exact two_ne h)
    (Or.inl (by rw [← map_mul,hi,map_mul])), hdet]
  simp [hn]

end
end HqqTwin.CM
end

section
namespace HqqTwin.CM
noncomputable section
open Matrix UpperHalfPlane
open scoped MatrixGroups

def D : FM 2 := !![0,0;0,1]
def E : FM 2 := !![0,1;1,0]
def double : IM := !![2,0;0,1]
def twice (z : ℍ) : ℍ := ⟨2*(z:ℂ), by simpa using z.im_pos⟩
@[simp] lemma twice_coe (z : ℍ) : (twice z : ℂ) = 2*(z:ℂ) := rfl

abbrev Rot := ModularGroup.S

lemma double_det : double.det = 2 := by simp [double,det_fin_two]

lemma double_move (z : ℍ) : Move double z (twice z) 1 := by
  constructor <;> simp [double]

lemma red_rot : red 2 Rot = E := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Rot, ModularGroup.S, E]
  decide

lemma rot_square : E*E = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E]

lemma rot_D : E*(1-D) = D*E := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E,D,Matrix.one_apply,Matrix.mul_apply,Fin.sum_univ_two]

variable {X Y : IM} {z w : ℍ} {d p q : ℕ}

lemma red_unit (g : SL(2,ℤ)) (p : ℕ) : IsUnit (red p g) := by
  rw [isUnit_iff_isUnit_det, red_det, g.property, Int.cast_one]
  exact isUnit_one

lemma sl_mul (g k : SL(2,ℤ)) : ((g*k : SL(2,ℤ)) : IM) = (g : IM) * (k : IM) :=
  rfl

def scale (g : SL(2,ℤ)) (z : ℍ) : ℂ := (g 1 0 : ℂ)*z + g 1 1

lemma scale_ne (g : SL(2,ℤ)) (z : ℍ) : scale g z ≠ 0 := by
  change denom g z ≠ 0
  exact denom_ne_zero g z

lemma move_sl (g : SL(2,ℤ)) (z : ℍ) : Move g z (g • z) (scale g z) := by
  refine ⟨?_,rfl⟩
  have he : ((g • z : ℍ) : ℂ) = ((g 0 0 : ℂ)*z + g 0 1)/scale g z := by
    rw [coe_specialLinearGroup_apply]
    simp [scale]
  rw [he, mul_div_cancel₀ _ (scale_ne g z)]

lemma sl_mark (h : Mark d z X) (g : SL(2,ℤ)) :
    ∃ Y : IM, Mark d (g • z) Y ∧ (g : IM) * X = Y * g := by
  let Y : IM := (g : IM) * X * ((g⁻¹ : SL(2,ℤ)) : IM)
  have he : (g : IM) * X = Y * g := by
    rw [show Y = (g : IM) * X * ((g⁻¹ : SL(2,ℤ)) : IM) from rfl,
      Matrix.mul_assoc, ← sl_mul, inv_mul_cancel]
    simp
  exact ⟨Y,h.transport (move_sl g z) (scale_ne g z) he, he⟩

/-- A rank-one idempotent over the field of two elements has two
different eigenlines. Give integral changes of basis for the six cases. -/
private lemma diagonal_2 (U : FM 2) (ht : U.trace = 1) (hd : U.det = 0) :
    ∃ g : SL(2,ℤ), red 2 g * U = D * red 2 g := by
  let shear : SL(2,ℤ) := ⟨!![1,1;0,1], by simp [det_fin_two]⟩
  let other : SL(2,ℤ) := ⟨!![1,0;1,1], by simp [det_fin_two]⟩
  have small : ∀ a b c e : ZMod 2, a+e=1 → a*e-b*c=0 →
      !![a,b;c,e] = D ∨
      E * !![a,b;c,e] = D * E ∨
      !![1,1;0,1] * !![a,b;c,e] = D * !![1,1;0,1] ∨
      !![1,0;1,1] * !![a,b;c,e] = D * !![1,0;1,1] ∨
      (E * !![1,1;0,1]) * !![a,b;c,e] = D * (E * !![1,1;0,1]) ∨
      (E * !![1,0;1,1]) * !![a,b;c,e] = D * (E * !![1,0;1,1]) := by
    intro a b c e
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;> decide
  rw [trace_fin_two] at ht
  rw [det_fin_two] at hd
  have h := small _ _ _ _ ht hd
  have hmat : !![U 0 0, U 0 1; U 1 0, U 1 1] = U := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have ht' : red 2 shear = !![1,1;0,1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [shear]
  have ho' : red 2 other = !![1,0;1,1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [other]
  rw [hmat] at h
  rcases h with h|h|h|h|h|h
  · exact ⟨1,by simp [h]⟩
  · exact ⟨Rot,by rwa [red_rot]⟩
  · exact ⟨shear,by rwa [ht']⟩
  · exact ⟨other,by rwa [ho']⟩
  · exact ⟨Rot*shear,by rwa [sl_mul, map_mul,red_rot,ht']⟩
  · exact ⟨Rot*other,by rwa [sl_mul, map_mul,red_rot,ho']⟩

def Normal (d : ℕ) (z : ℍ) (X : IM) : Prop := Mark d z X ∧ red 2 X = D

lemma normalize (h : Pair p q) (hx : Mark (p*q) z X) :
    ∃ (g : SL(2,ℤ)) (Y : IM), Normal (p*q) (g • z) Y := by
  obtain ⟨ht,hd⟩ := trace_det (prod_pos h) hx
  have ht' : (red 2 X).trace = 1 := by
    rw [trace_fin_two] at ht ⊢
    simpa using congrArg (Int.castRingHom (ZMod 2)) ht
  have hd' : (red 2 X).det = 0 := by
    rw [red_det, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have := prod_mod h
    omega
  obtain ⟨g,hg⟩ := diagonal_2 _ ht' hd'
  obtain ⟨Y,hy,he⟩ := sl_mark hx g
  refine ⟨g,Y,hy,(red_unit g 2).mul_right_cancel ?_⟩
  rw [← hg,← map_mul,← he,map_mul]

lemma central_2 (U : FM 2) (h : U * D = D * U) (hu : IsUnit U) : U = 1 := by
  have h₁ := congrFun (congrFun h 0) 1
  have h₂ := congrFun (congrFun h 1) 0
  simp [D,Matrix.mul_apply,Fin.sum_univ_two] at h₁ h₂
  rw [isUnit_iff_isUnit_det,det_fin_two,h₁,zero_mul,sub_zero,isUnit_iff_ne_zero] at hu
  have ha := left_ne_zero_of_mul hu
  have hb := right_ne_zero_of_mul hu
  have eq (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
    fin_cases x <;> first | rfl | contradiction
  have ha' := eq _ ha
  have hb' := eq _ hb
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha',hb',h₁,h₂]

lemma interchange_2 (U : FM 2) (h : U * D = (1-D) * U) (hu : IsUnit U) : E * U = 1 := by
  apply central_2
  · rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, rot_D, Matrix.mul_assoc]
  · rw [← red_rot]
    exact (red_unit Rot 2).mul hu

lemma normal_change (hx : Normal d z X) (hy : Normal d w Y) {g : SL(2,ℤ)}
    (hg : g • z = w) : red 2 g = 1 := by
  have hm := move_sl g z
  rw [hg] at hm
  have ht := congrArg (red 2) (hx.1.intertwine hy.1 hm)
  rw [map_mul, map_mul, hx.2, hy.2] at ht
  exact central_2 _ ht (red_unit g _)

lemma normal_rotate (hx : Normal d z X) : ∃ Y : IM, Mark d (Rot • z) Y ∧ red 2 Y = 1-D := by
  obtain ⟨Y,hy,he⟩ := sl_mark hx.1 Rot
  have ht := congrArg (red 2) he
  rw [map_mul, map_mul, hx.2, red_rot] at ht
  refine ⟨Y,hy,?_⟩
  have hu := red_unit Rot 2
  rw [red_rot] at hu
  apply hu.mul_right_cancel
  rw [← ht]
  have h : E*D = (1-D)*E := by
    rw [sub_mul,one_mul]
    have h' := rot_D
    rw [mul_sub,mul_one] at h'
    rw [← h',sub_sub_cancel]
  exact h

end
end HqqTwin.CM
end

section
namespace HqqTwin.CM
noncomputable section

open Matrix UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

variable {p q d : ℕ} {z w : ℍ} {X Y : IM}

def bottomShift : SL(2,ℤ) := ⟨!![1,0;2,1], by simp [det_fin_two]⟩

lemma bottom_red : red 2 bottomShift = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bottomShift]
  decide

lemma Normal.entries (h : Normal d z X) :
    2 ∣ X 0 0 ∧ 2 ∣ X 0 1 ∧ 2 ∣ X 1 0 ∧ 2 ∣ X 1 1 - 1 := by
  have e (i j) := congrArg (fun U : FM 2 => U i j) h.2
  have aux (a : ℤ) : 2 ∣ a ↔ (a : ZMod 2) = 0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).symm
  refine ⟨(aux _).mpr (e 0 0),(aux _).mpr (e 0 1),(aux _).mpr (e 1 0),(aux _).mpr ?_⟩
  have hw : (X 1 1 : ZMod 2) = 1 := e 1 1
  rw [Int.cast_sub, Int.cast_one, hw, sub_self]

lemma normal_ready (h : Normal d z X) :
    ∃ (g : SL(2,ℤ)) (Y : IM), red 2 g = 1 ∧ Normal d (g • z) Y ∧ 4 ∣ Y 1 0 := by
  by_cases hx : 4 ∣ X 1 0
  · exact ⟨1, X, by simp, by simpa using h, hx⟩
  obtain ⟨Y,hy,he⟩ := sl_mark h.1 bottomShift
  have eq := congrArg (red 2) he
  rw [map_mul,map_mul,bottom_red,one_mul,mul_one,h.2] at eq
  refine ⟨bottomShift,Y,bottom_red,⟨hy,eq.symm⟩,?_⟩
  have h₁ := congrArg (fun U : IM => U 1 0) he
  have h₂ := congrArg (fun U : IM => U 1 1) he
  simp [bottomShift,Matrix.mul_apply,Fin.sum_univ_two] at h₁ h₂
  obtain ⟨h₃,_,h₄,h₅⟩ := h.entries
  omega

lemma ready_next (h : Normal d z X) (hx : 4 ∣ X 1 0) :
    ∃ Y : IM, Normal d (twice z) Y ∧ double * X = Y * double := by
  obtain ⟨u,hu⟩ := hx
  let Y : IM := !![X 0 0,2*X 0 1;2*u,X 1 1]
  have he : double * X = Y * double := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,double,Y,hu] <;> ring
  have hn₀ : (X 0 0 : ZMod 2) = 0 := congrArg (fun U : FM 2 => U 0 0) h.2
  have hn₁ : (X 1 1 : ZMod 2) = 1 := congrArg (fun U : FM 2 => U 1 1) h.2
  refine ⟨Y,⟨h.1.transport (double_move z) one_ne_zero he,?_⟩,he⟩
  have ht : (2 : ZMod 2) = 0 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Y,D,hn₀,hn₁,ht]

lemma opposite (h : Mark d z X) (hx : red 2 X = 1-D) :
    ∃ Y : IM, Normal d (Rot • z) Y := by
  obtain ⟨Y,hy,he⟩ := sl_mark h Rot
  have eq := congrArg (red 2) he
  rw [map_mul,map_mul,red_rot,hx,rot_D] at eq
  have hu := red_unit Rot 2
  rw [red_rot] at hu
  exact ⟨Y,hy,hu.mul_right_cancel eq.symm⟩

lemma rot_twice (z : ℍ) : twice (Rot • twice z) = Rot • z := by
  apply UpperHalfPlane.ext
  rw [twice_coe, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply, twice_coe]
  simp [Rot,ModularGroup.S]
  field_simp

lemma rot_rot (z : ℍ) : Rot • (Rot • z) = z := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, coe_specialLinearGroup_apply]
  simp [Rot,ModularGroup.S]

/-- Reflection reverses the marking but preserves the genus at p. -/
def mirror (X : IM) : IM := !![X 1 1,X 0 1;X 1 0,X 0 0]

lemma mirror_mark (hd : 0 < d) (h : Mark d z X) : Mark d (UpperHalfPlane.J • z) (mirror X) := by
  have ht := (trace_det hd h).1
  rw [trace_fin_two] at ht
  have hsum : (X 0 0 : ℂ) + X 1 1 = 1 := by exact_mod_cast ht
  have hα : conj (alpha d) = 1 - alpha d := by
    simp [alpha,rad,map_ofNat]
    ring
  have h₁ := congrArg (conj : ℂ → ℂ) h.top
  have h₂ := congrArg (conj : ℂ → ℂ) h.bot
  simp only [map_add, map_mul, map_intCast, hα] at h₁ h₂
  constructor
  · simp only [mirror, of_apply, cons_val_zero, cons_val_one, coe_J_smul]
    linear_combination h₁ - (conj (z : ℂ))*hsum
  · simp only [mirror, of_apply, cons_val_zero, cons_val_one, coe_J_smul]
    linear_combination hsum - h₂

lemma mirror_bright [Fact p.Prime] (h : Pair p q) (hx : Mark (p*q) z X) :
    Bright p (mirror X) ↔ Bright p X := by
  let R : FM p := !![1,0;0,(-1)]
  have ht := (trace_det (prod_pos h) hx).1
  rw [trace_fin_two] at ht
  have hv : (X 0 0 : ZMod p) + X 1 1 = 1 := by
    simpa using congrArg (Int.castRingHom (ZMod p)) ht
  have hd : R.det = -1 := by simp [R,det_fin_two]
  have he : R * red p X = (1-red p (mirror X)) * R := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R,mirror,Matrix.one_apply,Matrix.mul_apply,Fin.sum_univ_two] <;>
      first | linear_combination hv | linear_combination -hv
  have hs : IsSquare (-1 : ZMod p) := by
    rw [FiniteField.isSquare_neg_one_iff, ZMod.card]
    have := h.p8
    omega
  rw [bright_iff h hx (mirror_mark (prod_pos h) hx) (R := R)
    (by rw [hd]; exact neg_ne_zero.mpr one_ne_zero) (Or.inr he), hd]
  simp [hs]

end
end HqqTwin.CM
end

section
/- Restricting a full level marking to the kernel of one specified
isogeny isolates one term of the Hecke trace. -/

namespace HqqTwin.CM
noncomputable section
open Matrix UpperHalfPlane
open scoped MatrixGroups

variable {m N : ℕ} {X Y Z : IM}

/-- The change of level used both for the determinant at p and for the
direction at 2. -/
def lower (h : m ∣ N) : FM N →+* FM m :=
  (ZMod.castHom h (ZMod m)).mapMatrix

lemma lower_red (h : m ∣ N) (A : IM) : lower h (red N A) = red m A :=
  Matrix.ext fun i j => map_intCast (ZMod.castHom h (ZMod m)) (A i j)

lemma lower_det (h : m ∣ N) (A : FM N) :
    (lower h A).det = ZMod.castHom h (ZMod m) A.det :=
  ((ZMod.castHom h (ZMod m)).map_det A).symm

lemma lower_comm (h : m ∣ N) {M : FM N}
    (he : M * red N X = red N Y * M) :
    lower h M * red m X = red m Y * lower h M := by
  rw [← lower_red h, ← lower_red h Y, ← map_mul, he, map_mul]

lemma adj_red (m : ℕ) (X : IM) : (red m X).adjugate = red m X.adjugate :=
  ((Int.castRingHom (ZMod m)).map_adjugate X).symm

lemma adj_unit {M : FM m} (hu : IsUnit M) : IsUnit M.adjugate := by
  rw [isUnit_iff_isUnit_det, det_adjugate]
  exact IsUnit.pow _ (M.isUnit_iff_isUnit_det.mp hu)

lemma adj_comm {U B C : FM m} (hu : IsUnit U) (he : U * B = C * U) :
    U * B.adjugate = C.adjugate * U := by
  have h := congrArg Matrix.adjugate he
  rw [adjugate_mul_distrib, adjugate_mul_distrib] at h
  apply (adj_unit hu).mul_left_cancel
  rw [← Matrix.mul_assoc, adjugate_mul, smul_mul_assoc, one_mul,
    ← Matrix.mul_assoc, ← h, Matrix.mul_assoc, adjugate_mul, mul_smul_comm, mul_one]

lemma kernel_change {M : FM N} (hu : IsUnit M) (h : m ∣ N)
    (he : M * red N X = red N Y * M) (Z : IM) :
    lower h (red N Z * M) * red m X.adjugate = 0 ↔
      red m Z * red m Y.adjugate = 0 := by
  have hm := hu.map (lower h)
  rw [map_mul, lower_red, Matrix.mul_assoc, ← adj_red, adj_comm hm (lower_comm h he),
    adj_red, ← Matrix.mul_assoc, hm.mul_left_eq_zero]

lemma kernel_of_basis (g : SL(2,ℤ)) (W : IM) :
    red m W * red m ((g:IM)*Z).adjugate = 0 ↔ red m W * red m Z.adjugate = 0 := by
  have hu := adj_unit (red_unit g m)
  rw [adj_red] at hu
  rw [adjugate_mul_distrib, map_mul, ← Matrix.mul_assoc, hu.mul_left_eq_zero]

lemma adj_sign (X : IM) : (-X).adjugate = -X.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]

lemma negate_det (X : IM) : (-X).det = X.det := by
  rw [det_neg]
  simp

lemma negate_move {z w : ℍ} {u : ℂ} (h : Move X z w u) : Move (-X) z w (-u) := by
  constructor
  · simp only [Matrix.neg_apply,Int.cast_neg]
    linear_combination -h.top
  · simp only [Matrix.neg_apply,Int.cast_neg]
    linear_combination -h.bot

lemma drop_sign {M : FM N}
    (h : M * red N X = red N (-Y) * M) : M * red N X = -(red N Y * M) := by
  simpa only [map_neg, neg_mul] using h

lemma level_two_neg (Y : IM) : red 2 (-Y) = red 2 Y := by
  ext i j
  rw [red_at, Matrix.neg_apply, Int.cast_neg, red_at]
  exact CharTwo.neg_eq _

end
end HqqTwin.CM
end

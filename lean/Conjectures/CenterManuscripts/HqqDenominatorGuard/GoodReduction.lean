import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.FormalParameter

namespace HqqLocal
noncomputable section

variable {p : ℕ} [Fact p.Prime]

/-- A p-adic number, together with a specified value in the residue field. -/
def Res (x : ℚ_[p]) (a : ZMod p) : Prop :=
  ∃ t : ℤ_[p], (t : ℚ_[p]) = x ∧ PadicInt.toZMod t = a

namespace Res

variable {x y : ℚ_[p]} {a b : ZMod p}

lemma exists_of_le (h : ‖x‖ ≤ 1) : ∃ a : ZMod p, Res x a :=
  ⟨_, ⟨x,h⟩, rfl, rfl⟩

lemma zero : Res (0 : ℚ_[p]) 0 := ⟨0, rfl, map_zero _⟩
lemma one : Res (1 : ℚ_[p]) 1 := ⟨1, rfl, map_one _⟩

lemma nat (n : ℕ) : Res (n : ℚ_[p]) n := ⟨n, by norm_cast, map_natCast _ _⟩

lemma le (h : Res x a) : ‖x‖ ≤ 1 := by
  obtain ⟨t,rfl,_⟩ := h
  exact t.2

lemma unique (h : Res x a) (h' : Res x b) : a = b := by
  obtain ⟨t,rfl,rfl⟩ := h
  obtain ⟨u,hu,rfl⟩ := h'
  exact congrArg PadicInt.toZMod (Subtype.ext hu.symm)

lemma congr (h : Res x a) (h' : Res y b) (he : x = y) : a = b :=
  h.unique (he.symm ▸ h')

lemma add (h : Res x a) (k : Res y b) : Res (x+y) (a+b) := by
  obtain ⟨t,rfl,rfl⟩ := h
  obtain ⟨u,rfl,rfl⟩ := k
  exact ⟨t+u, rfl, map_add _ _ _⟩

lemma sub (h : Res x a) (k : Res y b) : Res (x-y) (a-b) := by
  obtain ⟨t,rfl,rfl⟩ := h
  obtain ⟨u,rfl,rfl⟩ := k
  exact ⟨t-u, rfl, map_sub _ _ _⟩

lemma neg (h : Res x a) : Res (-x) (-a) := by
  obtain ⟨t,rfl,rfl⟩ := h
  exact ⟨-t, rfl, map_neg _ _⟩

lemma mul (h : Res x a) (k : Res y b) : Res (x*y) (a*b) := by
  obtain ⟨t,rfl,rfl⟩ := h
  obtain ⟨u,rfl,rfl⟩ := k
  exact ⟨t*u, rfl, map_mul _ _ _⟩

lemma pow (h : Res x a) (n : ℕ) : Res (x^n) (a^n) := by
  obtain ⟨t,rfl,rfl⟩ := h
  exact ⟨t^n, rfl, map_pow _ _ _⟩

lemma zero_iff (h : Res x a) : a = 0 ↔ ‖x‖ < 1 := by
  obtain ⟨t,rfl,rfl⟩ := h
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.norm_coe]
  change ¬ IsUnit t ↔ ‖t‖ < 1
  rw [PadicInt.isUnit_iff]
  exact (lt_iff_le_and_ne.trans (and_iff_right (PadicInt.norm_le_one t))).symm

lemma unit_iff (h : Res x a) : a ≠ 0 ↔ ‖x‖ = 1 := by
  rw [Ne, h.zero_iff, not_lt]
  exact ⟨le_antisymm h.le, fun he => he.ge⟩

lemma vanishes {m : ℚ_[p]} (h : Res x a) (hm : 1 < ‖m‖) (ht : ‖m*x‖ ≤ 1) : a = 0 := by
  apply h.zero_iff.mpr
  by_contra! h'
  rw [norm_mul, le_antisymm h.le h', mul_one] at ht
  exact hm.not_ge ht

end Res

end
end HqqLocal

namespace HqqLocal
noncomputable section

open HqqShort WeierstrassCurve Affine
open scoped Classical

variable {p : ℕ} [Fact p.Prime]
variable {D x y u v : ℚ_[p]} {d a b c e : ZMod p}

def modp (x : ℚ_[p]) : ZMod p :=
  if h : ‖x‖ ≤ 1 then PadicInt.toZMod (⟨x,h⟩ : ℤ_[p]) else 0

lemma canon (hx : ‖x‖ ≤ 1) : Res x (modp x) :=
  ⟨⟨x,hx⟩, rfl, by rw [modp,dite_eq_left hx]⟩

lemma integral_y (hd : ‖D‖ ≤ 1) (hp : (C D).Nonsingular x y) (hx : ‖x‖ ≤ 1) :
    ‖y‖ ≤ 1 := by
  have h : ‖y^2‖ ≤ 1 := by rw [on_curve hp]; exact unit_mul hx (minus (sq_unit hx) (sq_unit hd))
  rw [norm_pow] at h
  nlinarith

variable [(C d).IsElliptic]

lemma point (hd : Res D d) (hp : (C D).Nonsingular x y) (hx : Res x a) (hy : Res y b) :
    (C d).Nonsingular a b :=
  mk_curve ((hy.pow 2).congr (hx.mul ((hx.pow 2).sub (hd.pow 2))) (on_curve hp))

/-- Reduction is defined at all points, sending the chart at infinity to O. -/
def red (hd : Res D d) : (C D).Point → (C d).Point
  | 0 => 0
  | .some x _ hp =>
      if h : ‖x‖ ≤ 1 then
        .some _ _ (point hd hp (canon h) (canon (integral_y hd.le hp h)))
      else 0

@[simp] lemma red_zero (hd : Res D d) : red hd 0 = 0 := rfl

lemma red_good (hd : Res D d) (hp : (C D).Nonsingular x y) (hx : Res x a) (hy : Res y b) :
    red hd (.some x y hp) = .some a b (point hd hp hx hy) := by
  rw [red, dite_eq_left hx.le, Point.some.injEq]
  exact ⟨(canon hx.le).unique hx, (canon hy.le).unique hy⟩

lemma red_pole (hd : Res D d) (hp : (C D).Nonsingular x y) (hx : 1 < ‖x‖) :
    red hd (.some x y hp) = 0 := by rw [red,dite_eq_right hx.not_ge]

lemma red_iff (hd : Res D d) (hp : (C D).Nonsingular x y) :
    red hd (.some x y hp) = 0 ↔ 1 < ‖x‖ := by
  refine ⟨fun h => ?_, red_pole hd hp⟩
  by_contra! hx
  rw [red, dite_eq_left hx] at h
  contradiction

variable {P Q : (C D).Point}

lemma disk (hd : Res D d) (hp : red hd P = 0) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ Disk r P := by
  cases P with
  | zero => exact ⟨1/2,by norm_num,by norm_num,trivial⟩
  | some x y h =>
    obtain ⟨_,ht,h₁,he⟩ := in_disk hd.le h ((red_iff hd h).mp hp)
    exact ⟨_,ht,h₁,he⟩

lemma red_disk (hd : Res D d) {r : ℝ} (hr : r < 1) (hp : Disk r P) : red hd P = 0 := by
  cases P with
  | zero => rfl
  | some x y h =>
    apply red_pole hd h
    by_contra! hx
    have h₀ : ‖s y‖ < 1 := hp.2.2.trans_lt hr
    rw [s, norm_div, norm_neg, norm_one, div_lt_one (norm_pos_iff.mpr hp.1)] at h₀
    exact h₀.not_ge (integral_y hd.le h hx)

omit [(C d).IsElliptic] in
lemma disk_mono {r R : ℝ} (hp : Disk r P) (hr : r ≤ R) : Disk R P := by
  cases P with
  | zero => trivial
  | some x y h => exact ⟨hp.1,hp.2.1.trans hr,hp.2.2.trans hr⟩

lemma zero_add_zero (hd : Res D d) (hp : red hd P = 0) (hq : red hd Q = 0) :
    red hd (P+Q) = 0 := by
  obtain ⟨r,h₀,h₁,hp'⟩ := disk hd hp
  obtain ⟨R,_,h₂,hq'⟩ := disk hd hq
  have hr := max_lt h₁ h₂
  exact red_disk hd hr (linear_add hd.le (lt_max_of_lt_left h₀) hr
    (disk_mono hp' (le_max_left _ _)) (disk_mono hq' (le_max_right _ _))).1

lemma red_neg (hd : Res D d) (P : (C D).Point) : red hd (-P) = -red hd P := by
  cases P with
  | zero => rfl
  | some x y h =>
    rw [Point.neg_some]
    rcases le_or_gt ‖x‖ 1 with hx | hx
    · have hy := canon (integral_y hd.le h hx)
      have he : Res ((C D).negY x y) (-(modp y)) := by rw [ny]; exact hy.neg
      rw [red_good hd _ (canon hx) he, red_good hd h (canon hx) hy, Point.neg_some,
        Point.some.injEq, ny]
      exact ⟨rfl,rfl⟩
    · rw [red_pole hd _ hx, red_pole hd _ hx, neg_zero]

end
end HqqLocal

namespace HqqLocal
noncomputable section

open HqqShort WeierstrassCurve Affine
open scoped Classical

section
variable {F : Type*} [Field F] [DecidableEq F] {d a b c e l : F}

/-- A finite line satisfying the divided-difference identity cannot reduce
to a vertical tangent at a nonsingular point. -/
lemma unique_line (ha : (C d).Nonsingular a b)
    (h : l*(a-c) = b-e) (h' : l*(b+e) = a^2+a*c+c^2-d^2) :
    ¬(a = c ∧ b = (C d).negY c e) ∧ l = (C d).slope a c b e := by
  by_cases hac : a = c
  · subst c
    have hbe : b = e := sub_eq_zero.mp (by simpa using h.symm)
    subst e
    have hn : b ≠ -b := by
      intro he
      have h₂ := add_eq_zero_iff_eq_neg.mpr he
      rw [h₂, mul_zero] at h'
      rcases (nonsingular_iff _ _).mp ha with ⟨_, hx | hy⟩
      · apply hx
        simp only [HqqShort.C, zero_mul]
        linear_combination h'
      · apply hy
        simpa only [HqqShort.C, zero_mul, sub_zero] using he
    refine ⟨fun h => hn ((h.2).trans (ny _ _)), ?_⟩
    rw [tangent rfl hn, eq_div_iff (by rw [two_mul,Ne,add_eq_zero_iff_eq_neg]; exact hn)]
    linear_combination h'
  · exact ⟨fun h => hac h.1, by rw [secant hac, eq_div_iff (sub_ne_zero.mpr hac)]; exact h⟩

end

variable {p : ℕ} [Fact p.Prime]
variable {D x y u v : ℚ_[p]} {d a b c e : ZMod p}
variable [(C d).IsElliptic]

lemma add_at_finite (hd : Res D d) (hp : (C D).Nonsingular x y) (hq : (C D).Nonsingular u v)
    (hx : Res x a) (hy : Res y b) (hu : Res u c) (hv : Res v e) :
    red hd (Point.some x y hp + Point.some u v hq) =
      red hd (Point.some x y hp) + red hd (Point.some u v hq) := by
  by_cases hn : x = u ∧ y = (C D).negY u v
  · have h : Point.some x y hp = -Point.some u v hq := by
      rw [Point.neg_some, Point.some.injEq]
      exact hn
    rw [h, neg_add_cancel, red_zero, red_neg, neg_add_cancel]
  let m := (C D).slope x u y v
  obtain ⟨h₀,h₂⟩ := line (b := y-m*x) hp hq hn (rfl : m = _) rfl
  have h₁ : m*(x-u) = y-v := by linear_combination -h₀
  have h₃ := (((hx.pow 2).add (hx.mul hu)).add (hu.pow 2)).sub (hd.pow 2)
  rw [red_good hd hp hx hy, red_good hd hq hu hv, Point.add_some hn]
  rcases le_or_gt ‖m‖ 1 with hm | hm
  · have hl := canon hm
    obtain ⟨hne,he⟩ := unique_line (point hd hp hx hy)
      ((hl.mul (hx.sub hu)).congr (hy.sub hv) h₁)
      ((hl.mul (hy.add hv)).congr h₃ h₂)
    rw [he] at hl
    have hX := ((hl.pow 2).sub hx).sub hu
    have hY := ((hl.mul (hX.sub hx)).add hy).neg
    rw [Point.add_some hne]
    rw [red_good hd _ (by rw [ax]; exact hX) (by rw [ay]; exact hY),
      Point.some.injEq, ax, ay]
    exact ⟨rfl,rfl⟩
  · have hac := sub_eq_zero.mp ((hx.sub hu).vanishes hm (by rw [h₁]; exact (hy.sub hv).le))
    have hbe := add_eq_zero_iff_eq_neg.mp ((hy.add hv).vanishes hm (by rw [h₂]; exact h₃.le))
    rw [Point.add_of_Y_eq hac (by rwa [ny])]
    apply red_pole
    rw [ax, sub_sub]
    have hsq : 1 < ‖m^2‖ := by rw [norm_pow]; exact one_lt_pow₀ hm two_ne_zero
    rwa [norm_minus ((hx.add hu).le.trans_lt hsq)]

variable {P Q : (C D).Point}

lemma red_pair (hd : Res D d) (hp : red hd P ≠ 0) (hq : red hd Q ≠ 0) :
    red hd (P+Q) = red hd P + red hd Q := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some u v k =>
      have hx : ‖x‖ ≤ 1 := le_of_not_gt (fun hg => hp (red_pole hd h hg))
      have hu : ‖u‖ ≤ 1 := le_of_not_gt (fun hg => hq (red_pole hd k hg))
      exact add_at_finite hd h k (canon hx) (canon (integral_y hd.le h hx))
        (canon hu) (canon (integral_y hd.le k hu))

/-- A formal summand can be moved to the other side. This uses closure of
the formal disk, avoiding a separate expansion for mixed addition. -/
lemma red_mixed (hd : Res D d) (hp : red hd P ≠ 0) (hq : red hd Q = 0) :
    red hd (P+Q) = red hd P := by
  have ht : red hd (P+Q) ≠ 0 := by
    intro h
    have he := zero_add_zero hd h (show red hd (-Q) = 0 by rw [red_neg,hq,neg_zero])
    rw [add_neg_cancel_right] at he
    exact hp he
  have hp' : red hd (-P) ≠ 0 := by rwa [red_neg, neg_ne_zero]
  have e := red_pair hd ht hp'
  rw [red_neg, add_right_comm, add_neg_cancel, zero_add, hq] at e
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg,e.symm])

def reduction (hd : Res D d) : (C D).Point →+ (C d).Point where
  toFun := red hd
  map_zero' := rfl
  map_add' P Q := by
    by_cases hp : red hd P = 0
    · by_cases hq : red hd Q = 0
      · rw [zero_add_zero hd hp hq,hp,hq,add_zero]
      · rw [add_comm,red_mixed hd hq hp,hp,zero_add]
    · by_cases hq : red hd Q = 0
      · rw [red_mixed hd hp hq,hq,add_zero]
      · exact red_pair hd hp hq

lemma reduction_spin [(C D).IsElliptic] {I : ℚ_[p]} {i : ZMod p}
    (hd : Res D d) (hI : I^2 = -1) (hi : i^2 = -1) (hr : Res I i) (P : (C D).Point) :
    reduction hd (spin D I hI P) = spin d i hi (reduction hd P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    obtain ⟨k, hk⟩ := spin_some _ hI h
    rw [hk]
    change red hd (.some (-x) (I*y) k) = spin d i hi (red hd (.some x y h))
    rcases le_or_gt ‖x‖ 1 with hx | hx
    · have hy := canon (integral_y hd.le h hx)
      obtain ⟨_,he⟩ := spin_some i hi (point hd h (canon hx) hy)
      rw [red_good hd k (canon hx).neg (hr.mul hy),red_good hd h (canon hx) hy,he]
    · rw [red_pole hd k (by rwa [norm_neg]),red_pole hd h hx,map_zero]

end
end HqqLocal

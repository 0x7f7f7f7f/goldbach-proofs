import Conjectures.Goldbach.LiLiuRampFloor.Spectrum.ExplicitFormula
import Conjectures.Goldbach.LiLiuRampFloor.Spectrum.Poles

section

/-! Outward-rounded fixed point arithmetic for the compact envelopes.
An endpoint n denotes n / 10^24. All checks run in the kernel. -/
namespace CentralRamp.Spectrum.Box

def scale : ℤ := 1000000000000000000000000

structure I where
  lo : ℤ
  hi : ℤ

noncomputable def val (n : ℤ) : ℝ := (n : ℝ) / (scale : ℝ)
def Holds (a : I) (x : ℝ) := val a.lo ≤ x ∧ x ≤ val a.hi

def point (n : ℤ) : I := ⟨n,n⟩
def unit : I := point scale
def neg (a : I) : I := ⟨-a.hi,-a.lo⟩
def add (a b : I) : I := ⟨a.lo+b.lo,a.hi+b.hi⟩
def sub (a b : I) : I := add a (neg b)
def hull (a b : I) : I := ⟨min a.lo b.lo,max a.hi b.hi⟩
def cap (a b : I) : I := ⟨max a.lo b.lo,min a.hi b.hi⟩
def down (a b : ℤ) : ℤ := a / b
def up (a b : ℤ) : ℤ := a / b + 1
def rat (a b : ℤ) : I := ⟨down (a*scale) b,up (a*scale) b⟩
def divN (a : I) (n : ℤ) : I := ⟨down a.lo n,up a.hi n⟩
def inv (a : I) : I := ⟨down (scale*scale) a.hi,up (scale*scale) a.lo⟩
def mul (a b : I) : I :=
  let p := a.lo*b.lo
  let q := a.lo*b.hi
  let r := a.hi*b.lo
  let s := a.hi*b.hi
  ⟨down (min (min p q) (min r s)) scale,up (max (max p q) (max r s)) scale⟩
def sq (a : I) : I := ⟨max 0 (mul a a).lo,(mul a a).hi⟩
def cube (a : I) : I := mul (sq a) a
def whole (n : ℤ) : I := point (n*scale)

set_option maxHeartbeats 650000 in
lemma scale_pos : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]

set_option maxHeartbeats 650000 in
lemma val_le {a b : ℤ} (h : a ≤ b) : val a ≤ val b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) scale_pos.le

set_option maxHeartbeats 650000 in
lemma val_pos {a : ℤ} (h : 0 < a) : 0 < val a :=
  div_pos (by exact_mod_cast h) scale_pos

set_option maxHeartbeats 650000 in
@[simp] lemma val_zero : val 0 = 0 := by simp [val]
set_option maxHeartbeats 650000 in
@[simp] lemma val_scale : val scale = 1 := by simp [val, scale_pos.ne']
set_option maxHeartbeats 650000 in
@[simp] lemma val_add (a b : ℤ) : val (a+b) = val a + val b := by simp [val, add_div]
set_option maxHeartbeats 650000 in
@[simp] lemma val_neg (a : ℤ) : val (-a) = -val a := by simp [val, neg_div]
set_option maxHeartbeats 650000 in
@[simp] lemma val_sub (a b : ℤ) : val (a-b) = val a - val b := by simp [val, sub_div]
set_option maxHeartbeats 650000 in
@[simp] lemma val_max (a b : ℤ) : val (max a b) = max (val a) (val b) :=
  (show Monotone val from fun _ _ h => val_le h).map_max
set_option maxHeartbeats 650000 in
@[simp] lemma val_min (a b : ℤ) : val (min a b) = min (val a) (val b) :=
  (show Monotone val from fun _ _ h => val_le h).map_min

variable {a b : I} {x y : ℝ} {n : ℤ}

set_option maxHeartbeats 650000 in
lemma point_ok (k : ℤ) : Holds (point k) (val k) := ⟨le_rfl,le_rfl⟩
set_option maxHeartbeats 650000 in
lemma unit_ok : Holds unit 1 := by simpa [unit] using point_ok scale
set_option maxHeartbeats 650000 in
lemma whole_ok (k : ℤ) : Holds (whole k) (k : ℝ) := by
  have hv : val (k*scale) = (k:ℝ) := by
    rw [val,Int.cast_mul,mul_div_cancel_right₀ _ scale_pos.ne']
  have h := point_ok (k*scale)
  rw [hv] at h
  exact h

set_option maxHeartbeats 650000 in
lemma Holds.neg (ha : Holds a x) : Holds (neg a) (-x) := by
  simpa [Holds,Box.neg] using And.intro ha.2 ha.1
set_option maxHeartbeats 650000 in
lemma Holds.add (ha : Holds a x) (hb : Holds b y) : Holds (add a b) (x+y) := by
  simpa only [Holds,Box.add,val_add] using And.intro (add_le_add ha.1 hb.1) (add_le_add ha.2 hb.2)
set_option maxHeartbeats 650000 in
lemma Holds.sub (ha : Holds a x) (hb : Holds b y) : Holds (sub a b) (x-y) := by
  simpa only [Box.sub, sub_eq_add_neg] using ha.add hb.neg
set_option maxHeartbeats 650000 in
lemma Holds.cap (ha : Holds a x) (hb : Holds b x) : Holds (cap a b) x := by
  simpa only [Holds,Box.cap,val_max,val_min] using And.intro (max_le ha.1 hb.1) (le_min ha.2 hb.2)

set_option maxHeartbeats 650000 in
lemma floor_bounds (z : ℤ) (hn : 0 < n) :
    val (down z n) ≤ val z / (n:ℝ) ∧ val z / (n:ℝ) ≤ val (up z n) := by
  have h₁ : ((z/n : ℤ) : ℝ)*n ≤ (z:ℝ) := by exact_mod_cast Int.ediv_mul_le z hn.ne'
  have h₂ : (z:ℝ) ≤ (((z/n : ℤ) : ℝ)+1)*n := by
    exact_mod_cast (Int.lt_ediv_add_one_mul_self z hn).le
  have h : (0:ℝ) < n := by exact_mod_cast hn
  unfold down up val
  rw [div_right_comm]
  push_cast
  exact ⟨div_le_div_of_nonneg_right ((le_div_iff₀ h).mpr h₁) scale_pos.le,
    div_le_div_of_nonneg_right ((div_le_iff₀ h).mpr h₂) scale_pos.le⟩

set_option maxHeartbeats 650000 in
lemma rat_ok (m : ℤ) (hn : 0 < n) : Holds (rat m n) ((m : ℝ)/n) := by
  have h := floor_bounds (m*scale) hn
  rw [show val (m*scale) = (m : ℝ) by
    rw [val, Int.cast_mul, mul_div_cancel_right₀ _ scale_pos.ne']] at h
  exact h

set_option maxHeartbeats 650000 in
lemma Holds.divN (ha : Holds a x) (hn : 0 < n) : Holds (divN a n) (x/(n:ℝ)) := by
  have h : (0:ℝ) ≤ n := by exact_mod_cast hn.le
  exact ⟨(floor_bounds a.lo hn).1.trans (div_le_div_of_nonneg_right ha.1 h),
    (div_le_div_of_nonneg_right ha.2 h).trans (floor_bounds a.hi hn).2⟩

set_option maxHeartbeats 650000 in
lemma Holds.inv (ha : Holds a x) (hp : 0 < a.lo) : Holds (inv a) (1/x) := by
  have h : a.lo ≤ a.hi := by
    by_contra! he
    have hv : val a.hi < val a.lo :=
      div_lt_div_of_pos_right (by exact_mod_cast he) scale_pos
    exact hv.not_ge (ha.1.trans ha.2)
  have f (k : ℤ) (hk : 0 < k) : val (scale*scale) / (k:ℝ) = 1 / val k := by
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    have hs := scale_pos
    unfold val
    push_cast
    field_simp
  have h₁ := (floor_bounds (scale*scale) (hp.trans_le h)).1
  have h₂ := (floor_bounds (scale*scale) hp).2
  rw [f a.hi (hp.trans_le h)] at h₁
  rw [f a.lo hp] at h₂
  exact ⟨h₁.trans (one_div_le_one_div_of_le ((val_pos hp).trans_le ha.1) ha.2),
    (one_div_le_one_div_of_le (val_pos hp) ha.1).trans h₂⟩

set_option maxHeartbeats 650000 in
private lemma corners {l h r s : ℝ} (hl : l ≤ x) (hh : x ≤ h) (hr : r ≤ y) (hs : y ≤ s) :
    min (min (l*r) (l*s)) (min (h*r) (h*s)) ≤ x*y ∧
    x*y ≤ max (max (l*r) (l*s)) (max (h*r) (h*s)) := by
  have one (a : ℝ) : min (a*r) (a*s) ≤ a*y ∧ a*y ≤ max (a*r) (a*s) := by
    rcases le_total 0 a with ha | ha
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hr ha),
        le_max_of_le_right (mul_le_mul_of_nonneg_left hs ha)⟩
    exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hs ha),
      le_max_of_le_left (mul_le_mul_of_nonpos_left hr ha)⟩
  rcases le_total 0 y with hy | hy
  · exact ⟨min_le_of_left_le ((one l).1.trans (mul_le_mul_of_nonneg_right hl hy)),
      le_max_of_le_right ((mul_le_mul_of_nonneg_right hh hy).trans (one h).2)⟩
  exact ⟨min_le_of_right_le ((one h).1.trans (mul_le_mul_of_nonpos_right hh hy)),
    le_max_of_le_left ((mul_le_mul_of_nonpos_right hl hy).trans (one l).2)⟩

set_option maxHeartbeats 650000 in
private lemma val_prod (m n : ℤ) : val (m*n) / (scale:ℝ) = val m * val n := by
  unfold val
  push_cast
  ring

set_option maxHeartbeats 650000 in
private lemma min_div {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    min a b / s = min (a/s) (b/s) :=
  (show Monotone (fun x : ℝ => x / s) from fun _ _ h => div_le_div_of_nonneg_right h hs.le).map_min
set_option maxHeartbeats 650000 in
private lemma max_div {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    max a b / s = max (a/s) (b/s) :=
  (show Monotone (fun x : ℝ => x / s) from fun _ _ h => div_le_div_of_nonneg_right h hs.le).map_max

set_option maxHeartbeats 650000 in
lemma Holds.mul (ha : Holds a x) (hb : Holds b y) : Holds (mul a b) (x*y) := by
  have hs : 0 < scale := by decide
  have h := corners ha.1 ha.2 hb.1 hb.2
  constructor
  · refine (floor_bounds _ hs).1.trans ?_
    simp only [val_min,min_div scale_pos,val_prod]
    exact h.1
  · refine le_trans ?_ (floor_bounds _ hs).2
    simp only [val_max,max_div scale_pos,val_prod]
    exact h.2

set_option maxHeartbeats 650000 in
lemma Holds.sq (ha : Holds a x) : Holds (sq a) (x^2) := by
  rw [Box.sq, pow_two]
  dsimp only [Holds]
  exact ⟨by rw [val_max,val_zero]; exact max_le (mul_self_nonneg x) (ha.mul ha).1,
    (ha.mul ha).2⟩

set_option maxHeartbeats 650000 in
lemma Holds.cube (ha : Holds a x) : Holds (cube a) (x^3) := by
  rw [show x^3=x^2*x by ring]
  exact ha.sq.mul ha

end CentralRamp.Spectrum.Box

end

section

/-! Certified cosine and sinc intervals using the same half angles. -/
namespace CentralRamp.Spectrum.Box
open Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCircleMajorant (cos_taylor_bounds)
open MeasureTheory Set

set_option maxHeartbeats 750000 in
private lemma sinc_integral (x : ℝ) :
    Real.sinc x = ∫ v in (0:ℝ)..1, Real.cos (v*x) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Real.sinc_of_ne_zero hx, div_eq_iff hx, mul_comm,
    intervalIntegral.mul_integral_comp_mul_right (f := Real.cos) x,
    one_mul, zero_mul, integral_cos, Real.sin_zero, sub_zero]

set_option maxHeartbeats 750000 in
lemma sinc_lipschitz (x y : ℝ) : |Real.sinc x - Real.sinc y| ≤ |x-y| / 2 := by
  have h (z : ℝ) : IntervalIntegrable (fun t : ℝ => Real.cos (t*z)) volume 0 1 :=
    (by fun_prop : Continuous (fun t : ℝ => Real.cos (t*z))).intervalIntegrable _ _
  rw [sinc_integral, sinc_integral, ← intervalIntegral.integral_sub (h x) (h y)]
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (0:ℝ) ≤ 1)).trans ?_
  have hd : Continuous fun t : ℝ => |Real.cos (t*x)-Real.cos (t*y)| := by fun_prop
  have hl : Continuous fun t : ℝ => t*|x-y| := by fun_prop
  refine (intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
    (hd.intervalIntegrable _ _) (hl.intervalIntegrable _ _) ?_).trans ?_
  · intro t ht
    refine (Real.abs_cos_sub_cos_le (t*x) (t*y)).trans ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg ht.1]
  · rw [intervalIntegral.integral_mul_const, integral_id]
    norm_num
    <;> linarith

set_option maxHeartbeats 750000 in
lemma sinc_double (x : ℝ) : Real.sinc (2*x) = Real.sinc x * Real.cos x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Real.sinc_of_ne_zero (mul_ne_zero two_ne_zero hx), Real.sinc_of_ne_zero hx,
    Real.sin_two_mul]
  field_simp

set_option maxHeartbeats 750000 in
def full : I := ⟨-scale,scale⟩
set_option maxHeartbeats 750000 in
def taylor (a : I) : I :=
  let v := sq a
  let w := sq v
  let u := sub (add (sub unit (divN v 2)) (divN w 24)) (divN (mul w v) 720)
  ⟨u.lo,(add u (divN (sq w) 40320)).hi⟩

set_option maxHeartbeats 750000 in
lemma taylor_ok {a : I} {x : ℝ} (ha : Holds a x) (hx : 0 ≤ x) :
    Holds (taylor a) (Real.cos x) := by
  have hv := ha.sq
  have hw := hv.sq
  have hu := ((unit_ok.sub (hv.divN (by decide : (0:ℤ) < 2))).add
    (hw.divN (by decide : (0:ℤ) < 24))).sub
    ((hw.mul hv).divN (by decide : (0:ℤ) < 720))
  have ht := hu.add (hw.sq.divN (by decide : (0:ℤ) < 40320))
  have h := cos_taylor_bounds hx
  constructor
  · refine hu.1.trans ?_
    push_cast
    linarith only [h.1]
  · refine le_trans ?_ ht.2
    push_cast
    linarith only [h.2]

set_option maxHeartbeats 750000 in
private lemma full_ok {x : ℝ} (hx : |x| ≤ 1) : Holds full x := by
  simpa [Holds,full] using abs_le.mp hx

set_option maxHeartbeats 750000 in
def start (p : I) : I × I :=
  if 0 ≤ p.lo ∧ p.hi ≤ scale then
    let c := taylor p
    (c,⟨c.lo,scale⟩)
  else (full,full)

set_option maxHeartbeats 750000 in
def twice (p : I × I) : I × I :=
  (sub (mul (whole 2) (sq p.1)) unit, mul p.2 p.1)

set_option maxHeartbeats 750000 in
def step (p : I) : ℕ → I × I
  | 0 => start p
  | n+1 => twice (step p n)

set_option maxHeartbeats 750000 in
def TrigHolds (p : I × I) (x : ℝ) :=
  Holds p.1 (Real.cos x) ∧ Holds p.2 (Real.sinc x)

set_option maxHeartbeats 750000 in
lemma start_ok {p : I} {x : ℝ} (hp : Holds p x) : TrigHolds (start p) x := by
  unfold start
  split
  · rename_i h
    have hx : 0 ≤ x := by simpa using (val_le h.1).trans hp.1
    have hu : x ≤ 1 := by simpa using hp.2.trans (val_le h.2)
    have hc := taylor_ok hp hx
    have he := Real.cos_le_sinc (x := x)
      (by rw [abs_of_nonneg hx]; linarith [Real.pi_gt_three])
    exact ⟨hc,hc.1.trans he,(Real.sinc_le_one x).trans val_scale.ge⟩
  · exact ⟨full_ok (Real.abs_cos_le_one x),full_ok (Real.abs_sinc_le_one x)⟩

set_option maxHeartbeats 750000 in
lemma step_ok {p : I} {x : ℝ} (hp : Holds p x) (n : ℕ) :
    TrigHolds (step p n) (2^n*x) := by
  induction n with
  | zero => simpa [step] using start_ok hp
  | succ n ih =>
    rw [step, pow_succ',mul_assoc]
    unfold TrigHolds twice
    dsimp only
    rw [Real.cos_two_mul, sinc_double]
    have ht : Holds (whole 2) (2:ℝ) := by simpa using whole_ok 2
    exact ⟨(ht.mul ih.1.sq).sub unit_ok, ih.2.mul ih.1⟩

set_option maxHeartbeats 750000 in
def center (a : I) : ℤ := (a.lo+a.hi)/2
set_option maxHeartbeats 750000 in
def spread (a : I) : ℤ := max (center a-a.lo) (a.hi-center a)
set_option maxHeartbeats 750000 in
def widen (p : I) (r : ℤ) : I := ⟨p.lo-r,p.hi+r⟩

set_option maxHeartbeats 750000 in
def clipSinc (a : I) : I :=
  if 0 < a.lo then
    let r := (inv a).hi
    cap full ⟨-r,r⟩
  else full

set_option maxHeartbeats 750000 in
lemma clip_ok {a : I} {x : ℝ} (ha : Holds a x) : Holds (clipSinc a) (Real.sinc x) := by
  have h := full_ok (Real.abs_sinc_le_one x)
  unfold clipSinc
  split
  · rename_i hpos
    have hx := (val_pos hpos).trans_le ha.1
    have hs : |Real.sinc x| ≤ val (inv a).hi := by
      rw [Real.sinc_of_ne_zero hx.ne',abs_div,abs_of_pos hx]
      exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one x) hx.le).trans (ha.inv hpos).2
    exact h.cap (by simpa only [Holds,val_neg] using abs_le.mp hs)
  · exact h

set_option maxHeartbeats 750000 in
def trig (a : I) : I × I :=
  let p := step (divN (point (center a)) 32768) 15
  (cap full (widen p.1 (spread a)), cap (clipSinc a) (widen p.2 (up (spread a) 2)))

set_option maxHeartbeats 750000 in
lemma near_center {a : I} {x : ℝ} (ha : Holds a x) : |x-val (center a)| ≤ val (spread a) := by
  rw [spread,val_max,val_sub,val_sub,abs_le]
  constructor
  · linarith only [ha.1, le_max_left (val (center a)-val a.lo) (val a.hi-val (center a))]
  · exact le_max_of_le_right (sub_le_sub ha.2 le_rfl)

set_option maxHeartbeats 750000 in
lemma widen_ok {a : I} {x y : ℝ} {r : ℤ} (ha : Holds a x) (h : |y-x| ≤ val r) :
    Holds (widen a r) y := by
  rw [Holds,widen]
  dsimp only
  rw [val_sub,val_add]
  constructor <;> linarith only [ha.1,ha.2,(abs_le.mp h).1,(abs_le.mp h).2]

set_option maxHeartbeats 750000 in
theorem trig_ok {a : I} {x : ℝ} (ha : Holds a x) : TrigHolds (trig a) x := by
  have hc := step_ok ((point_ok (center a)).divN (by decide : (0:ℤ) < 32768)) 15
  rw [show 2^15*(val (center a)/((32768:ℤ):ℝ)) = val (center a) by push_cast; ring] at hc
  have h := near_center ha
  have hd : val (spread a) / 2 ≤ val (up (spread a) 2) := by
    simpa using (floor_bounds (spread a) (by decide : (0:ℤ) < 2)).2
  exact ⟨(full_ok (Real.abs_cos_le_one x)).cap
    (widen_ok hc.1 ((Real.abs_cos_sub_cos_le x _).trans h)),
    (clip_ok ha).cap (widen_ok hc.2 ((sinc_lipschitz x _).trans
      ((div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)).trans hd)))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
example : (List.range 16).all (fun n =>
    let x := trig (rat (123+n*43) 7)
    decide (x.1.hi-x.1.lo ≤ 1000000000000000 ∧ x.2.hi-x.2.lo ≤ 10000000000000000000)) = true := by
  decide +kernel

end CentralRamp.Spectrum.Box

end

section

/-! A difference of two successive log-tent widths. The second scale
does not require its own estimate of the critical zero sum. -/
noncomputable section
namespace CentralRamp.Spectrum

open GoldbachR581 CentralRamp.ZeroBridge

private lemma double_aux {a b w : ℂ} (hab : a*b = 1) (hw : w ≠ 0) :
    ((a-b)/w)^2 - ((a^2-b^2)/(2*w))^2 =
      -w^2 / 4 * (((a-b)/w)^2)^2 := by
  field_simp
  linear_combination -16 * (a-b)^2 * hab

theorem mellin_double {d : ℝ} (hd : 0 < d) {z : ℂ} (hz : z ≠ 0) :
    GoldbachR581.Triangular.mellin d z - GoldbachR581.Triangular.mellin (2*d) z = -((d : ℂ)*z)^2 / 4 * (GoldbachR581.Triangular.mellin d z)^2 := by
  let t := ((d/2 : ℝ) : ℂ)*z
  have h : Complex.exp t * Complex.exp (-t) = 1 := by
    rw [← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  have h₁ : ((2*d/2 : ℝ) : ℂ)*z = t+t := by dsimp [t]; push_cast; ring
  have h₂ : ((-(2*d/2) : ℝ) : ℂ)*z = -t + -t := by dsimp [t]; push_cast; ring
  have h₃ : ((-(d/2) : ℝ) : ℂ)*z = -t := by dsimp [t]; push_cast; ring
  unfold GoldbachR581.Triangular.mellin
  rw [h₁, h₂, h₃, Complex.exp_add, Complex.exp_add, ← sq, ← sq,
    show ((2*d : ℝ) : ℂ)*z = 2*((d : ℂ)*z) by push_cast; ring]
  exact double_aux h (mul_ne_zero (Complex.ofReal_ne_zero.mpr hd.ne') hz)

theorem thirds_double (X : ℝ) {d : ℝ} (hd : 0 < d) {z : ℂ} (hz : z ≠ 0) :
    laplaceTransform (thirds X d) z - laplaceTransform (thirds X (2*d)) z =
      laplaceTransform (thirds X d) z * (-((d : ℂ)*z)^2 / 4 * GoldbachR581.Triangular.mellin d z) := by
  rw [thirds, thirds, tri_transform hd hz, tri_transform (by positivity) hz,
    ← sub_div, ← mul_sub, mellin_double hd hz]
  ring

theorem norm_thirds_double (X : ℝ) {d : ℝ} (hd : 0 < d) {z : ℂ} (hz : z.re = 1/2) :
    ‖laplaceTransform (thirds X d) z - laplaceTransform (thirds X (2*d)) z‖ =
      ‖laplaceTransform (thirds X d) z‖ * (d^2 * (|z.im|^2 + 1/4) * ‖GoldbachR581.Triangular.mellin d z‖ / 4) := by
  have hz0 : z ≠ 0 := by intro e; norm_num [e] at hz
  have hsq : ‖z‖^2 = |z.im|^2+1/4 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hz, sq_abs]
    ring
  rw [thirds_double X hd hz0, norm_mul, norm_mul, norm_div, norm_neg, norm_pow,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le, mul_pow, hsq]
  congr 1
  norm_num <;> ring <;> simp

/-- For x = d |Im z| the left input is the square of the normalized
envelope, multiplied by 16. This form also handles zeros of the kernel. -/
theorem norm_dyadic_of_bound {X d : ℝ} (hX : 0 < X) (hd : 0 < d)
    {z : ℂ} (hz : z.re = 1/2) {P : ℝ} (hp : 0 ≤ P)
    (hsq : amplitude |z.im| * (d^2 * (|z.im|^2 + 1/4)) * ‖GoldbachR581.Triangular.mellin d z‖^4 ≤ 16*P^2) :
    ‖laplaceTransform (thirds X d) z - laplaceTransform (thirds X (2*d)) z‖ ≤
      Real.sqrt X * (d*P) := by
  rw [norm_thirds_double X hd hz]
  let v := |z.im|^2 + 1/4
  let m := ‖GoldbachR581.Triangular.mellin d z‖
  have hv : 0 < v := by dsimp [v]; positivity
  have hm : 0 ≤ m := norm_nonneg _
  change _ * (d^2 * v * m / 4) ≤ _
  rcases hm.eq_or_lt with he | he
  · rw [← he, mul_zero, zero_div, mul_zero]
    positivity
  have hf : 0 < d^2 * v * m / 4 := by positivity
  rw [← le_div_iff₀ hf, mul_div_assoc]
  apply norm_of_bounds hX hd hz (by positivity) le_rfl le_rfl
  change amplitude |z.im| * (m*v)^2 ≤ v^3 * (d*P/(d^2 * v * m / 4))^2
  change amplitude |z.im| * (d^2*v) * m^4 ≤ 16*P^2 at hsq
  rw [div_pow (d*P), ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hf)]
  linear_combination d^2*v^3/16 * hsq

end CentralRamp.Spectrum
end

end

section

/-! Reduction to two real inequalities on compact height intervals,
and the explicit estimates outside them. -/
noncomputable section
namespace CentralRamp.Spectrum
open GoldbachR581 CentralRamp.ZeroBridge CentralRamp.CompactMoment CentralRamp.RealPoles
open Conjectures.Goldbach.GmUnsmoothPsiApAux (sinh_div_sq_le)

set_option maxHeartbeats 1000000 in
lemma amplitude_nonneg (t : ℝ) : 0 ≤ amplitude t := by
  have hm : 2 * Real.sqrt 2 / 3 ≤ 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact sub_nonneg.mpr ((mul_le_of_le_one_right (by positivity : 0 ≤ 2 * Real.sqrt 2 / 3)
    (Real.cos_le_one (Real.log 2*t))).trans hm)

set_option maxHeartbeats 1000000 in
/-- A small uniform correction suffices when the archimedean shift 1/2
is removed from the tent kernel. -/
private lemma sinc_loss (x : ℝ) : 1 - Real.sinc x ^ 2 ≤ x^2 := by
  rcases le_total 1 |x| with h | h
  · have hh : 1 ≤ |x|^2 := by nlinarith
    rw [sq_abs] at hh
    linarith [sq_nonneg (Real.sinc x)]
  have hu : |x| < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hc := Real.cos_pos_of_mem_Ioo (show x ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2)
    from abs_lt.mp hu)
  have h₁ := pow_le_pow_left₀ hc.le (Real.cos_le_sinc hu) 2
  have h₂ : Real.sin x ^ 2 ≤ x^2 := Real.sin_sq_le_sq
  linarith only [h₁,h₂,Real.sin_sq_add_cos_sq x]

set_option maxHeartbeats 1000000 in
private lemma sinc_eq_trig (d t : ℝ) :
    2 * (1-Real.cos (d*t)) = d^2 * t^2 * Real.sinc (d*t/2)^2 := by
  have he (x : ℝ) : x * Real.sinc x = Real.sin x := by
    by_cases hx : x = 0
    · simp [hx]
    rw [Real.sinc_of_ne_zero hx, mul_div_cancel₀ _ hx]
  calc
    _ = 4 * (Real.sin (d*t/2))^2 := by
        conv_lhs => rw [show d*t = 2*(d*t/2) by ring, Real.cos_two_mul]
        linarith only [Real.sin_sq_add_cos_sq (d*t/2)]
    _ = _ := by rw [← he]; ring

set_option maxHeartbeats 1000000 in
theorem mellin_sinc {d : ℝ} (hd : 0 < d) (hu : d ≤ 1/2)
    {z : ℂ} (hz : z.re = 1/2) :
    ‖GoldbachR581.Triangular.mellin d z‖ ≤ Real.sinc (d*|z.im|/2)^2 + d^2/8 := by
  have hs := sinh_div_sq_le (show 0 < d/4 by positivity) (by linarith)
  rw [div_pow, div_le_iff₀ (by positivity)] at hs
  apply le_of_mul_le_mul_right _ (show 0 < |z.im|^2+1/4 by positivity)
  rw [mellin_norm_eq hd hz, sinc_eq_trig, div_le_iff₀ (by positivity)]
  have hk := sinc_loss (d*|z.im|/2)
  linear_combination hs + d^2/4 * hk + 3/128 * sq_nonneg (d^2) +
    1/16 * sq_nonneg (d^2 * |z.im|)

set_option maxHeartbeats 1000000 in
def radial (x w : ℝ) := Real.sinc (w*x) ^ 2
set_option maxHeartbeats 1000000 in
def boundD (x : ℝ) := radial x (1/2) + 0.000032
set_option maxHeartbeats 1000000 in
def boundL (t : ℝ) := radial t 0.016 + 0.000128

set_option maxHeartbeats 1000000 in
def diffAt (x z : ℝ) :=
  0.5985 * pole 1.25 x -
    (0.0861 * moment 0.97 0.25 x +
      0.1233 * moment 1.44 0.36 x +
      0.022 * moment 2.2 0.48 x +
      0.13688 * (z * Real.sinc (0.42*x)^3))

set_option maxHeartbeats 1000000 in
def lastAt (t z : ℝ) :=
  1.7995 * pole 3.5 t + 1.3935 * pole 18.125 t -
    (0.003881 * moment 0.036 0.0088 t +
     0.004141 * moment 0.056 0.0128 t +
     0.006315 * moment 0.088 0.0224 t +
     0.004654 * (z * Real.sinc (0.0136*t)^3) +
     0.020331 * (z * Real.sinc (0.0304*t)^3) +
     0.055603 * (z * Real.sinc (0.105*t)^3) +
     0.001330 * ((2*z^2-1) * Real.sinc (0.0192*t)^3) +
     0.007517 * ((2*z^2-1) * Real.sinc (0.070*t)^3))

set_option maxHeartbeats 1000000 in
theorem diff_scale {d : ℝ} (hd : 0 < d) (t : ℝ) :
    diffShape d t = d * diffAt (d*t) (Real.cos (Real.log 2*t)) := by
  have h : pole (1.25/d) t = d * pole 1.25 (d*t) := by
    unfold pole
    field_simp
  unfold diffShape diffAt moment
  rw [h]
  simp only [mul_assoc]
  ring

set_option maxHeartbeats 1000000 in
theorem last_shape (t : ℝ) :
    lastShape t = lastAt t (Real.cos (Real.log 2*t)) := by
  unfold lastShape lastAt moment
  rw [mul_assoc 2 (Real.log 2),Real.cos_two_mul]

set_option maxHeartbeats 1000000 in
/-- Sufficient squared estimates for the two reflected interval checks. -/
def GoodD (x z : ℝ) : Prop :=
  0 ≤ diffAt x z ∧
    (1 - 2*Real.sqrt 2/3*z) * ((x^2 + 0.000064) * boundD x ^ 4) ≤
      16 * (diffAt x z)^2

set_option maxHeartbeats 1000000 in
def GoodL (t z : ℝ) : Prop :=
  0 ≤ lastAt t z ∧
    (1 - 2*Real.sqrt 2/3*z) * boundL t ^ 2 ≤
      (t^2 + 1/4) * (lastAt t z)^2

set_option maxHeartbeats 1000000 in
theorem apply_diff {X d : ℝ} (hX : 0 < X) (hd : 0 < d) (hu : d ≤ 2/125)
    {z : ℂ} (hz : z.re = 1/2)
    (h : GoodD (d*|z.im|) (Real.cos (Real.log 2*|z.im|))) :
    ‖laplaceTransform (thirds X d) z - laplaceTransform (thirds X (2*d)) z‖ ≤
      Real.sqrt X * diffShape d |z.im| := by
  rw [diff_scale hd]
  refine norm_dyadic_of_bound hX hd hz h.1 ?_
  have hd2 : d^2 ≤ 0.000256 := by nlinarith
  have h₁ : ‖GoldbachR581.Triangular.mellin d z‖ ≤ boundD (d*|z.im|) := by
    refine (mellin_sinc hd (by linarith) hz).trans ?_
    rw [boundD,radial,show 1/2*(d*|z.im|) = d*|z.im|/2 by ring]
    linarith only [hd2]
  have h₂ : d^2*(|z.im|^2+1/4) ≤ (d*|z.im|)^2+0.000064 := by
    linarith only [hd2]
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul h₂
    (pow_le_pow_left₀ (norm_nonneg _) h₁ 4) (by positivity) (by positivity))
    (amplitude_nonneg _)).trans h.2

set_option maxHeartbeats 1000000 in
theorem apply_last {X : ℝ} (hX : 0 < X) {z : ℂ} (hz : z.re = 1/2)
    (h : GoodL |z.im| (Real.cos (Real.log 2*|z.im|))) :
    ‖laplaceTransform (thirds X (4/125)) z‖ ≤ Real.sqrt X * lastShape |z.im| := by
  rw [last_shape]
  have h₁ : ‖GoldbachR581.Triangular.mellin (4/125) z‖ ≤ boundL |z.im| := by
    refine (mellin_sinc (d := 4/125) (by norm_num) (by norm_num) hz).trans ?_
    rw [boundL,radial,show (4:ℝ)/125*|z.im|/2 = 0.016*|z.im| by ring]
    norm_num
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ |z.im|^2+1/4 by positivity)
  refine norm_of_bounds (d := 4/125) hX (by norm_num) hz h.1 le_rfl h₂ ?_
  unfold amplitude
  linear_combination (|z.im|^2+1/4)^2 * h.2

set_option maxHeartbeats 1000000 in
private lemma scaled_pole {a r k x : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : r ≤ x)
    (h : k*(a^2+r^2) ≤ r^3*a) : k ≤ x^3 * pole a x := by
  have hx0 := hr.trans_le hx
  rw [pole,← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < a^2+r^2 by positivity)
  linear_combination (a^2+x^2)*h + a^3 * pow_le_pow_left₀ hr.le hx 3 +
    a*r^2*x^2 * hx

set_option maxHeartbeats 1000000 in
private lemma scaled_sinc {x s z : ℝ} (hx : 0 < x) (hs : 0 < s) (hz : |z| ≤ 1) :
    x^3 * (z * Real.sinc (s*x)^3) ≤ 1/s^3 := by
  have h : z * Real.sin (s*x)^3 ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_pow]
    exact (mul_le_of_le_one_left (by positivity) hz).trans
      (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _))
  rw [Real.sinc_of_ne_zero (mul_pos hs hx).ne']
  field_simp
  simpa only [mul_comm s x] using h

set_option maxHeartbeats 1000000 in
private lemma scaled_moment {x s : ℝ} (hx : 0 < x) (y : ℝ) (hs : 0 < s) :
    x^3 * moment y s x ≤ 1/s^3 :=
  scaled_sinc hx hs (Real.abs_cos_le_one _)

set_option maxHeartbeats 1000000 in
theorem diff_tail {x : ℝ} (hx : 32 ≤ x) (t : ℝ) :
    8 ≤ x^3 * diffAt x (Real.cos (Real.log 2*t)) := by
  have hx0 : 0 < x := by linarith
  have h := scaled_pole (k := 39) (by norm_num : (0:ℝ) < 1.25) (by norm_num) hx (by norm_num)
  unfold diffAt
  linarith only [h,scaled_moment hx0 0.97 (by norm_num : (0:ℝ) < 0.25),
    scaled_moment hx0 1.44 (by norm_num : (0:ℝ) < 0.36),
    scaled_moment hx0 2.2 (by norm_num : (0:ℝ) < 0.48),
    scaled_sinc hx0 (by norm_num : (0:ℝ) < 0.42) (Real.abs_cos_le_one (Real.log 2*t))]

set_option maxHeartbeats 1000000 in
theorem last_tail {x : ℝ} (hx : 1024 ≤ x) : 10000 ≤ x^3 * lastShape x := by
  have hx0 : 0 < x := by linarith
  have h₁ := scaled_pole (k := 3500) (by norm_num : (0:ℝ) < 3.5) (by norm_num) hx (by norm_num)
  have h₂ := scaled_pole (k := 18000) (by norm_num : (0:ℝ) < 18.125) (by norm_num) hx (by norm_num)
  unfold lastShape
  linarith only [h₁,h₂,scaled_moment hx0 0.036 (by norm_num : (0:ℝ) < 0.0088),
    scaled_moment hx0 0.056 (by norm_num : (0:ℝ) < 0.0128),
    scaled_moment hx0 0.088 (by norm_num : (0:ℝ) < 0.0224),
    scaled_moment hx0 (Real.log 2) (by norm_num : (0:ℝ) < 0.0136),
    scaled_moment hx0 (Real.log 2) (by norm_num : (0:ℝ) < 0.0304),
    scaled_moment hx0 (Real.log 2) (by norm_num : (0:ℝ) < 0.105),
    scaled_moment hx0 (2*Real.log 2) (by norm_num : (0:ℝ) < 0.0192),
    scaled_moment hx0 (2*Real.log 2) (by norm_num : (0:ℝ) < 0.070)]

set_option maxHeartbeats 1000000 in
private lemma diff_tail_sq {x v m P A : ℝ} (hv : 0 < v) (hx : x^2 ≤ v)
    (ha : A ≤ 1.394^2) (hm : 0 ≤ m) (hb : m*v ≤ 4.1)
    (h : 8 ≤ x^3*P) : A*v*m^4 ≤ 16*P^2 := by
  apply le_of_mul_le_mul_right _ (pow_pos hv 3)
  calc
    _ = A * (m*v)^4 := by ring
    _ ≤ 1.394^2 * 4.1^4 := mul_le_mul ha (pow_le_pow_left₀ (by positivity) hb 4)
      (by positivity) (by positivity)
    _ ≤ 16 * 8^2 := by norm_num
    _ ≤ 16 * (x^3 * P)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h 2) (by norm_num)
    _ = 16 * P^2 * (x^2)^3 := by ring
    _ ≤ 16 * P^2 * v^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hx 3) (by positivity)

set_option maxHeartbeats 1000000 in
theorem apply_diff_tail {X d : ℝ} (hX : 0 < X) (hd : 0 < d) (hu : d ≤ 2/125)
    {z : ℂ} (hz : z.re = 1/2) (hx : 32 ≤ d*|z.im|) :
    ‖laplaceTransform (thirds X d) z - laplaceTransform (thirds X (2*d)) z‖ ≤
      Real.sqrt X * diffShape d |z.im| := by
  have h := diff_tail hx |z.im|
  have hpos : 0 < d*|z.im| := by linarith
  have hm := (mellin_bounds hd (by linarith) hz).2
  have hp := nonneg_of_mul_nonneg_right ((by norm_num : (0:ℝ) ≤ 8).trans h)
    (pow_pos hpos 3)
  rw [diff_scale hd]
  apply norm_dyadic_of_bound hX hd hz hp
  refine diff_tail_sq (by positivity) (by nlinarith [sq_nonneg d]) (amplitude_cap _)
    (norm_nonneg _) ?_ h
  have hb : 4*(1+d^2/8) ≤ (4.1:ℝ) := by nlinarith
  unfold tail at hm
  rw [le_div_iff₀ (by positivity)] at hm
  linarith only [hm,hb]

set_option maxHeartbeats 1000000 in
theorem apply_last_tail {X : ℝ} (hX : 0 < X)
    {z : ℂ} (hz : z.re = 1/2) (hx : 1024 ≤ |z.im|) :
    ‖laplaceTransform (thirds X (4/125)) z‖ ≤ Real.sqrt X * lastShape |z.im| := by
  have h := last_tail hx
  have hp := nonneg_of_mul_nonneg_right ((by norm_num : (0:ℝ) ≤ 10000).trans h)
    (pow_pos (by linarith : 0 < |z.im|) 3)
  refine norm_of_bounds (d := 4/125) hX (by norm_num) hz hp (amplitude_cap _)
    (mellin_bounds (by norm_num) (by norm_num) hz).2 ?_
  calc
    _ ≤ (10000:ℝ)^2 := by norm_num [tail]
    _ ≤ (|z.im|^3 * lastShape |z.im|)^2 := pow_le_pow_left₀ (by norm_num) h 2
    _ = (|z.im|^2)^3 * lastShape |z.im|^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _)
      (by linarith : |z.im|^2 ≤ |z.im|^2+1/4) 3) (sq_nonneg _)

end CentralRamp.Spectrum
end

/-! Integer Bernstein certificates for a quadratic and its square.
All ordinate boxes share the same independent angle variable. -/
namespace CentralRamp.Spectrum.Box

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
def positive (h₀ h₁ h₂ r₀ r₁ d : ℤ) : Bool :=
  decide (0 ≤ h₀ ∧ 0 ≤ h₁ ∧ 0 ≤ h₂ ∧
    r₀ ≤ d*h₀^2 ∧
    3*r₀+r₁ ≤ d*(2*h₀*h₁) ∧
    3*r₀+3*r₁ ≤ d*(h₁^2+2*h₀*h₂) ∧
    r₀+3*r₁ ≤ d*(2*h₁*h₂) ∧
    r₁ ≤ d*h₂^2)

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
private lemma positive_sound {h₀ h₁ h₂ r₀ r₁ d : ℤ}
    (hp : positive h₀ h₁ h₂ r₀ r₁ d = true)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u+v=1) :
    0 ≤ (h₀:ℝ)*u^2 + h₁*u*v + h₂*v^2 ∧
    (r₀:ℝ)*u + r₁*v ≤ d * (h₀*u^2 + h₁*u*v + h₂*v^2)^2 := by
  unfold positive at hp
  obtain ⟨a,b,c,h0,h1,h2,h3,h4⟩ := of_decide_eq_true hp
  have a' : (0:ℝ) ≤ h₀ := by exact_mod_cast a
  have b' : (0:ℝ) ≤ h₁ := by exact_mod_cast b
  have c' : (0:ℝ) ≤ h₂ := by exact_mod_cast c
  constructor
  · positivity
  have e0 : (r₀:ℝ) ≤ d*(h₀:ℝ)^2 := by exact_mod_cast h0
  have e1 : 3*(r₀:ℝ)+r₁ ≤ d*(2*(h₀:ℝ)*h₁) := by exact_mod_cast h1
  have e2 : 3*(r₀:ℝ)+3*r₁ ≤ d*((h₁:ℝ)^2+2*h₀*h₂) := by exact_mod_cast h2
  have e3 : (r₀:ℝ)+3*r₁ ≤ d*(2*(h₁:ℝ)*h₂) := by exact_mod_cast h3
  have e4 : (r₁:ℝ) ≤ d*(h₂:ℝ)^2 := by exact_mod_cast h4
  calc
    _ = ((r₀:ℝ)*u + r₁*v) * (u+v)^3 := by rw [he]; ring
    _ ≤ _ := by
      linear_combination u^4 * e0 + u^3*v * e1 + u^2*v^2 * e2 + u*v^3 * e3 + v^4 * e4

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
def bern (a b c g p l r : ℤ) : Bool :=
  let h₀ := (a+c)*scale^2-b*l*scale-2*c*l^2
  let h₁ := 2*(a+c)*scale^2-b*(l+r)*scale-4*c*l*r
  let h₂ := (a+c)*scale^2-b*r*scale-2*c*r^2
  let r₀ := g*scale^5*(1000001*scale-942809*l)
  let r₁ := g*scale^5*(1000001*scale-942809*r)
  positive h₀ h₁ h₂ r₀ r₁ (1000000*p)

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
noncomputable def polynomial (a b c z : ℝ) : ℝ := a - b*z - c*(2*z^2-1)
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
noncomputable def major (z : ℝ) : ℝ := 1.000001 - 0.942809*z

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
private lemma interpolate {l r x : ℝ} (hl : l ≤ x) (hr : x ≤ r) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v=1 ∧ x = l*u+r*v := by
  rcases (hl.trans hr).eq_or_lt with h | h
  · exact ⟨1,0,by norm_num,le_rfl,by ring,by linarith⟩
  have hp : 0 < r-l := by linarith
  refine ⟨(r-x)/(r-l),(x-l)/(r-l),div_nonneg (by linarith) hp.le,
    div_nonneg (by linarith) hp.le,?_,?_⟩
  all_goals field_simp <;> ring

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
private lemma poly_eval (a b c l r s u v : ℝ) (hs : 0 < s) (he : u+v=1) :
    ((a+c)*s^2-b*l*s-2*c*l^2)*u^2 +
    (2*(a+c)*s^2-b*(l+r)*s-4*c*l*r)*u*v +
    ((a+c)*s^2-b*r*s-2*c*r^2)*v^2 =
    s^3 * polynomial (a/s) (b/s) (c/s) (l/s*u+r/s*v) := by
  unfold polynomial
  rw [show v = 1-u by linarith]
  field_simp
  ring

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
private lemma major_eval (g l r s u v : ℝ) (hs : 0 < s) (he : u+v=1) :
    g*s^5*(1000001*s-942809*l)*u + g*s^5*(1000001*s-942809*r)*v =
      1000000*s^7*(g/s*major (l/s*u+r/s*v)) := by
  unfold major
  rw [show v = 1-u by linarith]
  field_simp
  ring

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
def Pass (a b c g p : ℤ) (z : ℝ) : Prop :=
  0 ≤ polynomial (val a) (val b) (val c) z ∧
    val g * major z ≤ val p * polynomial (val a) (val b) (val c) z ^ 2

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
lemma bern_sound {a b c g p l r : ℤ} {z : ℝ} (h : bern a b c g p l r = true)
    (hl : val l ≤ z) (hr : z ≤ val r) : Pass a b c g p z := by
  obtain ⟨u,v,hu,hv,he,heq⟩ := interpolate hl hr
  unfold bern at h
  dsimp only at h
  have hh := positive_sound h hu hv he
  push_cast at hh
  have hs := scale_pos
  have e := poly_eval a b c l r scale u v hs he
  have e' := major_eval g l r scale u v hs he
  rw [e, e'] at hh
  rw [heq]
  unfold Pass val
  constructor
  · exact nonneg_of_mul_nonneg_right hh.1 (pow_pos hs 3)
  · apply le_of_mul_le_mul_left _ (show (0:ℝ) < 1000000*(scale:ℝ)^7 by positivity)
    refine hh.2.trans_eq ?_
    field_simp

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
def splitBern (a b c g p : ℤ) : ℕ → ℤ → ℤ → Bool
  | 0,l,r => bern a b c g p l r
  | n+1,l,r =>
      bern a b c g p l r ||
        (splitBern a b c g p n l ((l+r)/2) && splitBern a b c g p n ((l+r)/2) r)

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
lemma split_sound {a b c g p l r : ℤ} {n : ℕ} {z : ℝ}
    (h : splitBern a b c g p n l r = true) (hl : val l ≤ z) (hr : z ≤ val r) :
    Pass a b c g p z := by
  induction n generalizing l r with
  | zero => exact bern_sound h hl hr
  | succ n ih =>
    rw [splitBern,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with hp | ⟨hp,hq⟩
    · exact bern_sound hp hl hr
    rcases le_total z (val ((l+r)/2)) with hm | hm
    · exact ih hp hl hm
    · exact ih hq hm hr

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
/-- Coefficient boxes for the majorant and the positive factors
on the two sides of the squared comparison. -/
structure Test where
  a : I
  b : I
  c : I
  g : I
  p : I
  z : I

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
def Test.check (T : Test) : Bool :=
  decide (0 ≤ T.p.lo) &&
  splitBern (T.a.lo - spread T.b - spread T.c) (center T.b) (center T.c)
    T.g.hi T.p.lo 10 T.z.lo T.z.hi

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
lemma major_le {z : ℝ} (hz : |z| ≤ 1) :
    1 - 2*Real.sqrt 2/3*z ≤ major z := by
  have hp := Real.sqrt_nonneg 2
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have he : |0.942809 - 2*Real.sqrt 2/3| ≤ 0.000001 := by
    rw [abs_le]
    constructor <;> nlinarith
  have ha := mul_le_mul he hz (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at ha
  unfold major
  linarith only [(le_abs_self _).trans ha]

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
lemma major_nonneg {z : ℝ} (hz : |z| ≤ 1) : 0 ≤ major z := by
  unfold major
  linarith only [(abs_le.mp hz).2]

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
private lemma coeff_change {b : I} {x z : ℝ} (hb : Holds b x) (hz : |z| ≤ 1) :
    x*z ≤ val (center b)*z + val (spread b) := by
  have h := near_center hb
  have hm := mul_le_mul h hz (abs_nonneg _) ((abs_nonneg _).trans h)
  rw [← abs_mul] at hm
  linarith only [(le_abs_self _).trans hm]

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
lemma quadratic_abs {z : ℝ} (hz : |z| ≤ 1) : |2*z^2-1| ≤ 1 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at h
  rw [abs_le]
  constructor <;> linarith [sq_nonneg z]

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
theorem Test.sound {T : Test} {a b c g p z : ℝ} (ht : T.check = true)
    (ha : Holds T.a a) (hb : Holds T.b b) (hc : Holds T.c c)
    (hg : Holds T.g g) (hp : Holds T.p p) (hs : Holds T.z z)
    (hz : |z| ≤ 1) (hg0 : 0 ≤ g) :
    0 ≤ polynomial a b c z ∧
      (1 - 2*Real.sqrt 2/3*z) * g ≤ p * (polynomial a b c z)^2 := by
  rw [Test.check,Bool.and_eq_true] at ht
  have hh := split_sound ht.2 hs.1 hs.2
  have hm : polynomial (val (T.a.lo - spread T.b - spread T.c))
      (val (center T.b)) (val (center T.c)) z ≤ polynomial a b c z := by
    rw [val_sub,val_sub]
    unfold polynomial
    linarith only [ha.1,coeff_change hb hz,coeff_change hc (quadratic_abs hz)]
  have hp0 : 0 ≤ val T.p.lo := by simpa using val_le (of_decide_eq_true ht.1)
  refine ⟨hh.1.trans hm, ?_⟩
  exact ((mul_le_mul (major_le hz) hg.2 hg0 (major_nonneg hz)).trans_eq
    (mul_comm _ _)).trans (hh.2.trans
      (mul_le_mul hp.1 (pow_le_pow_left₀ hh.1 hm 2) (sq_nonneg _) (hp0.trans hp.1)))

end CentralRamp.Spectrum.Box

/-! Two interval programs, with semantic proofs for every input box. -/
namespace CentralRamp.Spectrum.Box
open CentralRamp.RealPoles CentralRamp.CompactMoment

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
/-- Start sinc at the cubic approximation to sin, so the small ordinates
need only two or four halvings. -/
def initialSinc (p : I) : I :=
  let v := sq p
  let b := sub unit (divN v 6)
  ⟨b.lo,(add b (divN (sq v) 100)).hi⟩

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
lemma initial_ok {p : I} {x : ℝ} (hp : Holds p x) (hx : 0 ≤ x) (hu : x ≤ 1) :
    Holds (initialSinc p) (Real.sinc x) := by
  have hb := unit_ok.sub (hp.sq.divN (by decide : (0:ℤ) < 6))
  have he := hb.add (hp.sq.sq.divN (by decide : (0:ℤ) < 100))
  have h : 1-x^2/6 ≤ Real.sinc x ∧ Real.sinc x ≤ 1-x^2/6+x^4/100 := by
    rcases hx.eq_or_lt with h | h
    · subst x; simp
    have h₁ := Real.sin_ge_sub_cube hx
    have h₂ := (abs_le.mp (Real.sin_bound (x := x) (by rwa [abs_of_nonneg hx]))).2
    rw [abs_of_nonneg hx] at h₂
    rw [Real.sinc_of_ne_zero h.ne',le_div_iff₀ h,div_le_iff₀ h]
    constructor <;> linarith only [h₁,h₂]
  constructor
  · refine hb.1.trans ?_
    push_cast
    exact h.1
  · refine le_trans ?_ he.2
    push_cast
    linarith only [h.2]

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
def fastStep (p : I) : ℕ → I × I
  | 0 => if 0 ≤ p.lo ∧ p.hi ≤ scale then (taylor p,initialSinc p) else (full,full)
  | n+1 =>
    let q := fastStep p n
    let v := sq q.1
    (sub (add v v) unit, mul q.2 q.1)

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
lemma whole_trig {x : ℝ} (hx : |x| ≤ 1) : Holds full x := by
  simpa [Holds,full] using abs_le.mp hx

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
lemma fastStep_ok {p : I} {x : ℝ} (hp : Holds p x) (n : ℕ) :
    TrigHolds (fastStep p n) (2^n*x) := by
  induction n with
  | zero =>
    rw [fastStep,pow_zero,one_mul]
    split
    · rename_i h
      have hx : 0 ≤ x := by simpa using (val_le h.1).trans hp.1
      have hu : x ≤ 1 := by simpa using hp.2.trans (val_le h.2)
      exact ⟨taylor_ok hp hx,initial_ok hp hx hu⟩
    · exact ⟨whole_trig (Real.abs_cos_le_one x),whole_trig (Real.abs_sinc_le_one x)⟩
  | succ n ih =>
    rw [fastStep, pow_succ',mul_assoc]
    unfold TrigHolds
    dsimp only
    rw [Real.cos_two_mul, sinc_double, two_mul (Real.cos _ ^ 2)]
    exact ⟨(ih.1.sq.add ih.1.sq).sub unit_ok, ih.2.mul ih.1⟩

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
def levels (a : I) : ℕ :=
  if a.hi ≤ scale then 2 else if a.hi ≤ 4*scale then 4 else
  if a.hi ≤ 16*scale then 6 else if a.hi ≤ 64*scale then 8 else 12

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
def fastTrig (a : I) : I × I :=
  let n := levels a
  let p := fastStep (divN (point (center a)) (2^n)) n
  (cap full (widen p.1 (spread a)), cap (clipSinc a) (widen p.2 (up (spread a) 2)))

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
theorem fastTrig_ok {a : I} {x : ℝ} (ha : Holds a x) : TrigHolds (fastTrig a) x := by
  let n := levels a
  have hc := fastStep_ok ((point_ok (center a)).divN (by positivity : (0:ℤ) < 2^n)) n
  push_cast at hc
  rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0)] at hc
  have h := near_center ha
  have hd : val (spread a) / 2 ≤ val (up (spread a) 2) := by
    simpa using (floor_bounds (spread a) (by decide : (0:ℤ) < 2)).2
  exact ⟨(whole_trig (Real.abs_cos_le_one x)).cap
    (widen_ok hc.1 ((Real.abs_cos_sub_cos_le x _).trans h)),
    (clip_ok ha).cap (widen_ok hc.2 ((sinc_lipschitz x _).trans
      ((div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)).trans hd)))⟩

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
def micro (n : ℤ) : I := point (n * 1000000000000000000)
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
def times (w : ℤ) (x : I) := mul (micro w) x
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
def poleI (a aa : ℤ) (x : I) := times a (inv (add (micro aa) (sq x)))
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
def wave (k : ℤ) (x : I) := cube (fastTrig (times k x)).2
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
def harm (w k : ℤ) (x : I) := times w (wave k x)
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
def localWave (w m k : ℤ) (x : I) :=
  times w (mul (fastTrig (times m x)).1 (wave k x))

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
def logTwo : I := ⟨693147180000000000000000,693147181000000000000000⟩
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
def angle (x : I) := (fastTrig (mul logTwo x)).1

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
def diffTest (x : I) : Test where
  a := sub (times 598500 (poleI 1250000 1562500 x))
    (add (add (localWave 86100 970000 250000 x) (localWave 123300 1440000 360000 x))
      (localWave 22000 2200000 480000 x))
  b := harm 136880 420000 x
  c := whole 0
  g := mul (add (sq x) (micro 64)) (sq (sq (add (sq (fastTrig (times 500000 x)).2) (micro 32))))
  p := whole 16
  z := full

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
def lastTest (x : I) : Test where
  a := sub (add (times 1799500 (poleI 3500000 12250000 x))
                (times 1393500 (poleI 18125000 328515625 x)))
    (add (add (localWave 3881 36000 8800 x) (localWave 4141 56000 12800 x))
      (localWave 6315 88000 22400 x))
  b := add (add (harm 4654 13600 x) (harm 20331 30400 x)) (harm 55603 105000 x)
  c := add (harm 1330 19200 x) (harm 7517 70000 x)
  g := sq (add (sq (fastTrig (times 16000 x)).2) (micro 128))
  p := add (sq x) (micro 250000)
  z := angle x

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
lemma micro_ok {n : ℤ} {r : ℝ} (h : (n:ℝ) / 1000000 = r) : Holds (micro n) r := by
  subst r
  unfold micro
  have hv : val (n * 1000000000000000000) = (n:ℝ)/1000000 := by
    unfold val scale
    push_cast
    ring
  rw [← hv]
  exact point_ok _

variable {x : I} {t : ℝ}

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
lemma times_ok {w : ℤ} {r : ℝ} (hx : Holds x t) (h : (w:ℝ)/1000000 = r) :
    Holds (times w x) (r*t) :=
  (micro_ok h).mul hx

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
lemma pole_ok {a aa : ℤ} {r : ℝ} (hx : Holds x t)
    (ha : (a:ℝ)/1000000 = r) (haa : (aa:ℝ)/1000000 = r^2) (hp : 0 < (micro aa).lo) :
    Holds (poleI a aa x) (pole r t) := by
  have hn : 0 < (add (micro aa) (sq x)).lo := add_pos_of_pos_of_nonneg hp (le_max_left _ _)
  rw [pole,show r/(r^2+t^2) = r*(1/(r^2+t^2)) by ring]
  exact times_ok (((micro_ok haa).add hx.sq).inv hn) ha

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
lemma wave_ok {k : ℤ} {s : ℝ} (hx : Holds x t) (hk : (k:ℝ)/1000000 = s) :
    Holds (wave k x) (Real.sinc (s*t)^3) :=
  (fastTrig_ok (times_ok hx hk)).2.cube

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
lemma harm_ok {w k : ℤ} {r s : ℝ} (hx : Holds x t)
    (hw : (w:ℝ)/1000000 = r) (hk : (k:ℝ)/1000000 = s) :
    Holds (harm w k x) (r * Real.sinc (s*t)^3) :=
  times_ok (wave_ok hx hk) hw

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
lemma local_ok {w m k : ℤ} {r y s : ℝ} (hx : Holds x t)
    (hw : (w:ℝ)/1000000 = r) (hm : (m:ℝ)/1000000 = y) (hk : (k:ℝ)/1000000 = s) :
    Holds (localWave w m k x) (r * moment y s t) :=
  times_ok ((fastTrig_ok (times_ok hx hm)).1.mul (wave_ok hx hk)) hw

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
lemma angle_ok (hx : Holds x t) : Holds (angle x) (Real.cos (Real.log 2*t)) := by
  have hl : Holds logTwo (Real.log 2) := by
    norm_num [Holds,logTwo,val,scale]
    constructor <;> linarith only [Real.log_two_gt_d9,Real.log_two_lt_d9]
  exact (fastTrig_ok (hl.mul hx)).1

noncomputable section

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
def diffA (t : ℝ) := 0.5985 * pole 1.25 t -
  (0.0861 * moment 0.97 0.25 t + 0.1233 * moment 1.44 0.36 t +
   0.022 * moment 2.2 0.48 t)

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
def diffB (t : ℝ) := 0.13688 * Real.sinc (0.42*t)^3

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
def lastA (t : ℝ) := 1.7995 * pole 3.5 t + 1.3935 * pole 18.125 t -
  (0.003881 * moment 0.036 0.0088 t +
   0.004141 * moment 0.056 0.0128 t +
   0.006315 * moment 0.088 0.0224 t)

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
def lastB (t : ℝ) := 0.004654 * Real.sinc (0.0136*t)^3 +
  0.020331 * Real.sinc (0.0304*t)^3 +
  0.055603 * Real.sinc (0.105*t)^3

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
def lastC (t : ℝ) := 0.001330 * Real.sinc (0.0192*t)^3 +
  0.007517 * Real.sinc (0.070*t)^3

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
lemma diffA_ok (hx : Holds x t) : Holds (diffTest x).a (diffA t) := by
  unfold diffA
  dsimp only [diffTest]
  refine Holds.sub (times_ok (pole_ok hx ?_ ?_ ?_) ?_)
    (Holds.add (Holds.add (local_ok hx ?_ ?_ ?_) (local_ok hx ?_ ?_ ?_)) (local_ok hx ?_ ?_ ?_))
  all_goals norm_num [micro,point]

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
lemma lastA_ok (hx : Holds x t) : Holds (lastTest x).a (lastA t) := by
  unfold lastA
  dsimp only [lastTest]
  refine Holds.sub (Holds.add (times_ok (pole_ok hx ?_ ?_ ?_) ?_)
    (times_ok (pole_ok hx ?_ ?_ ?_) ?_))
    (Holds.add (Holds.add (local_ok hx ?_ ?_ ?_) (local_ok hx ?_ ?_ ?_)) (local_ok hx ?_ ?_ ?_))
  all_goals norm_num [micro,point]

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
theorem diffTest_sound (hx : Holds x t) {z : ℝ} (hz : |z| ≤ 1)
    (h : (diffTest x).check = true) : GoodD t z := by
  have e : diffAt t z = polynomial (diffA t) (diffB t) 0 z := by
    unfold diffAt polynomial diffA diffB
    ring
  rw [GoodD,e]
  have hf : Holds full z := by simpa [Holds,full] using abs_le.mp hz
  refine Test.sound h (diffA_ok hx) ?_ ?_ ?_ ?_ hf hz (by positivity)
  · change Holds (harm 136880 420000 x) (diffB t)
    unfold diffB
    exact harm_ok hx (by norm_num) (by norm_num)
  · change Holds (whole 0) 0
    simpa using whole_ok 0
  · dsimp only [diffTest,boundD,radial]
    rw [show ∀ a : ℝ, a^4 = (a^2)^2 from fun a => by ring]
    refine Holds.mul (Holds.add hx.sq (micro_ok ?_))
      (Holds.add (fastTrig_ok (times_ok hx ?_)).2.sq (micro_ok ?_)).sq.sq
    all_goals norm_num
  · change Holds (whole 16) 16
    simpa using whole_ok 16

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
theorem lastTest_sound (hx : Holds x t) (h : (lastTest x).check = true) :
    GoodL t (Real.cos (Real.log 2*t)) := by
  have e (z : ℝ) : lastAt t z = polynomial (lastA t) (lastB t) (lastC t) z := by
    unfold lastAt polynomial lastA lastB lastC
    ring
  rw [GoodL,e]
  refine Test.sound h (lastA_ok hx) ?_ ?_ ?_ ?_ (angle_ok hx) (Real.abs_cos_le_one _) (sq_nonneg _)
  · dsimp only [lastTest,lastB]
    refine Holds.add (Holds.add (harm_ok hx ?_ ?_) (harm_ok hx ?_ ?_)) (harm_ok hx ?_ ?_)
    all_goals norm_num
  · dsimp only [lastTest,lastC]
    refine Holds.add (harm_ok hx ?_ ?_) (harm_ok hx ?_ ?_)
    all_goals norm_num
  · dsimp only [lastTest,boundL,radial]
    refine (Holds.add (fastTrig_ok (times_ok hx ?_)).2.sq (micro_ok ?_)).sq
    all_goals norm_num
  · dsimp only [lastTest]
    exact hx.sq.add (micro_ok (by norm_num))

end
end CentralRamp.Spectrum.Box

namespace CentralRamp.Spectrum.Box

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
def checkBox (last : Bool) (x : I) : Bool :=
  if last then (lastTest x).check else (diffTest x).check

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
def coversAt (last : Bool) (t : ℝ) : Prop :=
  if last then GoodL t (Real.cos (Real.log 2*t)) else
    ∀ z : ℝ, |z| ≤ 1 → GoodD t z

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
def Covers (last : Bool) (l r : ℤ) : Prop :=
  ∀ t : ℝ, val l ≤ t → t ≤ val r → coversAt last t

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
def checkRows (last : Bool) (r : ℤ) : ℤ → List ℤ → Bool
  | l, [] => checkBox last ⟨l,r⟩
  | l, c::cs => checkBox last ⟨l,c⟩ && checkRows last r c cs

variable {last : Bool} {l c r : ℤ}

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
lemma Covers.join (h₀ : Covers last l c) (h₁ : Covers last c r) : Covers last l r := by
  intro t hl hr
  rcases le_total t (val c) with hc | hc
  · exact h₀ t hl hc
  · exact h₁ t hc hr

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
lemma single (h : checkBox last ⟨l,r⟩ = true) : Covers last l r := by
  intro t hl hr
  have hx : Holds ⟨l,r⟩ t := ⟨hl,hr⟩
  cases last
  · exact fun _ hz => diffTest_sound hx hz h
  · exact lastTest_sound hx h

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
theorem certify (cuts : List ℤ) (h : checkRows last r l cuts = true) :
    Covers last l r := by
  induction cuts generalizing l with
  | nil => exact single h
  | cons c cs ih =>
    rw [checkRows,Bool.and_eq_true] at h
    exact (single h.1).join (ih h.2)

end CentralRamp.Spectrum.Box

namespace CentralRamp.Spectrum.Box

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem diff0 : Covers false 0 1062500000000000000000000 := by
  exact certify [
    500000000000000000000000, 625000000000000000000000, 687500000000000000000000, 750000000000000000000000,
    812500000000000000000000, 875000000000000000000000, 906250000000000000000000, 937500000000000000000000,
    968750000000000000000000, 1000000000000000000000000, 1031250000000000000000000] (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem last0 : Covers true 0 46875000000000000000000 := by
  exact certify [
    3906250000000000000000, 7812500000000000000000, 11718750000000000000000, 15625000000000000000000,
    19531250000000000000000, 23437500000000000000000, 27343750000000000000000, 31250000000000000000000,
    35156250000000000000000, 39062500000000000000000, 42968750000000000000000] (by decide +kernel)

end CentralRamp.Spectrum.Box

end

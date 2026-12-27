import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Spectral
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.BernsteinCert

section
noncomputable section
namespace Arbor.LowScalar

open BernsteinCert

def k : ℝ := 43 / 10

def taper (x : ℝ) : ℝ :=
  1 + (1-x) + (1-x)^2/2 + (1-x)^3/6 + (1-x)^4/18

def denom (x : ℝ) : ℝ :=
  1 + (x-1) + (x-1)^2/2 + (x-1)^3/6 + (x-1)^4/24

def capL (x v : ℝ) : ℝ := (x^2 - (14/15)*v^2) * taper x

def capH (x v : ℝ) : ℝ := (x^2 - v^2) * (1+(x+v-1)^2/15)

def capT (x v : ℝ) : ℝ := (16/15) * (x^2-v^2)

def price (S P b x : ℝ) : ℝ := S * (P-b) * Real.exp (1-x+3/4*b)

def dual (a x : ℝ) : ℝ := 1 - (1-4*a*k)*(1-2*x)

def disc (a x r N D w : ℝ) : ℝ :=
  4 * (a*k^2*D-N/3) * (w*x*D + a*r^2*D - N) - ((w+2*a*k*r)*D-N)^2

def Goal (a x r F y : ℝ) : Prop :=
  F * Real.exp (y - y^2/6) ≤ x+y + a*(r+k*y)^2 + (1-4*a*k)*max 0 (-x-y)

def Positive (a d x v : ℝ) : Prop :=
  if x ≤ 1/2 then 0 ≤ disc a x (x-1+d*v) (capL x v) 1 (dual a x)
  else if x ≤ 1 then 0 ≤ disc a x (x-1+d*v) (capL x v) 1 1
  else if x ≤ 2 then 0 ≤ disc a x (x-1+d*v) (capH x v) (denom x) 1
  else 0 ≤ disc a x (x-1+d*v) (capT x v) (denom x) 1

theorem quad_nonneg {A B C : ℝ} (h : 0 < A) (hc : 0 ≤ 4*A*C-B^2) (y : ℝ) :
    0 ≤ A*y^2+B*y+C := by
  have he : (2*A*y+B)^2 + (4*A*C-B^2) = 4*A*(A*y^2+B*y+C) := by ring
  exact nonneg_of_mul_nonneg_right (he ▸ add_nonneg (sq_nonneg _) hc) (by positivity)

theorem from_disc {a x r N D w F : ℝ}
    (ha : 2/3 < a*k^2) (hw1 : 4*a*k ≤ w) (hw2 : w ≤ 1)
    (hF : 0 ≤ F) (hD : 0 < D) (hN : F*D ≤ N) (hu : N ≤ 2*D)
    (h : 0 ≤ disc a x r N D w) (y : ℝ) : Goal a x r F y := by
  have hA : 0 < a*k^2*D-N/3 := by
    linarith only [hu, mul_lt_mul_of_pos_right ha hD]
  have hc := quad_nonneg (B := (w+2*a*k*r)*D-N) (C := w*x*D + a*r^2*D - N) hA h y
  have hs : F * (1+y+y^2/3) ≤ w*(x+y) + a*(r+k*y)^2 := by
    have hp : 0 ≤ 1+y+y^2/3 := by nlinarith only [sq_nonneg (y+3/2)]
    apply le_of_mul_le_mul_right _ hD
    linarith only [hc,mul_le_mul_of_nonneg_right hN hp]
  have hw : w*(x+y) ≤ x+y+(1-4*a*k)*max 0 (-x-y) := by
    rcases le_total (-x-y) 0 with ht|ht
    · rw [max_eq_left ht,mul_zero,add_zero]
      exact mul_le_of_le_one_left (by linarith only [ht]) hw2
    · rw [max_eq_right ht]
      linarith only [mul_le_mul_of_nonneg_right hw1 ht]
  unfold Goal
  linarith only [hs,hw,mul_le_mul_of_nonneg_left (exp_quadratic y) hF]

theorem denom_pos {x : ℝ} (hx : 1 ≤ x) : 0 < denom x := by
  have ht : 0 ≤ x-1 := sub_nonneg.mpr hx
  unfold denom
  positivity

theorem denom_lower {x : ℝ} (hx : 1 ≤ x) : 2 * x^2 ≤ 3 * denom x := by
  have ht : 0 ≤ x-1 := sub_nonneg.mpr hx
  have h : 0 ≤ (x-1-1)^2 * ((x-1)^2+6*(x-1)+7) := by positivity
  unfold denom
  linarith only [h]

theorem denom_exp {x : ℝ} (hx : 1 ≤ x) :
    Real.exp (1-x) * denom x ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left (exp_ge_D4 (sub_nonneg.mpr hx)) (Real.exp_pos (1-x)).le
  rw [← Real.exp_add,show 1-x+(x-1)=0 by ring,Real.exp_zero] at h
  exact h

theorem taper_exp {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) : Real.exp (1-x) ≤ taper x := by
  have h := exp_le_deg4 (B := 1) (C := 1/18) (sub_nonneg.mpr hu) (by linarith) (by norm_num) (by norm_num)
  unfold taper
  linarith only [h]

theorem capL_le {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (v : ℝ) : capL x v ≤ 2 * 1 := by
  have hp : 0 ≤ taper x := (Real.exp_pos _).le.trans (taper_exp hx hu)
  have h : x * taper x ≤ 1 := by
    have hc : 0 ≤ 1-x := sub_nonneg.mpr hu
    have h0 : 0 ≤ (1-x)^2/2 + (1-x)^3/3 + (1-x)^4/9 + (1-x)^5/18 := by positivity
    unfold taper
    linarith only [h0]
  unfold capL
  linarith only [mul_le_mul_of_nonneg_left h hx, hu,
    mul_nonneg (sq_nonneg v) hp]

theorem capH_le {x v : ℝ} (hx : 1 ≤ x) (hu : x ≤ 2) (hl : -x ≤ v) (hv : v ≤ x) :
    capH x v ≤ 2 * denom x := by
  have hQ : 0 ≤ x^2 - v^2 := by nlinarith only [hl,hv]
  have h1 : capH x v ≤ 4 / 3 * x^2 := by
    unfold capH
    rcases le_total (x+v) 3 with h|h
    · have hp : (x+v-1)^2 ≤ 4 := by nlinarith only [h,hl]
      linarith only [mul_le_mul_of_nonneg_left hp hQ,sq_nonneg v, sq_nonneg x]
    · have hp : (x+v-1)^2 ≤ 9 := by nlinarith only [h,hv,hu]
      have hq : x^2 ≤ 4*v^2 := by nlinarith only [hu,h,hx]
      linarith only [mul_le_mul_of_nonneg_left hp hQ,hq,sq_nonneg x]
  linarith only [h1,denom_lower hx]

theorem capT_le {x : ℝ} (hx : 1 ≤ x) (v : ℝ) :
    capT x v ≤ 2 * denom x := by
  unfold capT
  linarith only [sq_nonneg v,sq_nonneg x, denom_lower hx]

end Arbor.LowScalar
end
end

section
noncomputable section
namespace Arbor.LowScalar

open BernsteinCert

def fifth (x : ℝ) : ℝ := 1+x+x^2/2+x^3/6+x^4/24+x^5/120

theorem fifth_bound (x : ℝ) : fifth x ≤ Real.exp x := by
  rcases le_total 0 x with h|h
  · exact exp_ge_D5 h
  let f : ℝ → ℝ := fun s => Real.exp s * fifth (-s)
  have hf : AntitoneOn f (Set.Ici 0) := by
    apply antitoneOn_Ici_of_hasDerivAt_nonpos
      (f' := fun t => -(Real.exp t * t ^ 5 / 120))
    · intro t _
      have hx : HasDerivAt (fun s : ℝ => -s) (-1) t := by
        simpa using (hasDerivAt_id t).fun_neg
      have h1 := (hasDerivAt_const t (1 : ℝ)).fun_add hx
      have h2 := (hx.fun_pow 2).div_const (2 : ℝ)
      have h3 := (hx.fun_pow 3).div_const (6 : ℝ)
      have h4 := (hx.fun_pow 4).div_const (24 : ℝ)
      have h5 := (hx.fun_pow 5).div_const (120 : ℝ)
      have hp := (((h1.fun_add h2).fun_add h3).fun_add h4).fun_add h5
      convert (Real.hasDerivAt_exp t).fun_mul hp using 1
      · rfl
      · norm_num
        ring
    · intro t ht
      have h0 : 0 ≤ t := ht
      exact neg_nonpos.mpr (by positivity)
  have hn := hf (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (neg_nonneg.mpr h)) (neg_nonneg.mpr h)
  have he : f 0 = 1 := by norm_num [f, fifth]
  rw [he] at hn
  change Real.exp (-x) * fifth (- -x) ≤ 1 at hn
  rw [neg_neg] at hn
  have hh := mul_le_mul_of_nonneg_left hn (Real.exp_pos x).le
  rwa [← mul_assoc, ← Real.exp_add,add_neg_cancel, Real.exp_zero,one_mul,mul_one] at hh

def shield (y : ℝ) : ℝ := 51/50+y+22/75*y^2

def gap (y : ℝ) : ℝ := shield y * fifth (y^2/6-y) - 1

private def mid : List ℤ :=
  [2799360, -2799360, -3732480, 4665600, 544320, -1384128, 797040, -441504,
    229590, -72810, 12813, -1170, 44]

private def tailL : List ℤ :=
  [64924701440, 141552019200, 140410521600, 83799161600, 33491442240, 9431638848,
    1916308848, 282656736, 30006990, 2234450, 110757, 3282, 44]

private def tailR : List ℤ :=
  [209525504, 252827904, 134504448, 47770880, 17939520, 6957504, 1705584, 213408,
    54270, 29630, 7797, 942, 44]

private theorem check_mid : check1DCert mid (-4) 4 1
    (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf)) = true :=
  by decide

private theorem mid_pos {y : ℝ} (hl : -4 ≤ y) (hu : y ≤ 4) : 0 ≤ gap y := by
  have h := check1DCert_sound (x := y) (by decide) (by decide) check_mid
    (by norm_num; exact hl) (by norm_num; exact hu)
  have he : eval1D mid y = 139968000 * gap y := by
    dsimp only [mid,eval1D,gap,fifth,shield]
    push_cast
    ring
  rw [he] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num)

private theorem left_pos {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gap (-4-x) := by
  have he : eval1D tailL x = 139968000 * gap (-4-x) := by
    dsimp only [tailL,eval1D,gap,fifth,shield]
    push_cast
    ring
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 139968000)
  rw [←he]
  norm_num [tailL,eval1D]
  positivity

private theorem right_pos {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gap (4+x) := by
  have he : eval1D tailR x = 139968000 * gap (4+x) := by
    dsimp only [tailR,eval1D,gap,fifth,shield]
    push_cast
    ring
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 139968000)
  rw [←he]
  norm_num [tailR,eval1D]
  positivity

theorem exp_shield (y : ℝ) : Real.exp (y-y^2/6) ≤ 51/50+y+22/75*y^2 := by
  have hgap : 0 ≤ gap y := by
    rcases le_total y (-4) with h|h
    · simpa only [sub_sub_cancel] using left_pos (sub_nonneg.mpr h)
    rcases le_total y 4 with hu|hu
    · exact mid_pos h hu
    · simpa only [add_sub_cancel] using right_pos (sub_nonneg.mpr hu)
  have h0 : 0 ≤ shield y := by
    unfold shield
    nlinarith only [sq_nonneg (y+75/44)]
  change Real.exp (y-y^2/6) ≤ shield y
  apply le_of_mul_le_mul_right _ (Real.exp_pos (y^2/6-y))
  rw [← Real.exp_add,show y-y^2/6+(y^2/6-y)=0 by ring,Real.exp_zero]
  exact (sub_nonneg.mp hgap).trans (mul_le_mul_of_nonneg_left (fifth_bound _) h0)

end Arbor.LowScalar
end
end

section
noncomputable section
namespace Arbor.LowScalar

open BernsteinCert

def symVal (x b : ℝ) : ℝ := (x-b)^2 * Real.exp (1-x+3/2*b)

def symDual (a h x : ℝ) : ℝ := 1-(1-4*a*h)*(1-2*x)

def symMid (x u : ℝ) : ℝ := (x-u)^2 * taper (1-3/2*u)

def symDisc (a h x w N D p q : ℝ) : ℝ :=
  4 * (a*h^2*D-q*N) * (w*x*D + a*(x-1)^2*D - p*N) - ((w+2*a*h*(x-1))*D-N)^2

def SymGoal (a h x b y : ℝ) : Prop :=
  (x-b)^2 * Real.exp (1-x+3/2*b+y-y^2/6) ≤
    x+y+a*(x-1+h*y)^2+(1-4*a*h)*max 0 (-x-y)

theorem sym_from_disc {x b y a h N D p q w : ℝ}
    (hy : Real.exp (y-y^2/6) ≤ p + y + q*y^2)
    (hw1 : 4*a*h ≤ w) (hw2 : w ≤ 1)
    (hD : 0 < D) (hN : symVal x b * D ≤ N)
    (hu : q*N < a*h^2*D)
    (hc : 0 ≤ symDisc a h x w N D p q) : SymGoal a h x b y := by
  have hA := sub_pos.mpr hu
  have hg := quad_nonneg (B := (w+2*a*h*(x-1))*D-N)
    (C := w*x*D+a*(x-1)^2*D-p*N) hA hc y
  have hs : symVal x b * (p+y+q*y^2) ≤ w*(x+y) + a*(x-1+h*y)^2 := by
    have hp := (Real.exp_pos _).le.trans hy
    apply le_of_mul_le_mul_right _ hD
    linarith only [hg,mul_le_mul_of_nonneg_right hN hp]
  have hw : w*(x+y) ≤ x+y+(1-4*a*h)*max 0 (-x-y) := by
    rcases le_total (-x-y) 0 with ht|ht
    · rw [max_eq_left ht,mul_zero,add_zero]
      exact mul_le_of_le_one_left (by linarith only [ht]) hw2
    · rw [max_eq_right ht]
      linarith only [mul_le_mul_of_nonneg_right hw1 ht]
  have h0 : 0 ≤ symVal x b := by unfold symVal; positivity
  unfold SymGoal
  rw [show 1-x+3/2*b+y-y^2/6 = 1-x+3/2*b + (y-y^2/6) by ring,Real.exp_add,←mul_assoc]
  change symVal x b * Real.exp (y-y^2/6) ≤ _
  linarith only [hs,hw,mul_le_mul_of_nonneg_left hy h0]

theorem sym_dual_bounds {x a h : ℝ} (hx : 0 ≤ x) (h0 : x ≤ 1/2)
    (ha : 4*a*h ≤ 1) :
    4*a*h ≤ symDual a h x ∧ symDual a h x ≤ 1 := by
  unfold symDual
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr ha) hx]
  · linarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 1-2*x by linarith)]

theorem sym_move {x b u : ℝ} (hb : b ≤ x)
    (hi : 0 ≤ (3/4*(x-u)-1)*(u-b)) :
    symVal x b ≤ symVal x u := by
  have h1 : 0 ≤ x-u := by
    by_contra! h
    have h2 : 3/4*(x-u)-1 < 0 := by linarith only [h]
    exact (not_lt.mpr hi) (mul_neg_of_neg_of_pos h2 (by linarith))
  have h2 : x-b ≤ (x-u)*Real.exp (3/4*(u-b)) := by
    have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (3/4*(u-b))) h1
    linarith only [hi,h3]
  have h3 := mul_le_mul_of_nonneg_right
    (sq_le_sq₀ (sub_nonneg.mpr hb) (mul_nonneg h1 (Real.exp_pos _).le) |>.mpr h2)
    (Real.exp_pos (1-x+3/2*b)).le
  unfold symVal
  apply h3.trans
  rw [mul_pow, sq (Real.exp _),← Real.exp_add,mul_assoc,←Real.exp_add]
  rw [show 3/4*(u-b)+3/4*(u-b)+(1-x+3/2*b)=1-x+3/2*u by ring]

theorem sym_to_zero {x b : ℝ} (hb : 0 ≤ b)
    (hb' : b = 0 ∨ b ≤ min x (2-x)) (hx : x ≤ 4/3 ∨ 2 ≤ x) :
    symVal x b ≤ x^2 * Real.exp (1-x) := by
  have hm : symVal x b ≤ symVal x 0 := by
    rcases hb' with rfl|h
    · exact le_rfl
    obtain ⟨h1,h2⟩ := le_min_iff.mp h
    rcases hx with hl|hu
    · apply sym_move h1
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · rw [show b=0 by linarith]
  simpa only [symVal, sub_zero, mul_zero, add_zero] using hm

theorem sym_to_mid {x b : ℝ} (_hb : 0 ≤ b) (hb' : b = 0 ∨ b ≤ min x (2-x))
    (hl : 4/3 ≤ x) :
    symVal x b ≤ symVal x (x-4/3) := by
  have hbx : b ≤ x := by
    rcases hb' with rfl|h
    · linarith
    · exact (le_min_iff.mp h).1
  apply sym_move hbx
  apply le_of_eq
  ring

theorem sym_to_high {x b : ℝ} (hb' : b = 0 ∨ b ≤ min x (2-x))
    (hl : 5/3 ≤ x) (hu : x ≤ 2) :
    symVal x b ≤ symVal x (2-x) := by
  have hbx : b ≤ 2-x := by
    rcases hb' with rfl|h
    · linarith
    · exact (le_min_iff.mp h).2
  apply sym_move (by linarith : b ≤ x)
  exact mul_nonneg (by linarith) (sub_nonneg.mpr hbx)

theorem sym_to_cap {x b u : ℝ} (hx : 1 ≤ x) (hl : 0 ≤ u) (hu : u ≤ 1/3)
    (h : symVal x b ≤ symVal x u) :
    symVal x b * denom x ≤ symMid x u := by
  apply le_trans (mul_le_mul_of_nonneg_right h (denom_pos hx).le)
  have hp : Real.exp (3/2*u) ≤ taper (1-3/2*u) := by
    have he := taper_exp (x := 1-3/2*u) (by linarith) (by linarith)
    rwa [sub_sub_cancel] at he
  unfold symVal symMid
  rw [Real.exp_add,mul_comm (Real.exp (1-x)),mul_assoc, mul_assoc]
  have hn : 0 ≤ Real.exp (1-x)*denom x :=
    mul_nonneg (Real.exp_pos _).le (denom_pos hx).le
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (mul_le_mul hp (denom_exp hx) hn ((Real.exp_pos _).le.trans hp)).trans_eq (mul_one _)

theorem sym_to_low {x b : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1)
    (hb : 0 ≤ b) (hb' : b = 0 ∨ b ≤ min x (2-x)) :
    symVal x b * 1 ≤ x^2 * taper x := by
  rw [mul_one]
  exact (sym_to_zero hb hb' (Or.inl (by linarith))).trans
    (mul_le_mul_of_nonneg_left (taper_exp hx hu) (sq_nonneg x))

theorem sym_low_ub {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    x^2 * taper x ≤ 1 := by
  have hs : 0 ≤ 1-x := sub_nonneg.mpr hu
  have h : 0 ≤ (1-x)^2/2 + (1-x)^3/3 + (1-x)^4/9 + (1-x)^5/18 := by positivity
  have h1 : x*taper x ≤ 1 := by unfold taper; linarith only [h]
  linarith only [mul_le_mul_of_nonneg_left h1 hx,hu]

theorem sym_to_tail {x b : ℝ} (hx : 1 ≤ x) (hu : x ≤ 4/3 ∨ 2 ≤ x)
    (hb : 0 ≤ b) (hb' : b = 0 ∨ b ≤ min x (2-x)) :
    symVal x b * denom x ≤ x^2 := by
  have h := mul_le_mul_of_nonneg_right (sym_to_zero hb hb' hu) (denom_pos hx).le
  rw [mul_assoc] at h
  exact h.trans (mul_le_of_le_one_right (sq_nonneg _) (denom_exp hx))

end Arbor.LowScalar
end
end

section
noncomputable section
namespace Arbor.LowScalar
open BernsteinCert

private def listceilMid3 : List ℤ := [-1013, 8664, -9342, 5400, -1377]

private theorem checkceilMid3 : check1DCert listceilMid3 4 5 3 .leaf = true := by decide

theorem ceilMid3 {x : ℝ} (hl : (4 / 3) ≤ x) (hu : x ≤ (5 / 3)) :
    0 ≤ 9/5*(denom x)-(symMid x (x-4/3)) := by
  have h := check1DCert_sound (x := x) (by decide) (by decide) checkceilMid3
    (by norm_num; exact hl) (by norm_num; exact hu)
  have he : eval1D listceilMid3 x = 3240 * (9/5*(denom x)-(symMid x (x-4/3))) := by
    dsimp only [eval1D,listceilMid3,symDisc,symDual,symMid,taper,denom]
    push_cast
    ring
  rw [he] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num)

private def listceilMid4 : List ℤ := [-2773, 9104, -11542, 7530, -2742, 540, -45]

private theorem checkceilMid4 : check1DCert listceilMid4 5 6 3 .leaf = true := by decide

theorem ceilMid4 {x : ℝ} (hl : (5 / 3) ≤ x) (hu : x ≤ 2) :
    0 ≤ 9/5*(denom x)-(symMid x (2-x)) := by
  have h := check1DCert_sound (x := x) (by decide) (by decide) checkceilMid4
    (by norm_num; exact hl) (by norm_num; exact hu)
  have he : eval1D listceilMid4 x = 40 * (9/5*(denom x)-(symMid x (2-x))) := by
    dsimp only [eval1D,listceilMid4,symDisc,symDual,symMid,taper,denom]
    push_cast
    ring
  rw [he] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num)

private def listcoef350 : List ℤ := [0, 34412262507, -199562080014, 390604725000, -274494970000, -6898075000, 150299015000, -131168950000, 65499620000, -21700000000, 4850000000, -700000000, 50000000]

private theorem checkcoef350 : check1DCert listcoef350 0 1 2 .leaf = true := by decide

theorem coef350 {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ (1 / 2)) :
    0 ≤ symDisc (967 / 20000) (7 / 2) x (symDual (967 / 20000) (7 / 2) x) (x^2 * taper x) 1 1 (1/3) := by
  have h := check1DCert_sound (x := x) (by decide) (by decide) checkcoef350
    (by norm_num; exact hl) (by norm_num; exact hu)
  have he : eval1D listcoef350 x = 48600000000 * (symDisc (967 / 20000) (7 / 2) x (symDual (967 / 20000) (7 / 2) x) (x^2 * taper x) 1 1 (1/3)) := by
    dsimp only [eval1D,listcoef350,symDisc,symDual,symMid,taper,denom]
    push_cast
    ring
  rw [he] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num)

private def listcoef351 : List ℤ := [-3140532, 16448670, -29384271, 15426621, 21869566, -48952859, 48088783, -30421166, 13565188, -4340000, 970000, -140000, 10000]

private theorem checkcoef351 : check1DCert listcoef351 1 2 2 .leaf = true := by decide

theorem coef351 {x : ℝ} (hl : (1 / 2) ≤ x) (hu : x ≤ 1) :
    0 ≤ symDisc (967 / 20000) (7 / 2) x 1 (x^2 * taper x) 1 1 (1/3) := by
  have h := check1DCert_sound (x := x) (by decide) (by decide) checkcoef351
    (by norm_num; exact hl) (by norm_num; exact hu)
  have he : eval1D listcoef351 x = 9720000 * (symDisc (967 / 20000) (7 / 2) x 1 (x^2 * taper x) 1 1 (1/3)) := by
    dsimp only [eval1D,listcoef351,symDisc,symDual,symMid,taper,denom]
    push_cast
    ring
  rw [he] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num)

private def listcoef352 : List ℤ := [-523422, 1810917, -1035216, -1342196, 1237788, -42514, -254736, 152940, -37406, 33845]

private theorem checkcoef352 : check1DCert listcoef352 3 4 3 .leaf = true := by decide

theorem coef352 {x : ℝ} (hl : 1 ≤ x) (hu : x ≤ (4 / 3)) :
    0 ≤ symDisc (967 / 20000) (7 / 2) x 1 (x^2) (denom x) 1 (1/3) := by
  have h := check1DCert_sound (x := x) (by decide) (by decide) checkcoef352
    (by norm_num; exact hl) (by norm_num; exact hu)
  have he : eval1D listcoef352 x = 11520000 * (symDisc (967 / 20000) (7 / 2) x 1 (x^2) (denom x) 1 (1/3)) := by
    dsimp only [eval1D,listcoef352,symDisc,symDual,symMid,taper,denom]
    push_cast
    ring
  rw [he] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num)

private def listcoef353 : List ℤ := [-19557150890, -19245871641, 118498894272, -221387111088, 236378984658, -157488022854, 72750900084, -20634716160, 2540559492, -77053761, -82713312]

private theorem checkcoef353 : check1DCert listcoef353 4 5 3 .leaf = true := by decide

theorem coef353 {x : ℝ} (hl : (4 / 3) ≤ x) (hu : x ≤ (5 / 3)) :
    0 ≤ symDisc (967 / 20000) (7 / 2) x 1 (symMid x (x-4/3)) (denom x) (51/50) (22/75) := by
  have h := check1DCert_sound (x := x) (by decide) (by decide) checkcoef353
    (by norm_num; exact hl) (by norm_num; exact hu)
  have he : eval1D listcoef353 x = 69984000000 * (symDisc (967 / 20000) (7 / 2) x 1 (symMid x (x-4/3)) (denom x) (51/50) (22/75)) := by
    dsimp only [eval1D,listcoef353,symDisc,symDual,symMid,taper,denom]
    push_cast
    ring
  rw [he] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num)

private def listcoef354 : List ℤ := [538031674260, -3567242469566, 10407277024504, -17848862884338, 20224914496209, -16061816071920, 9216762265619, -3868327287262, 1183206223523, -258013781726, 38152677933, -3435172308, 141935472]

private theorem checkcoef354 : check1DCert listcoef354 5 6 3 .leaf = true := by decide

theorem coef354 {x : ℝ} (hl : (5 / 3) ≤ x) (hu : x ≤ 2) :
    0 ≤ symDisc (967 / 20000) (7 / 2) x 1 (symMid x (2-x)) (denom x) (51/50) (22/75) := by
  have h := check1DCert_sound (x := x) (by decide) (by decide) checkcoef354
    (by norm_num; exact hl) (by norm_num; exact hu)
  have he : eval1D listcoef354 x = 576000000 * (symDisc (967 / 20000) (7 / 2) x 1 (symMid x (2-x)) (denom x) (51/50) (22/75)) := by
    dsimp only [eval1D,listcoef354,symDisc,symDual,symMid,taper,denom]
    push_cast
    ring
  rw [he] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num)

private def listcoef355 : List ℤ := [17690060, 77054741, 147782648, 166667356, 122920008, 61221246, 20440792, 4428124, 571804, 33845]

theorem coef355 {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ symDisc (967 / 20000) (7 / 2) (2+t) 1 ((2+t)^2) (denom (2+t)) 1 (1/3) := by
  have he : eval1D listcoef355 t = 11520000 * (symDisc (967 / 20000) (7 / 2) (2+t) 1 ((2+t)^2) (denom (2+t)) 1 (1/3)) := by
    dsimp only [eval1D,listcoef355,symDisc,symDual,symMid,taper,denom]
    push_cast
    ring
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 11520000)
  rw [← he]
  norm_num [listcoef355, eval1D]
  positivity

end Arbor.LowScalar
end
end

section
noncomputable section
namespace Arbor.LowScalar
open BernsteinCert

private def listcoef360 : List ℤ := [0, 2869344, -13798638, 24409350, -15452725, -1886950, 10034975, -8362000, 4112750, -1356250, 303125, -43750, 3125]

private theorem checkcoef360 : check1DCert listcoef360 0 1 2 .leaf = true := by decide

theorem coef360 {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ (1 / 2)) :
    0 ≤ symDisc (1 / 20) (18 / 5) x (symDual (1 / 20) (18 / 5) x) (x^2 * taper x) 1 1 (1/3) := by
  have h := check1DCert_sound (x := x) (by decide) (by decide) checkcoef360
    (by norm_num; exact hl) (by norm_num; exact hu)
  have he : eval1D listcoef360 x = 3037500 * (symDisc (1 / 20) (18 / 5) x (symDual (1 / 20) (18 / 5) x) (x^2 * taper x) 1 1 (1/3)) := by
    dsimp only [eval1D,listcoef360,symDisc,symDual,symMid,taper,denom]
    push_cast
    ring
  rw [he] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num)

private def listcoef361 : List ℤ := [-34020, 227448, -455994, 297234, 213491, -590818, 596699, -379840, 169550, -54250, 12125, -1750, 125]

private theorem checkcoef361 : check1DCert listcoef361 1 2 2 .leaf = true := by decide

theorem coef361 {x : ℝ} (hl : (1 / 2) ≤ x) (hu : x ≤ 1) :
    0 ≤ symDisc (1 / 20) (18 / 5) x 1 (x^2 * taper x) 1 1 (1/3) := by
  have h := check1DCert_sound (x := x) (by decide) (by decide) checkcoef361
    (by norm_num; exact hl) (by norm_num; exact hu)
  have he : eval1D listcoef361 x = 121500 * (symDisc (1 / 20) (18 / 5) x 1 (x^2 * taper x) 1 1 (1/3)) := by
    dsimp only [eval1D,listcoef361,symDisc,symDual,symMid,taper,denom]
    push_cast
    ring
  rw [he] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num)

private def listcoef362 : List ℤ := [-2835, 13914, -9548, -9160, 6438, 1836, -2012, 1368, -235, 234]

private theorem checkcoef362 : check1DCert listcoef362 3 4 3 .leaf = true := by decide

theorem coef362 {x : ℝ} (hl : 1 ≤ x) (hu : x ≤ (4 / 3)) :
    0 ≤ symDisc (1 / 20) (18 / 5) x 1 (x^2) (denom x) 1 (1/3) := by
  have h := check1DCert_sound (x := x) (by decide) (by decide) checkcoef362
    (by norm_num; exact hl) (by norm_num; exact hu)
  have he : eval1D listcoef362 x = 72000 * (symDisc (1 / 20) (18 / 5) x 1 (x^2) (denom x) 1 (1/3)) := by
    dsimp only [eval1D,listcoef362,symDisc,symDual,symMid,taper,denom]
    push_cast
    ring
  rw [he] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num)

private def listcoef363 : List ℤ := [-163700705, -43474242, 660413556, -1336258968, 1430564442, -925898004, 418493868, -113349960, 11779263, 141750, -534600]

private theorem checkcoef363 : check1DCert listcoef363 4 5 3 .leaf = true := by decide

theorem coef363 {x : ℝ} (hl : (4 / 3) ≤ x) (hu : x ≤ (5 / 3)) :
    0 ≤ symDisc (1 / 20) (18 / 5) x 1 (symMid x (x-4/3)) (denom x) (51/50) (22/75) := by
  have h := check1DCert_sound (x := x) (by decide) (by decide) checkcoef363
    (by norm_num; exact hl) (by norm_num; exact hu)
  have he : eval1D listcoef363 x = 437400000 * (symDisc (1 / 20) (18 / 5) x 1 (symMid x (x-4/3)) (denom x) (51/50) (22/75)) := by
    dsimp only [eval1D,listcoef363,symDisc,symDual,symMid,taper,denom]
    push_cast
    ring
  rw [he] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num)

private def listcoef364 : List ℤ := [1668491685, -11115057046, 32492915820, -55757924696, 63181419810, -50170833518, 28786672802, -12080941478, 3694975622, -805713432, 119145636, -10728990, 443385]

private theorem checkcoef364 : check1DCert listcoef364 5 6 3 .leaf = true := by decide

theorem coef364 {x : ℝ} (hl : (5 / 3) ≤ x) (hu : x ≤ 2) :
    0 ≤ symDisc (1 / 20) (18 / 5) x 1 (symMid x (2-x)) (denom x) (51/50) (22/75) := by
  have h := check1DCert_sound (x := x) (by decide) (by decide) checkcoef364
    (by norm_num; exact hl) (by norm_num; exact hu)
  have he : eval1D listcoef364 x = 1800000 * (symDisc (1 / 20) (18 / 5) x 1 (symMid x (2-x)) (denom x) (51/50) (22/75)) := by
    dsimp only [eval1D,listcoef364,symDisc,symDual,symMid,taper,denom]
    push_cast
    ring
  rw [he] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num)

private def listcoef365 : List ℤ := [181265, 743754, 1330452, 1396808, 967406, 459068, 148068, 31304, 3977, 234]

theorem coef365 {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ symDisc (1 / 20) (18 / 5) (2+t) 1 ((2+t)^2) (denom (2+t)) 1 (1/3) := by
  have he : eval1D listcoef365 t = 72000 * (symDisc (1 / 20) (18 / 5) (2+t) 1 ((2+t)^2) (denom (2+t)) 1 (1/3)) := by
    dsimp only [eval1D,listcoef365,symDisc,symDual,symMid,taper,denom]
    push_cast
    ring
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 72000)
  rw [← he]
  norm_num [listcoef365, eval1D]
  positivity

end Arbor.LowScalar
end
end

section
noncomputable section
namespace Arbor.LowScalar
open BernsteinCert

private def listcoef320 : List ℤ := [0, 8957952, -47904129, 88938675, -58107175, -8323600, 40114925, -33397375, 16445375, -5425000, 1212500, -175000, 12500]

private theorem checkcoef320 : check1DCert listcoef320 0 1 2 .leaf = true := by decide

theorem coef320 {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ (1 / 2)) :
    0 ≤ symDisc (9 / 160) (16 / 5) x (symDual (9 / 160) (16 / 5) x) (x^2 * taper x) 1 1 (1/3) := by
  have h := check1DCert_sound (x := x) (by decide) (by decide) checkcoef320
    (by norm_num; exact hl) (by norm_num; exact hu)
  have he : eval1D listcoef320 x = 12150000 * (symDisc (9 / 160) (16 / 5) x (symDual (9 / 160) (16 / 5) x) (x^2 * taper x) 1 1 (1/3)) := by
    dsimp only [eval1D,listcoef320,symDisc,symDual,symMid,taper,denom]
    push_cast
    ring
  rw [he] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num)

private def listcoef321 : List ℤ := [-136080, 769824, -1453977, 840987, 1002113, -2394304, 2385797, -1517335, 677975, -217000, 48500, -7000, 500]

private theorem checkcoef321 : check1DCert listcoef321 1 2 2 .leaf = true := by decide

theorem coef321 {x : ℝ} (hl : (1 / 2) ≤ x) (hu : x ≤ 1) :
    0 ≤ symDisc (9 / 160) (16 / 5) x 1 (x^2 * taper x) 1 1 (1/3) := by
  have h := check1DCert_sound (x := x) (by decide) (by decide) checkcoef321
    (by norm_num; exact hl) (by norm_num; exact hu)
  have he : eval1D listcoef321 x = 486000 * (symDisc (9 / 160) (16 / 5) x 1 (x^2 * taper x) 1 1 (1/3)) := by
    dsimp only [eval1D,listcoef321,symDisc,symDual,symMid,taper,denom]
    push_cast
    ring
  rw [he] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num)

private def listcoef322 : List ℤ := [-2835, 10998, -7181, -8190, 8191, -8, -1899, 986, -260, 198]

private theorem checkcoef322 : check1DCert listcoef322 3 4 3 .leaf = true := by decide

theorem coef322 {x : ℝ} (hl : 1 ≤ x) (hu : x ≤ (4 / 3)) :
    0 ≤ symDisc (9 / 160) (16 / 5) x 1 (x^2) (denom x) 1 (1/3) := by
  have h := check1DCert_sound (x := x) (by decide) (by decide) checkcoef322
    (by norm_num; exact hl) (by norm_num; exact hu)
  have he : eval1D listcoef322 x = 72000 * (symDisc (9 / 160) (16 / 5) x 1 (x^2) (denom x) 1 (1/3)) := by
    dsimp only [eval1D,listcoef322,symDisc,symDual,symMid,taper,denom]
    push_cast
    ring
  rw [he] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num)

private def listcoef323 : List ℤ := [-117299585, -115009854, 725777592, -1371328866, 1470224529, -976502688, 444272841, -121902570, 13097376, 279450, -601425]

private theorem checkcoef323 : check1DCert listcoef323 4 5 3 .leaf = true := by decide

theorem coef323 {x : ℝ} (hl : (4 / 3) ≤ x) (hu : x ≤ (5 / 3)) :
    0 ≤ symDisc (9 / 160) (16 / 5) x 1 (symMid x (x-4/3)) (denom x) (51/50) (22/75) := by
  have h := check1DCert_sound (x := x) (by decide) (by decide) checkcoef323
    (by norm_num; exact hl) (by norm_num; exact hu)
  have he : eval1D listcoef323 x = 437400000 * (symDisc (9 / 160) (16 / 5) x 1 (symMid x (x-4/3)) (denom x) (51/50) (22/75)) := by
    dsimp only [eval1D,listcoef323,symDisc,symDual,symMid,taper,denom]
    push_cast
    ring
  rw [he] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num)

private def listcoef324 : List ℤ := [6728101380, -44585179008, 130066776920, -223087705298, 252798085765, -200757689484, 115192335476, -48341475424, 14783907886, -3223113156, 476453988, -42881310, 1771065]

private theorem checkcoef324 : check1DCert listcoef324 5 6 3 .leaf = true := by decide

theorem coef324 {x : ℝ} (hl : (5 / 3) ≤ x) (hu : x ≤ 2) :
    0 ≤ symDisc (9 / 160) (16 / 5) x 1 (symMid x (2-x)) (denom x) (51/50) (22/75) := by
  have h := check1DCert_sound (x := x) (by decide) (by decide) checkcoef324
    (by norm_num; exact hl) (by norm_num; exact hu)
  have he : eval1D listcoef324 x = 7200000 * (symDisc (9 / 160) (16 / 5) x 1 (symMid x (2-x)) (denom x) (51/50) (22/75)) := by
    dsimp only [eval1D,listcoef324,symDisc,symDual,symMid,taper,denom]
    push_cast
    ring
  rw [he] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num)

private def listcoef325 : List ℤ := [95205, 412538, 792919, 903866, 677387, 342716, 115841, 25338, 3304, 198]

theorem coef325 {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ symDisc (9 / 160) (16 / 5) (2+t) 1 ((2+t)^2) (denom (2+t)) 1 (1/3) := by
  have he : eval1D listcoef325 t = 72000 * (symDisc (9 / 160) (16 / 5) (2+t) 1 ((2+t)^2) (denom (2+t)) 1 (1/3)) := by
    dsimp only [eval1D,listcoef325,symDisc,symDual,symMid,taper,denom]
    push_cast
    ring
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 72000)
  rw [← he]
  norm_num [listcoef325, eval1D]
  positivity

end Arbor.LowScalar
end
end

section
noncomputable section
namespace Arbor.LowScalar

theorem sym_finish {a h : ℝ} (h0 : 11/20 < a*h^2) (h1 : 4*a*h ≤ 1)
    (p0 : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1/2 →
      0 ≤ symDisc a h x (symDual a h x) (x^2 * taper x) 1 1 (1/3))
    (p1 : ∀ {x : ℝ}, 1/2 ≤ x → x ≤ 1 →
      0 ≤ symDisc a h x 1 (x^2 * taper x) 1 1 (1/3))
    (p2 : ∀ {x : ℝ}, 1 ≤ x → x ≤ 4/3 →
      0 ≤ symDisc a h x 1 (x^2) (denom x) 1 (1/3))
    (p3 : ∀ {x : ℝ}, 4/3 ≤ x → x ≤ 5/3 →
      0 ≤ symDisc a h x 1 (symMid x (x-4/3)) (denom x) (51/50) (22/75))
    (p4 : ∀ {x : ℝ}, 5/3 ≤ x → x ≤ 2 →
      0 ≤ symDisc a h x 1 (symMid x (2-x)) (denom x) (51/50) (22/75))
    (p5 : ∀ {t : ℝ}, 0 ≤ t →
      0 ≤ symDisc a h (2+t) 1 ((2+t)^2) (denom (2+t)) 1 (1/3))
    (x b y : ℝ) (hx : 0 ≤ x) (hb : 0 ≤ b) (hb' : b=0 ∨ b ≤ min x (2-x)) :
    SymGoal a h x b y := by
  have hy : Real.exp (y-y^2/6) ≤ 1+y+1/3*y^2 := by
    linarith only [exp_quadratic y]
  rcases le_total x 1 with hu|hu
  · have hl := sym_to_low hx hu hb hb'
    have hq : 1/3*(x^2*taper x) < a*h^2*1 := by
      linarith only [sym_low_ub hx hu, h0]
    rcases le_total x (1/2) with ht|ht
    · obtain ⟨hs,hs'⟩ := sym_dual_bounds hx ht h1
      exact sym_from_disc hy hs hs' one_pos hl hq (p0 hx ht)
    · exact sym_from_disc hy h1 le_rfl one_pos hl hq (p1 ht hu)
  have hp := denom_pos hu
  have hq : 1/3*x^2 < a*h^2*denom x := by
    linarith only [denom_lower hu,mul_lt_mul_of_pos_right h0 hp,hp]
  have hq' (N : ℝ) (hn : 0 ≤ 9/5*denom x-N) : 22/75*N < a*h^2*denom x := by
    linarith only [hn,mul_lt_mul_of_pos_right h0 hp,hp]
  rcases le_total x (4/3) with hs|hs
  · exact sym_from_disc hy h1 le_rfl hp (sym_to_tail hu (Or.inl hs) hb hb') hq (p2 hu hs)
  rcases le_total x (5/3) with hm|hm
  · have hl := sym_to_cap hu (by linarith) (by linarith) (sym_to_mid hb hb' hs)
    exact sym_from_disc (exp_shield y) h1 le_rfl hp hl
      (hq' _ (ceilMid3 hs hm)) (p3 hs hm)
  rcases le_total x 2 with h2|h2
  · have hl := sym_to_cap hu (by linarith) (by linarith) (sym_to_high hb' hm h2)
    exact sym_from_disc (exp_shield y) h1 le_rfl hp hl
      (hq' _ (ceilMid4 hm h2)) (p4 hm h2)
  · have ht := p5 (sub_nonneg.mpr h2)
    rw [show 2+(x-2) = x by ring] at ht
    exact sym_from_disc hy h1 le_rfl hp (sym_to_tail hu (Or.inr h2) hb hb') hq ht

theorem sym35 (x b y : ℝ) (hx : 0 ≤ x) (hb : 0 ≤ b)
    (hb' : b = 0 ∨ b ≤ min x (2-x)) :
    (x-b)^2 * Real.exp (1-x+3/2*b+y-y^2/6) ≤
      x+y+(967 / 20000)*(x-1+(7 / 2)*y)^2+(3231 / 10000)*max 0 (-x-y) := by
  have h := sym_finish (a := (967 / 20000)) (h := (7 / 2)) (by norm_num) (by norm_num)
    coef350 coef351 coef352 coef353 coef354 coef355 x b y hx hb hb'
  unfold SymGoal at h
  rw [show 1 - 4*((967 / 20000):ℝ)*(7 / 2) = (3231 / 10000) by norm_num] at h
  exact h

theorem sym36 (x b y : ℝ) (hx : 0 ≤ x) (hb : 0 ≤ b)
    (hb' : b = 0 ∨ b ≤ min x (2-x)) :
    (x-b)^2 * Real.exp (1-x+3/2*b+y-y^2/6) ≤
      x+y+(1 / 20)*(x-1+(18 / 5)*y)^2+(7 / 25)*max 0 (-x-y) := by
  have h := sym_finish (a := (1 / 20)) (h := (18 / 5)) (by norm_num) (by norm_num)
    coef360 coef361 coef362 coef363 coef364 coef365 x b y hx hb hb'
  unfold SymGoal at h
  rw [show 1 - 4*((1 / 20):ℝ)*(18 / 5) = (7 / 25) by norm_num] at h
  exact h

theorem sym32 (x b y : ℝ) (hx : 0 ≤ x) (hb : 0 ≤ b)
    (hb' : b = 0 ∨ b ≤ min x (2-x)) :
    (x-b)^2 * Real.exp (1-x+3/2*b+y-y^2/6) ≤
      x+y+(9 / 160)*(x-1+(16 / 5)*y)^2+(7 / 25)*max 0 (-x-y) := by
  have h := sym_finish (a := (9 / 160)) (h := (16 / 5)) (by norm_num) (by norm_num)
    coef320 coef321 coef322 coef323 coef324 coef325 x b y hx hb hb'
  unfold SymGoal at h
  rw [show 1 - 4*((9 / 160):ℝ)*(16 / 5) = (7 / 25) by norm_num] at h
  exact h

end Arbor.LowScalar
end
end

section
noncomputable section
namespace Arbor.LowScalar

open BernsteinCert

private def shiftData : List (List ℤ) := [
  [1024, 0, 0, 0, 0, 0],
  [-2560, -3840, 0, 0, 0, 0],
  [2048, 5760, 1440, 0, 0, 0],
  [-512, 0, 2160, 1080, 0, 0],
  [0, 0, 0, 540, 270, 0],
  [0, 0, 0, 0, 135, 135]
]

private theorem shift_checked :
    check2DCert shiftData 0 2 3 0 1 1 (.splitX (.splitX .leaf .leaf) .leaf) = true := by decide

theorem shift_bound {t u : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 2/3) (hu0 : 0 ≤ u) (hu : u ≤ 1) :
    (2-t-t*u) * taper (1-3/4*(t*u)) ≤ (2-t)*(1+(2-t-1)^2/15) := by
  have h := check2DCert_sound (x := t) (y := u)
    (by decide) (by decide) (by decide) (by decide) shift_checked
    (by norm_num; exact ht0) (by norm_num; exact ht)
    (by norm_num; exact hu0) (by norm_num; exact hu)
  have hid : eval2D shiftData t u =
      7680 * ((2-t)*(1+(2-t-1)^2/15) - (2-t-t*u) * taper (1-3/4*(t*u))) := by
    dsimp only [shiftData,eval2D,eval1D,taper]
    push_cast
    ring
  rw [hid] at h
  linarith only [h]

end Arbor.LowScalar
end
end

section
noncomputable section
namespace Arbor.LowScalar

open BernsteinCert

theorem offset_small {p b : ℝ} (hp : 0 ≤ p) (h4 : p ≤ 4 / 3) (hb : 0 ≤ b) :
    (p-b)*Real.exp (3/4*b) ≤ p := by
  have h : p-b ≤ p * Real.exp (-(3/4*b)) := by
    have hl := Real.add_one_le_exp (-(3/4*b))
    linarith only [mul_le_mul_of_nonneg_left hl hp,mul_le_mul_of_nonneg_right h4 hb]
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (3/4*b)).le
  rwa [mul_assoc,← Real.exp_add,neg_add_cancel, Real.exp_zero,mul_one] at h'

theorem offset {p b : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hb' : b = 0 ∨ b ≤ min p (2-p)) :
    (p-b)*Real.exp (3/4*b) ≤ p*(1+(p-1)^2/15) := by
  have hh : p ≤ p*(1+(p-1)^2/15) :=
    le_mul_of_one_le_right hp (le_add_of_nonneg_right (by positivity))
  rcases hb' with h0|h0
  · simpa only [h0,sub_zero,mul_zero,Real.exp_zero,mul_one] using hh
  rcases le_total p (4/3) with h4|h4
  · exact (offset_small hp h4 hb).trans hh
  obtain ⟨hbp,hb2⟩ := le_min_iff.mp h0
  have ht : 0 ≤ 2-p := hb.trans hb2
  have hs : (2-p) ≤ 2/3 := by linarith
  obtain ⟨u,hu0,hu,he⟩ := exists_unit_param hb hb2
  have hbu : b = (2-p)*u := by linarith
  have h := shift_bound ht hs hu0 hu
  rw [←hbu, sub_sub_cancel] at h
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hbp)
  have hx := taper_exp (x := 1-3/4*b) (by linarith) (by linarith)
  rwa [sub_sub_cancel] at hx

theorem shifted {p b : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hb' : b = 0 ∨ b ≤ min p (2-p)) :
    (p-b)*Real.exp (3/4*b) ≤ (16/15)*p := by
  rcases hb' with h|h
  · rw [h,sub_zero,mul_zero,Real.exp_zero,mul_one]
    linarith
  have hc : (p-1)^2 ≤ 1 := by
    obtain ⟨_,hu⟩ := le_min_iff.mp h
    nlinarith
  exact (offset hp hb (Or.inr h)).trans (by linarith only [mul_le_mul_of_nonneg_left hc hp])

theorem price_eq (S P b x : ℝ) :
    price S P b x = (S*((P-b)*Real.exp (3/4*b)))*Real.exp (1-x) := by
  unfold price
  rw [Real.exp_add]
  ring

theorem price_le_small {S P b x v : ℝ}
    (hS : 0 ≤ S) (hP : 0 ≤ P) (hb : 0 ≤ b)
    (hb' : b = 0 ∨ b ≤ min P (2-P))
    (hx : x = (S+P)/2) (hv : v = (P-S)/2) (hu : x ≤ 1) :
    price S P b x * 1 ≤ capL x v := by
  have h : S*P=x^2-v^2 := by rw [hx,hv]; ring
  have h0 : 0 ≤ x := by linarith
  have h2 : S*P ≤ 1 := by nlinarith only [h,h0,hu,sq_nonneg v]
  have h3 : S*((P-b)*Real.exp (3/4*b)) ≤ x^2-14/15*v^2 := by
    rcases le_total P (4/3) with h4|h4
    · linarith only [h,sq_nonneg v,mul_le_mul_of_nonneg_left (offset_small hP h4 hb) hS]
    have hp : (P-1)^2 ≤ v^2 := by
      have hvp : P-1 ≤ v := by linarith
      nlinarith only [h4,hvp]
    linarith only [h,hp,mul_le_mul_of_nonneg_right h2 (sq_nonneg (P-1)),
      mul_le_mul_of_nonneg_left (offset hP hb hb') hS]
  have h4 : 0 ≤ x^2-14/15*v^2 := by linarith only [h,sq_nonneg v,mul_nonneg hS hP]
  rw [price_eq,mul_one]
  exact mul_le_mul h3 (taper_exp h0 hu) (Real.exp_pos _).le h4

theorem price_le_high {S P b x v : ℝ}
    (hS : 0 ≤ S) (hP : 0 ≤ P) (hb : 0 ≤ b)
    (hb' : b = 0 ∨ b ≤ min P (2-P))
    (hx : x = (S+P)/2) (hv : v = (P-S)/2) (hl : 1 ≤ x) :
    price S P b x * denom x ≤ capH x v := by
  have h : S*P=x^2-v^2 := by rw [hx,hv]; ring
  rw [price_eq,mul_assoc]
  have hg := mul_le_mul_of_nonneg_left (offset hP hb hb') hS
  have hpos := mul_nonneg (Real.exp_pos (1-x)).le (denom_pos hl).le
  apply le_trans (mul_le_mul hg (denom_exp hl) hpos (by positivity))
  rw [mul_one,←mul_assoc,h,capH,show x+v=P by linarith]

theorem price_le_tail {S P b x v : ℝ}
    (hS : 0 ≤ S) (hP : 0 ≤ P) (hb : 0 ≤ b)
    (hb' : b = 0 ∨ b ≤ min P (2-P))
    (hx : x = (S+P)/2) (hv : v = (P-S)/2) (hl : 1 ≤ x) :
    price S P b x * denom x ≤ capT x v := by
  have h : S*P=x^2-v^2 := by rw [hx,hv]; ring
  rw [price_eq,mul_assoc]
  have hg := mul_le_mul_of_nonneg_left (shifted hP hb hb') hS
  have hpos := mul_nonneg (Real.exp_pos (1-x)).le (denom_pos hl).le
  apply le_trans (mul_le_mul hg (denom_exp hl) hpos (by positivity))
  rw [mul_one,capT,←h]
  exact le_of_eq (by ring)

end Arbor.LowScalar
end
end

section
noncomputable section
namespace Arbor.LowScalar

open BernsteinCert

theorem sector {t u : ℝ} {Q : ℝ → ℝ → Prop}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (h1 : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → Q a (a*b))
    (h2 : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → Q (a*b) a) :
    Q t u := by
  rcases le_total u t with h|h
  · obtain ⟨b,hb,hb',he⟩ := exists_unit_param hu h
    rw [show u = t*b by linarith only [he]]
    exact h1 t b ht ht' hb hb'
  · obtain ⟨b,hb,hb',he⟩ := exists_unit_param ht h
    rw [show t = u*b by linarith only [he]]
    exact h2 u b hu hu' hb hb'

theorem sectors {t u : ℝ} {Q : ℝ → ℝ → Prop}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : -1 ≤ u) (hu' : u ≤ 1)
    (h1 : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → Q a (a*b))
    (h2 : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → Q (a*b) a)
    (h3 : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → Q a (-(a*b)))
    (h4 : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → Q (a*b) (-a)) :
    Q t u := by
  rcases le_total 0 u with h|h
  · exact sector ht ht' h hu' h1 h2
  · have hh := sector (Q := fun a b => Q a (-b)) ht ht' (neg_nonneg.mpr h)
      (show -u ≤ 1 by linarith only [hu]) h3 h4
    simpa only [neg_neg] using hh

theorem signed_param {x v : ℝ} (hl : -x ≤ v) (hu : v ≤ x) :
    ∃ u : ℝ, -1 ≤ u ∧ u ≤ 1 ∧ v = x*u := by
  obtain ⟨s,hs,hs',he⟩ := exists_unit_param hl hu
  refine ⟨2*s-1, by linarith only [hs], by linarith only [hs'], ?_⟩
  linarith only [he]

theorem close {a d S P b x v : ℝ} (hS : 0 ≤ S) (hP : 0 ≤ P) (hb : 0 ≤ b)
    (hb' : b = 0 ∨ b ≤ min P (2-P))
    (hx : x = (S+P)/2) (hv : v = (P-S)/2)
    (ha : 2/3 < a*k^2) (hl : 4*a*k ≤ 1)
    (h : Positive a d x v) (y : ℝ) :
    Goal a x (x-1+d*v) (price S P b x) y := by
  have h0 : 0 ≤ x := by linarith only [hS,hP,hx]
  have hpm : 0 ≤ P-b := by
    rcases hb' with h|h
    · linarith
    · exact sub_nonneg.mpr (le_min_iff.mp h).1
  have hf : 0 ≤ price S P b x := by unfold price; positivity
  unfold Positive at h
  split_ifs at h with hs hm ht
  · have h1 : x ≤ 1 := by linarith
    have hdu : 4*a*k ≤ dual a x ∧ dual a x ≤ 1 := by
      unfold dual
      constructor
      · linarith only [mul_nonneg (sub_nonneg.mpr hl) h0]
      · linarith only [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 1-2*x by linarith)]
    exact from_disc ha hdu.1 hdu.2 hf one_pos (price_le_small hS hP hb hb' hx hv h1)
      (capL_le h0 h1 v) h y
  · exact from_disc ha hl le_rfl hf one_pos (price_le_small hS hP hb hb' hx hv hm)
      (capL_le h0 hm v) h y
  · have hx1 := (lt_of_not_ge hm).le
    exact from_disc ha hl le_rfl hf (denom_pos hx1) (price_le_high hS hP hb hb' hx hv hx1)
      (capH_le hx1 ht (by linarith) (by linarith)) h y
  · have hx1 := (lt_of_not_ge hm).le
    exact from_disc ha hl le_rfl hf (denom_pos hx1) (price_le_tail hS hP hb hb' hx hv hx1)
      (capT_le hx1 v) h y

theorem goal_expand {S P b x a r y : ℝ} (h : Goal a x r (price S P b x) y) :
    S*(P-b)*Real.exp (1-x+3/4*b+y-y^2/6) ≤
      x+y+a*(r+k*y)^2+(1-4*a*k)*max 0 (-x-y) := by
  rw [show 1-x+3/4*b+y-y^2/6 = 1-x+3/4*b + (y-y^2/6) by ring,Real.exp_add,←mul_assoc]
  exact h

end Arbor.LowScalar
end
end

section
noncomputable section
namespace Arbor.LowScalar

open BernsteinCert

private def dataSmallA : List (List ℤ) := [
  [142599916719, -92258452845, 0, 0, 0],
  [-703066582188, -90553019310, 786828451500, 0, 0],
  [1288501121250, 432447356250, -1202601046500, -403617532500, 0],
  [-866740477500, -490493981250, 450291560250, 457794382500, 334755137500],
  [9338951250, 269857575000, 665081114250, -251867070000, -628877637500],
  [418079058750, -90209193750, -1035361621500, 84195247500, 602144200000],
  [-368699287500, 17117831250, 749076116250, -15976642500, -377959662500],
  [184188825000, -1184625000, -351298038750, 1105650000, 167429237500],
  [-61031250000, 0, 113925000000, 0, -53165000000],
  [13640625000, 0, -25462500000, 0, 11882500000],
  [-1968750000, 0, 3675000000, 0, -1715000000],
  [140625000, 0, -262500000, 0, 122500000]
]

private theorem chkSmallA : check2DCert dataSmallA
    0 1 2 (-1) 1 1 (.splitY .leaf (.splitY (.splitY .leaf .leaf) .leaf)) = true := by decide

private theorem idSmallA (t u : ℝ) :
    136687500000 * (disc (39 / 1000) t (t-1+(3 / 2)*(t * u)) (capL t (t * u)) 1 (dual (39 / 1000) t)) = t^1 * eval2D dataSmallA t u := by
  dsimp only [dataSmallA, eval2D, eval1D, disc, k, capL, taper, dual]
  push_cast
  ring

theorem proofSmallA {t u : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ (1 / 2))
    (hl : -1 ≤ u) (hu : u ≤ 1) :
    0 ≤ disc (39 / 1000) t (t-1+(3 / 2)*(t * u)) (capL t (t * u)) 1 (dual (39 / 1000) t) := by
  have h := check2DCert_sound (x := t) (y := u)
    (by decide) (by decide) (by decide) (by decide) chkSmallA
    (by norm_num; exact ht) (by norm_num; exact ht1)
    (by norm_num; exact hl) (by norm_num; exact hu)
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 136687500000)
  rw [idSmallA]
  exact mul_nonneg (pow_nonneg ht _) h

private def dataTailA : List (List ℤ) := [
  [484578060, 1055802150, 3529469440, -4244198400, 2478848000],
  [2475943971, 1893562515, 7709448704, -9766448640, 6107852800],
  [4819624656, 301939560, 7817303424, -9475464960, 6557721600],
  [5209232116, -1668071340, 4741153024, -5031711360, 4186700800],
  [3621887096, -1858453740, 1741399424, -1532943360, 1844220800],
  [1708114002, -1020444750, 338254848, -213408000, 593049600],
  [545868656, -343507320, 16864384, 20517120, 132537600],
  [114173620, -71667180, -4622080, 12804480, 17971200],
  [14319420, -8289450, -624000, 1497600, 1123200],
  [830115, -377325, 0, 0, 0]
]

private theorem chkTailAL : checkTailBox dataTailA (-1) 0 1 = true := by decide

private theorem chkTailAR : checkTailBox dataTailA 0 1 1 = true := by decide

private theorem idTailA (t u : ℝ) :
    evalTail dataTailA u t = 216000000 * (disc (39 / 1000) (2+t) ((2+t)-1+(3 / 2)*((2+t)*u)) (capT (2+t) ((2+t)*u)) (denom (2+t)) 1) := by
  dsimp only [dataTailA, evalTail, eval1D, disc, k, capT, denom]
  push_cast
  ring

theorem proofTailA {t u : ℝ} (ht : 0 ≤ t) (hl : -1 ≤ u) (hu : u ≤ 1) :
    0 ≤ disc (39 / 1000) (2+t) ((2+t)-1+(3 / 2)*((2+t)*u)) (capT (2+t) ((2+t)*u)) (denom (2+t)) 1 := by
  have h : 0 ≤ evalTail dataTailA u t := by
    rcases le_total u 0 with hx|hx
    · exact checkTailBox_sound (by decide) (by decide) chkTailAL
        (by norm_num; exact hl) (by norm_num; exact hx) ht
    · exact checkTailBox_sound (by decide) (by decide) chkTailAR
        (by norm_num; exact hx) (by norm_num; exact hu) ht
  rw [idTailA] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num)

end Arbor.LowScalar
end
end

section
noncomputable section
namespace Arbor.LowScalar

open BernsteinCert

private def dataMidAP0 : List (List ℤ) := [
  [55196847360, -238001587200, 745021421568, 0, 0],
  [-14308306560, -92252908800, 439095665664, -525786992640, 0],
  [-8259719040, 6277564800, 160382612736, -303652177920, 223708262400],
  [-2647378080, 8734003200, 33568027776, -86102714880, 193139251200],
  [-1423934640, 1584554400, -247826304, -16048730880, 88927372800],
  [13359600, 564829200, -2992451040, -2674788480, 28368748800],
  [2682000, 37908000, -1242874800, -141523200, 7268284800],
  [15750000, 0, -352800000, 0, 1411200000],
  [5062500, 0, -67200000, 0, 211680000],
  [562500, 0, -8400000, 0, 23520000],
  [140625, 0, -1050000, 0, 1960000]
]

private theorem chkMidAP0 : check2DCert dataMidAP0
    0 1 1 (0) 1 1 (.splitY (.splitY .leaf .leaf) .leaf) = true := by decide

private theorem idMidAP0 (t u : ℝ) :
    559872000000 * (disc (39 / 1000) (1-t/2) ((1-t/2)-1+(3 / 2)*(t*u)) (capL (1-t/2) (t*u)) 1 1) = t^2 * eval2D dataMidAP0 t u := by
  dsimp only [dataMidAP0, eval2D, eval1D, disc, k, capL, taper]
  push_cast
  ring

theorem proofMidAP0 {t u : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hl : 0 ≤ u) (hu : u ≤ 1) :
    0 ≤ disc (39 / 1000) (1-t/2) ((1-t/2)-1+(3 / 2)*(t*u)) (capL (1-t/2) (t*u)) 1 1 := by
  have h := check2DCert_sound (x := t) (y := u)
    (by decide) (by decide) (by decide) (by decide) chkMidAP0
    (by norm_num; exact ht) (by norm_num; exact ht1)
    (by norm_num; exact hl) (by norm_num; exact hu)
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 559872000000)
  rw [idMidAP0]
  exact mul_nonneg (pow_nonneg ht _) h

private def dataMidAM0 : List (List ℤ) := [
  [55196847360, 238001587200, 745021421568, 0, 0],
  [-14308306560, 92252908800, 439095665664, 525786992640, 0],
  [-8259719040, -6277564800, 160382612736, 303652177920, 223708262400],
  [-2647378080, -8734003200, 33568027776, 86102714880, 193139251200],
  [-1423934640, -1584554400, -247826304, 16048730880, 88927372800],
  [13359600, -564829200, -2992451040, 2674788480, 28368748800],
  [2682000, -37908000, -1242874800, 141523200, 7268284800],
  [15750000, 0, -352800000, 0, 1411200000],
  [5062500, 0, -67200000, 0, 211680000],
  [562500, 0, -8400000, 0, 23520000],
  [140625, 0, -1050000, 0, 1960000]
]

private theorem chkMidAM0 : check2DCert dataMidAM0
    0 1 1 (0) 1 1 .leaf = true := by decide

private theorem idMidAM0 (t u : ℝ) :
    559872000000 * (disc (39 / 1000) (1-t/2) ((1-t/2)-1+(3 / 2)*(-(t*u))) (capL (1-t/2) (-(t*u))) 1 1) = t^2 * eval2D dataMidAM0 t u := by
  dsimp only [dataMidAM0, eval2D, eval1D, disc, k, capL, taper]
  push_cast
  ring

theorem proofMidAM0 {t u : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hl : 0 ≤ u) (hu : u ≤ 1) :
    0 ≤ disc (39 / 1000) (1-t/2) ((1-t/2)-1+(3 / 2)*(-(t*u))) (capL (1-t/2) (-(t*u))) 1 1 := by
  have h := check2DCert_sound (x := t) (y := u)
    (by decide) (by decide) (by decide) (by decide) chkMidAM0
    (by norm_num; exact ht) (by norm_num; exact ht1)
    (by norm_num; exact hl) (by norm_num; exact hu)
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 559872000000)
  rw [idMidAM0]
  exact mul_nonneg (pow_nonneg ht _) h

end Arbor.LowScalar
end
end

section
noncomputable section
namespace Arbor.LowScalar

open BernsteinCert

private def dataMidAP1 : List (List ℤ) := [
  [745021421568, -238001587200, 55196847360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-525786992640, 439095665664, -92252908800, -14308306560, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [223708262400, -303652177920, 160382612736, 6277564800, -8259719040, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 193139251200, -86102714880, 33568027776, 8734003200, -2647378080, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 88927372800, -16048730880, -247826304, 1584554400, -1423934640, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 28368748800, -2674788480, -2992451040, 564829200, 13359600, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 7268284800, -141523200, -1242874800, 37908000, 2682000, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1411200000, 0, -352800000, 0, 15750000, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 211680000, 0, -67200000, 0, 5062500, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 23520000, 0, -8400000, 0, 562500, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1960000, 0, -1050000, 0, 140625]
]

private theorem chkMidAP1 : check2DCert dataMidAP1
    0 1 1 (0) 1 1 .leaf = true := by decide

private theorem idMidAP1 (t u : ℝ) :
    559872000000 * (disc (39 / 1000) (1-t*u/2) ((1-t*u/2)-1+(3 / 2)*t) (capL (1-t*u/2) t) 1 1) = t^2 * eval2D dataMidAP1 t u := by
  dsimp only [dataMidAP1, eval2D, eval1D, disc, k, capL, taper]
  push_cast
  ring

theorem proofMidAP1 {t u : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hl : 0 ≤ u) (hu : u ≤ 1) :
    0 ≤ disc (39 / 1000) (1-t*u/2) ((1-t*u/2)-1+(3 / 2)*t) (capL (1-t*u/2) t) 1 1 := by
  have h := check2DCert_sound (x := t) (y := u)
    (by decide) (by decide) (by decide) (by decide) chkMidAP1
    (by norm_num; exact ht) (by norm_num; exact ht1)
    (by norm_num; exact hl) (by norm_num; exact hu)
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 559872000000)
  rw [idMidAP1]
  exact mul_nonneg (pow_nonneg ht _) h

private def dataMidAM1 : List (List ℤ) := [
  [745021421568, 238001587200, 55196847360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [525786992640, 439095665664, 92252908800, -14308306560, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [223708262400, 303652177920, 160382612736, -6277564800, -8259719040, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 193139251200, 86102714880, 33568027776, -8734003200, -2647378080, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 88927372800, 16048730880, -247826304, -1584554400, -1423934640, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 28368748800, 2674788480, -2992451040, -564829200, 13359600, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 7268284800, 141523200, -1242874800, -37908000, 2682000, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1411200000, 0, -352800000, 0, 15750000, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 211680000, 0, -67200000, 0, 5062500, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 23520000, 0, -8400000, 0, 562500, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1960000, 0, -1050000, 0, 140625]
]

private theorem chkMidAM1 : check2DCert dataMidAM1
    0 1 1 (0) 1 1 .leaf = true := by decide

private theorem idMidAM1 (t u : ℝ) :
    559872000000 * (disc (39 / 1000) (1-t*u/2) ((1-t*u/2)-1+(3 / 2)*(-t)) (capL (1-t*u/2) (-t)) 1 1) = t^2 * eval2D dataMidAM1 t u := by
  dsimp only [dataMidAM1, eval2D, eval1D, disc, k, capL, taper]
  push_cast
  ring

theorem proofMidAM1 {t u : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hl : 0 ≤ u) (hu : u ≤ 1) :
    0 ≤ disc (39 / 1000) (1-t*u/2) ((1-t*u/2)-1+(3 / 2)*(-t)) (capL (1-t*u/2) (-t)) 1 1 := by
  have h := check2DCert_sound (x := t) (y := u)
    (by decide) (by decide) (by decide) (by decide) chkMidAM1
    (by norm_num; exact ht) (by norm_num; exact ht1)
    (by norm_num; exact hl) (by norm_num; exact hu)
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 559872000000)
  rw [idMidAM1]
  exact mul_nonneg (pow_nonneg ht _) h

end Arbor.LowScalar
end
end

section
noncomputable section
namespace Arbor.LowScalar

open BernsteinCert

private def dataBigAP0 : List (List ℤ) := [
  [62844384, 138971328, 287431104, 0, 0, 0, 0, 0, 0],
  [147573792, 244484832, 795222720, -202849920, 0, 0, 0, 0, 0],
  [129124904, 44102912, 901426848, -727589248, 108643136, 0, 0, 0, 0],
  [86056752, -172911528, 701995360, -1009993792, 430168000, -14489280, 0, 0, 0],
  [42522616, -193045464, 488226440, -693591232, 632916128, -64679680, 10644800, 0, 0],
  [13412816, -118983416, 237422848, -240199152, 399538848, -112807840, 64273600, 0, 0],
  [2828601, -47666736, 71790568, -866656, 67777336, -101855680, 164223200, 1280000, 320000],
  [245395, -11732493, 15293072, 53028096, -37897680, -66367720, 231983200, 8960000, 2560000],
  [-31200, -1660645, 402280, 26115376, -27048624, -50115480, 201359000, 26880000, 8960000],
  [0, -156000, -914160, 3942048, -11163168, -30352480, 117022000, 44800000, 17920000],
  [0, 0, -257400, -218960, -1063496, -5520240, 51578600, 44800000, 22400000],
  [0, 0, 0, -78000, 796880, 3114520, 18755200, 26880000, 17920000],
  [0, 0, 0, 0, 218400, 1502280, 4860200, 8960000, 8960000],
  [0, 0, 0, 0, 0, 234000, 702000, 1280000, 2560000],
  [0, 0, 0, 0, 0, 0, 70200, 0, 320000]
]

private theorem chkBigAP0 : check2DCert dataBigAP0
    0 1 1 (0) 1 1 .leaf = true := by decide

private theorem idBigAP0 (t u : ℝ) :
    216000000 * (disc (39 / 1000) (1+t) ((1+t)-1+(3 / 2)*((1+t)*(t*u))) (capH (1+t) ((1+t)*(t*u))) (denom (1+t)) 1) = t^2 * eval2D dataBigAP0 t u := by
  dsimp only [dataBigAP0, eval2D, eval1D, disc, k, capH, denom]
  push_cast
  ring

theorem proofBigAP0 {t u : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hl : 0 ≤ u) (hu : u ≤ 1) :
    0 ≤ disc (39 / 1000) (1+t) ((1+t)-1+(3 / 2)*((1+t)*(t*u))) (capH (1+t) ((1+t)*(t*u))) (denom (1+t)) 1 := by
  have h := check2DCert_sound (x := t) (y := u)
    (by decide) (by decide) (by decide) (by decide) chkBigAP0
    (by norm_num; exact ht) (by norm_num; exact ht1)
    (by norm_num; exact hl) (by norm_num; exact hu)
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 216000000)
  rw [idBigAP0]
  exact mul_nonneg (pow_nonneg ht _) h

private def dataBigAM0 : List (List ℤ) := [
  [62844384, -138971328, 287431104, 0, 0, 0, 0, 0, 0],
  [147573792, -244484832, 795222720, 202849920, 0, 0, 0, 0, 0],
  [129124904, -44102912, 901426848, 727589248, 108643136, 0, 0, 0, 0],
  [86056752, 172911528, 701995360, 1009993792, 430168000, 14489280, 0, 0, 0],
  [42522616, 193045464, 488226440, 693591232, 632916128, 64679680, 10644800, 0, 0],
  [13412816, 118983416, 237422848, 240199152, 399538848, 112807840, 64273600, 0, 0],
  [2828601, 47666736, 71790568, 866656, 67777336, 101855680, 164223200, -1280000, 320000],
  [245395, 11732493, 15293072, -53028096, -37897680, 66367720, 231983200, -8960000, 2560000],
  [-31200, 1660645, 402280, -26115376, -27048624, 50115480, 201359000, -26880000, 8960000],
  [0, 156000, -914160, -3942048, -11163168, 30352480, 117022000, -44800000, 17920000],
  [0, 0, -257400, 218960, -1063496, 5520240, 51578600, -44800000, 22400000],
  [0, 0, 0, 78000, 796880, -3114520, 18755200, -26880000, 17920000],
  [0, 0, 0, 0, 218400, -1502280, 4860200, -8960000, 8960000],
  [0, 0, 0, 0, 0, -234000, 702000, -1280000, 2560000],
  [0, 0, 0, 0, 0, 0, 70200, 0, 320000]
]

private theorem chkBigAM0 : check2DCert dataBigAM0
    0 1 1 (0) 1 1 .leaf = true := by decide

private theorem idBigAM0 (t u : ℝ) :
    216000000 * (disc (39 / 1000) (1+t) ((1+t)-1+(3 / 2)*(-((1+t)*(t*u)))) (capH (1+t) (-((1+t)*(t*u)))) (denom (1+t)) 1) = t^2 * eval2D dataBigAM0 t u := by
  dsimp only [dataBigAM0, eval2D, eval1D, disc, k, capH, denom]
  push_cast
  ring

theorem proofBigAM0 {t u : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hl : 0 ≤ u) (hu : u ≤ 1) :
    0 ≤ disc (39 / 1000) (1+t) ((1+t)-1+(3 / 2)*(-((1+t)*(t*u)))) (capH (1+t) (-((1+t)*(t*u)))) (denom (1+t)) 1 := by
  have h := check2DCert_sound (x := t) (y := u)
    (by decide) (by decide) (by decide) (by decide) chkBigAM0
    (by norm_num; exact ht) (by norm_num; exact ht1)
    (by norm_num; exact hl) (by norm_num; exact hu)
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 216000000)
  rw [idBigAM0]
  exact mul_nonneg (pow_nonneg ht _) h

end Arbor.LowScalar
end
end

section
noncomputable section
namespace Arbor.LowScalar

open BernsteinCert

private def dataBigAP1 : List (List ℤ) := [
  [287431104, 138971328, 62844384, 0, 0, 0, 0, 0, 0, 0, 0],
  [-202849920, 795222720, 244484832, 147573792, 0, 0, 0, 0, 0, 0, 0],
  [108643136, -727589248, 901426848, 44102912, 129124904, 0, 0, 0, 0, 0, 0],
  [-14489280, 430168000, -1009993792, 701995360, -172911528, 86056752, 0, 0, 0, 0, 0],
  [10644800, -64679680, 632916128, -693591232, 488226440, -193045464, 42522616, 0, 0, 0, 0],
  [0, 64273600, -112807840, 399538848, -240199152, 237422848, -118983416, 13412816, 0, 0, 0],
  [320000, 1280000, 164223200, -101855680, 67777336, -866656, 71790568, -47666736, 2828601, 0, 0],
  [0, 2560000, 8960000, 231983200, -66367720, -37897680, 53028096, 15293072, -11732493, 245395, 0],
  [0, 0, 8960000, 26880000, 201359000, -50115480, -27048624, 26115376, 402280, -1660645, -31200],
  [0, 0, 0, 17920000, 44800000, 117022000, -30352480, -11163168, 3942048, -914160, -156000],
  [0, 0, 0, 0, 22400000, 44800000, 51578600, -5520240, -1063496, -218960, -257400],
  [0, 0, 0, 0, 0, 17920000, 26880000, 18755200, 3114520, 796880, -78000],
  [0, 0, 0, 0, 0, 0, 8960000, 8960000, 4860200, 1502280, 218400],
  [0, 0, 0, 0, 0, 0, 0, 2560000, 1280000, 702000, 234000],
  [0, 0, 0, 0, 0, 0, 0, 0, 320000, 0, 70200]
]

private theorem chkBigAP1 : check2DCert dataBigAP1
    0 1 1 (0) 1 1 .leaf = true := by decide

private theorem idBigAP1 (t u : ℝ) :
    216000000 * (disc (39 / 1000) (1+t*u) ((1+t*u)-1+(3 / 2)*((1+t*u)*t)) (capH (1+t*u) ((1+t*u)*t)) (denom (1+t*u)) 1) = t^2 * eval2D dataBigAP1 t u := by
  dsimp only [dataBigAP1, eval2D, eval1D, disc, k, capH, denom]
  push_cast
  ring

theorem proofBigAP1 {t u : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hl : 0 ≤ u) (hu : u ≤ 1) :
    0 ≤ disc (39 / 1000) (1+t*u) ((1+t*u)-1+(3 / 2)*((1+t*u)*t)) (capH (1+t*u) ((1+t*u)*t)) (denom (1+t*u)) 1 := by
  have h := check2DCert_sound (x := t) (y := u)
    (by decide) (by decide) (by decide) (by decide) chkBigAP1
    (by norm_num; exact ht) (by norm_num; exact ht1)
    (by norm_num; exact hl) (by norm_num; exact hu)
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 216000000)
  rw [idBigAP1]
  exact mul_nonneg (pow_nonneg ht _) h

private def dataBigAM1 : List (List ℤ) := [
  [287431104, -138971328, 62844384, 0, 0, 0, 0, 0, 0, 0, 0],
  [202849920, 795222720, -244484832, 147573792, 0, 0, 0, 0, 0, 0, 0],
  [108643136, 727589248, 901426848, -44102912, 129124904, 0, 0, 0, 0, 0, 0],
  [14489280, 430168000, 1009993792, 701995360, 172911528, 86056752, 0, 0, 0, 0, 0],
  [10644800, 64679680, 632916128, 693591232, 488226440, 193045464, 42522616, 0, 0, 0, 0],
  [0, 64273600, 112807840, 399538848, 240199152, 237422848, 118983416, 13412816, 0, 0, 0],
  [320000, -1280000, 164223200, 101855680, 67777336, 866656, 71790568, 47666736, 2828601, 0, 0],
  [0, 2560000, -8960000, 231983200, 66367720, -37897680, -53028096, 15293072, 11732493, 245395, 0],
  [0, 0, 8960000, -26880000, 201359000, 50115480, -27048624, -26115376, 402280, 1660645, -31200],
  [0, 0, 0, 17920000, -44800000, 117022000, 30352480, -11163168, -3942048, -914160, 156000],
  [0, 0, 0, 0, 22400000, -44800000, 51578600, 5520240, -1063496, 218960, -257400],
  [0, 0, 0, 0, 0, 17920000, -26880000, 18755200, -3114520, 796880, 78000],
  [0, 0, 0, 0, 0, 0, 8960000, -8960000, 4860200, -1502280, 218400],
  [0, 0, 0, 0, 0, 0, 0, 2560000, -1280000, 702000, -234000],
  [0, 0, 0, 0, 0, 0, 0, 0, 320000, 0, 70200]
]

private theorem chkBigAM1 : check2DCert dataBigAM1
    0 1 1 (0) 1 1 .leaf = true := by decide

private theorem idBigAM1 (t u : ℝ) :
    216000000 * (disc (39 / 1000) (1+t*u) ((1+t*u)-1+(3 / 2)*(-((1+t*u)*t))) (capH (1+t*u) (-((1+t*u)*t))) (denom (1+t*u)) 1) = t^2 * eval2D dataBigAM1 t u := by
  dsimp only [dataBigAM1, eval2D, eval1D, disc, k, capH, denom]
  push_cast
  ring

theorem proofBigAM1 {t u : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hl : 0 ≤ u) (hu : u ≤ 1) :
    0 ≤ disc (39 / 1000) (1+t*u) ((1+t*u)-1+(3 / 2)*(-((1+t*u)*t))) (capH (1+t*u) (-((1+t*u)*t))) (denom (1+t*u)) 1 := by
  have h := check2DCert_sound (x := t) (y := u)
    (by decide) (by decide) (by decide) (by decide) chkBigAM1
    (by norm_num; exact ht) (by norm_num; exact ht1)
    (by norm_num; exact hl) (by norm_num; exact hu)
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 216000000)
  rw [idBigAM1]
  exact mul_nonneg (pow_nonneg ht _) h

end Arbor.LowScalar
end
end

section
noncomputable section
namespace Arbor.LowScalar

theorem positiveA {x v : ℝ} (hx : 0 ≤ x) (hvl : -x ≤ v) (hvu : v ≤ x) :
    Positive (39 / 1000) (3 / 2) x v := by
  unfold Positive
  split_ifs with hs hm ht
  · obtain ⟨u,hl,hu,he⟩ := signed_param hvl hvu
    rw [he]
    exact proofSmallA hx hs hl hu
  · let Q := fun t u : ℝ =>
      0 ≤ disc (39 / 1000) (1-t/2) ((1-t/2)-1+(3 / 2)*u) (capL (1-t/2) u) 1 1
    have h := sectors (Q := Q) (t := 2*(1-x)) (u := v)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (fun _ _ => proofMidAP0) (fun _ _ => proofMidAP1)
      (fun _ _ => proofMidAM0) (fun _ _ => proofMidAM1)
    unfold Q at h
    rw [show 1-2*(1-x)/2=x by ring] at h
    exact h
  · obtain ⟨u,hl,hu,he⟩ := signed_param hvl hvu
    let Q := fun t u : ℝ =>
      0 ≤ disc (39 / 1000) (1+t) ((1+t)-1+(3 / 2)*((1+t)*u))
        (capH (1+t) ((1+t)*u)) (denom (1+t)) 1
    have h := sectors (Q := Q) (t := x-1) (u := u)
      (by linarith) (by linarith) hl hu
      (fun _ _ => proofBigAP0) (fun _ _ => proofBigAP1)
      (fun _ _ i j l h => by simpa only [Q,mul_neg] using (proofBigAM0 i j l h))
      (fun _ _ i j l h => by simpa only [Q,mul_neg] using (proofBigAM1 i j l h))
    unfold Q at h
    rw [show 1+(x-1)=x by ring,←he] at h
    exact h
  · obtain ⟨u,hl,hu,he⟩ := signed_param hvl hvu
    have h := proofTailA (t := x-2) (u := u) (by linarith) hl hu
    rw [show 2+(x-2)=x by ring] at h
    rw [he]
    exact h

theorem asym150 (S P b y : ℝ)
    (hS : 0 ≤ S) (hP : 0 ≤ P) (hb : 0 ≤ b)
    (hb' : b = 0 ∨ b ≤ min P (2-P)) :
    let x := (S+P)/2
    let r := x-1+(3 / 2)*((P-S)/2)
    S*(P-b)*Real.exp (1-x+3/4*b+y-y^2/6) ≤
      x+y+(39 / 1000)*(r+43/10*y)^2+(823 / 2500)*max 0 (-x-y) := by
  dsimp only
  have h := positiveA (x := (S+P)/2) (v := (P-S)/2)
    (by linarith only [hS,hP]) (by linarith only [hP]) (by linarith only [hS])
  have hm := goal_expand (close hS hP hb hb' rfl rfl
    (by norm_num [k]) (by norm_num [k]) h y)
  rw [show 1-4*((39 / 1000):ℝ)*k=(823 / 2500) by norm_num [k]] at hm
  exact hm

end Arbor.LowScalar
end
end

section
noncomputable section
namespace Arbor.LowScalar

open BernsteinCert

private def dataSmallB : List (List ℤ) := [
  [594643718799, -403793998128, 0, 0, 0],
  [-2854145035098, -381090243744, 3187663983000, 0, 0],
  [5143754542500, 1868763960000, -4800837573000, -1744179696000, 0],
  [-3401513505000, -2119604760000, 1713548298000, 1978297776000, 1363784464000],
  [-15804697500, 1166153760000, 2736473691000, -1088410176000, -2540274464000],
  [1695306667500, -389827080000, -4175899863000, 363838608000, 2420706064000],
  [-1480623075000, 73972440000, 3005532390000, -69040944000, -1515376352000],
  [737431650000, -5119200000, -1406364900000, 4777920000, 670222336000],
  [-244125000000, 0, 455700000000, 0, -212660000000],
  [54562500000, 0, -101850000000, 0, 47530000000],
  [-7875000000, 0, 14700000000, 0, -6860000000],
  [562500000, 0, -1050000000, 0, 490000000]
]

private theorem chkSmallB : check2DCert dataSmallB
    0 1 2 (-1) 1 1 (.splitY .leaf (.splitY (.splitY .leaf .leaf) .leaf)) = true := by decide

private theorem idSmallB (t u : ℝ) :
    546750000000 * (disc (79 / 2000) t (t-1+(8 / 5)*(t * u)) (capL t (t * u)) 1 (dual (79 / 2000) t)) = t^1 * eval2D dataSmallB t u := by
  dsimp only [dataSmallB, eval2D, eval1D, disc, k, capL, taper, dual]
  push_cast
  ring

theorem proofSmallB {t u : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ (1 / 2))
    (hl : -1 ≤ u) (hu : u ≤ 1) :
    0 ≤ disc (79 / 2000) t (t-1+(8 / 5)*(t * u)) (capL t (t * u)) 1 (dual (79 / 2000) t) := by
  have h := check2DCert_sound (x := t) (y := u)
    (by decide) (by decide) (by decide) (by decide) chkSmallB
    (by norm_num; exact ht) (by norm_num; exact ht1)
    (by norm_num; exact hl) (by norm_num; exact hu)
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 546750000000)
  rw [idSmallB]
  exact mul_nonneg (pow_nonneg ht _) h

private def dataTailB : List (List ℤ) := [
  [1031264660, 2281254560, 6847976960, -9170370560, 5313658880],
  [5198167531, 4091389776, 14607981056, -21102206976, 13278117888],
  [10031024816, 652395904, 14412678528, -20473483264, 14514651136],
  [10762337876, -3604174656, 8471741696, -10871937024, 9449504768],
  [7436015656, -4015530816, 2958090496, -3312205824, 4225466368],
  [3489502722, -2204858400, 496038912, -461107200, 1366818816],
  [1111028816, -742210688, -6931072, 44331008, 305463296],
  [231756820, -154850112, -14706432, 27666432, 41418752],
  [29015620, -17910880, -1577472, 3235840, 2588672],
  [1681515, -815280, 0, 0, 0]
]

private theorem chkTailBL : checkTailBox dataTailB (-1) 0 1 = true := by decide

private theorem chkTailBR : checkTailBox dataTailB 0 1 1 = true := by decide

private theorem idTailB (t u : ℝ) :
    evalTail dataTailB u t = 432000000 * (disc (79 / 2000) (2+t) ((2+t)-1+(8 / 5)*((2+t)*u)) (capT (2+t) ((2+t)*u)) (denom (2+t)) 1) := by
  dsimp only [dataTailB, evalTail, eval1D, disc, k, capT, denom]
  push_cast
  ring

theorem proofTailB {t u : ℝ} (ht : 0 ≤ t) (hl : -1 ≤ u) (hu : u ≤ 1) :
    0 ≤ disc (79 / 2000) (2+t) ((2+t)-1+(8 / 5)*((2+t)*u)) (capT (2+t) ((2+t)*u)) (denom (2+t)) 1 := by
  have h : 0 ≤ evalTail dataTailB u t := by
    rcases le_total u 0 with hx|hx
    · exact checkTailBox_sound (by decide) (by decide) chkTailBL
        (by norm_num; exact hl) (by norm_num; exact hx) ht
    · exact checkTailBox_sound (by decide) (by decide) chkTailBR
        (by norm_num; exact hx) (by norm_num; exact hu) ht
  rw [idTailB] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num)

end Arbor.LowScalar
end
end

section
noncomputable section
namespace Arbor.LowScalar

open BernsteinCert

private def dataMidBP0 : List (List ℤ) := [
  [58895268480, -257123082240, 754364565504, 0, 0],
  [-14392054080, -99664680960, 455994842112, -568029708288, 0],
  [-8585766720, 6781916160, 165256236288, -328048164864, 233023537152],
  [-2718703440, 9435709440, 34087091328, -93020368896, 197796888576],
  [-1447382520, 1711860480, -261652032, -17338116096, 90091782144],
  [11107800, 610208640, -3000162240, -2889686016, 28562817024],
  [2601000, 40953600, -1251236160, -152893440, 7300629504],
  [15750000, 0, -352800000, 0, 1411200000],
  [5062500, 0, -67200000, 0, 211680000],
  [562500, 0, -8400000, 0, 23520000],
  [140625, 0, -1050000, 0, 1960000]
]

private theorem chkMidBP0 : check2DCert dataMidBP0
    0 1 1 (0) 1 1 (.splitY (.splitY .leaf .leaf) .leaf) = true := by decide

private theorem idMidBP0 (t u : ℝ) :
    559872000000 * (disc (79 / 2000) (1-t/2) ((1-t/2)-1+(8 / 5)*(t*u)) (capL (1-t/2) (t*u)) 1 1) = t^2 * eval2D dataMidBP0 t u := by
  dsimp only [dataMidBP0, eval2D, eval1D, disc, k, capL, taper]
  push_cast
  ring

theorem proofMidBP0 {t u : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hl : 0 ≤ u) (hu : u ≤ 1) :
    0 ≤ disc (79 / 2000) (1-t/2) ((1-t/2)-1+(8 / 5)*(t*u)) (capL (1-t/2) (t*u)) 1 1 := by
  have h := check2DCert_sound (x := t) (y := u)
    (by decide) (by decide) (by decide) (by decide) chkMidBP0
    (by norm_num; exact ht) (by norm_num; exact ht1)
    (by norm_num; exact hl) (by norm_num; exact hu)
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 559872000000)
  rw [idMidBP0]
  exact mul_nonneg (pow_nonneg ht _) h

private def dataMidBM0 : List (List ℤ) := [
  [58895268480, 257123082240, 754364565504, 0, 0],
  [-14392054080, 99664680960, 455994842112, 568029708288, 0],
  [-8585766720, -6781916160, 165256236288, 328048164864, 233023537152],
  [-2718703440, -9435709440, 34087091328, 93020368896, 197796888576],
  [-1447382520, -1711860480, -261652032, 17338116096, 90091782144],
  [11107800, -610208640, -3000162240, 2889686016, 28562817024],
  [2601000, -40953600, -1251236160, 152893440, 7300629504],
  [15750000, 0, -352800000, 0, 1411200000],
  [5062500, 0, -67200000, 0, 211680000],
  [562500, 0, -8400000, 0, 23520000],
  [140625, 0, -1050000, 0, 1960000]
]

private theorem chkMidBM0 : check2DCert dataMidBM0
    0 1 1 (0) 1 1 .leaf = true := by decide

private theorem idMidBM0 (t u : ℝ) :
    559872000000 * (disc (79 / 2000) (1-t/2) ((1-t/2)-1+(8 / 5)*(-(t*u))) (capL (1-t/2) (-(t*u))) 1 1) = t^2 * eval2D dataMidBM0 t u := by
  dsimp only [dataMidBM0, eval2D, eval1D, disc, k, capL, taper]
  push_cast
  ring

theorem proofMidBM0 {t u : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hl : 0 ≤ u) (hu : u ≤ 1) :
    0 ≤ disc (79 / 2000) (1-t/2) ((1-t/2)-1+(8 / 5)*(-(t*u))) (capL (1-t/2) (-(t*u))) 1 1 := by
  have h := check2DCert_sound (x := t) (y := u)
    (by decide) (by decide) (by decide) (by decide) chkMidBM0
    (by norm_num; exact ht) (by norm_num; exact ht1)
    (by norm_num; exact hl) (by norm_num; exact hu)
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 559872000000)
  rw [idMidBM0]
  exact mul_nonneg (pow_nonneg ht _) h

end Arbor.LowScalar
end
end

section
noncomputable section
namespace Arbor.LowScalar

open BernsteinCert

private def dataMidBP1 : List (List ℤ) := [
  [754364565504, -257123082240, 58895268480, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-568029708288, 455994842112, -99664680960, -14392054080, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [233023537152, -328048164864, 165256236288, 6781916160, -8585766720, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 197796888576, -93020368896, 34087091328, 9435709440, -2718703440, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 90091782144, -17338116096, -261652032, 1711860480, -1447382520, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 28562817024, -2889686016, -3000162240, 610208640, 11107800, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 7300629504, -152893440, -1251236160, 40953600, 2601000, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1411200000, 0, -352800000, 0, 15750000, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 211680000, 0, -67200000, 0, 5062500, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 23520000, 0, -8400000, 0, 562500, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1960000, 0, -1050000, 0, 140625]
]

private theorem chkMidBP1 : check2DCert dataMidBP1
    0 1 1 (0) 1 1 .leaf = true := by decide

private theorem idMidBP1 (t u : ℝ) :
    559872000000 * (disc (79 / 2000) (1-t*u/2) ((1-t*u/2)-1+(8 / 5)*t) (capL (1-t*u/2) t) 1 1) = t^2 * eval2D dataMidBP1 t u := by
  dsimp only [dataMidBP1, eval2D, eval1D, disc, k, capL, taper]
  push_cast
  ring

theorem proofMidBP1 {t u : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hl : 0 ≤ u) (hu : u ≤ 1) :
    0 ≤ disc (79 / 2000) (1-t*u/2) ((1-t*u/2)-1+(8 / 5)*t) (capL (1-t*u/2) t) 1 1 := by
  have h := check2DCert_sound (x := t) (y := u)
    (by decide) (by decide) (by decide) (by decide) chkMidBP1
    (by norm_num; exact ht) (by norm_num; exact ht1)
    (by norm_num; exact hl) (by norm_num; exact hu)
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 559872000000)
  rw [idMidBP1]
  exact mul_nonneg (pow_nonneg ht _) h

private def dataMidBM1 : List (List ℤ) := [
  [754364565504, 257123082240, 58895268480, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [568029708288, 455994842112, 99664680960, -14392054080, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [233023537152, 328048164864, 165256236288, -6781916160, -8585766720, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 197796888576, 93020368896, 34087091328, -9435709440, -2718703440, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 90091782144, 17338116096, -261652032, -1711860480, -1447382520, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 28562817024, 2889686016, -3000162240, -610208640, 11107800, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 7300629504, 152893440, -1251236160, -40953600, 2601000, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1411200000, 0, -352800000, 0, 15750000, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 211680000, 0, -67200000, 0, 5062500, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 23520000, 0, -8400000, 0, 562500, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1960000, 0, -1050000, 0, 140625]
]

private theorem chkMidBM1 : check2DCert dataMidBM1
    0 1 1 (0) 1 1 .leaf = true := by decide

private theorem idMidBM1 (t u : ℝ) :
    559872000000 * (disc (79 / 2000) (1-t*u/2) ((1-t*u/2)-1+(8 / 5)*(-t)) (capL (1-t*u/2) (-t)) 1 1) = t^2 * eval2D dataMidBM1 t u := by
  dsimp only [dataMidBM1, eval2D, eval1D, disc, k, capL, taper]
  push_cast
  ring

theorem proofMidBM1 {t u : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hl : 0 ≤ u) (hu : u ≤ 1) :
    0 ≤ disc (79 / 2000) (1-t*u/2) ((1-t*u/2)-1+(8 / 5)*(-t)) (capL (1-t*u/2) (-t)) 1 1 := by
  have h := check2DCert_sound (x := t) (y := u)
    (by decide) (by decide) (by decide) (by decide) chkMidBM1
    (by norm_num; exact ht) (by norm_num; exact ht1)
    (by norm_num; exact hl) (by norm_num; exact hu)
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 559872000000)
  rw [idMidBM1]
  exact mul_nonneg (pow_nonneg ht _) h

end Arbor.LowScalar
end
end

section
noncomputable section
namespace Arbor.LowScalar

open BernsteinCert

private def dataBigBP0 : List (List ℤ) := [
  [136038624, -488268672, 582071424, 0, 0, 0, 0, 0, 0],
  [315546912, -1279246080, 1470502656, 438294528, 0, 0, 0, 0, 0],
  [275306344, -1354187456, 1173476160, 1670479744, 225539008, 0, 0, 0, 0],
  [181415472, -856795776, 150169088, 2480843008, 1020895808, 31306752, 0, 0, 0],
  [88768376, -432831312, -363188816, 1831965376, 1930292704, 224032768, 21803008, 0, 0],
  [27890576, -186635920, -385674000, 769258752, 2058725728, 658888192, 132141056, 0, 0],
  [5843961, -56336592, -211584080, 271431376, 1462782312, 1033799680, 339484672, 2560000, 640000],
  [517595, -10549824, -67116272, 114116112, 770262128, 937139584, 483561472, 17920000, 5120000],
  [-63200, -1527728, -13929696, 29543120, 292042608, 502267776, 425072640, 53760000, 17920000],
  [0, 75840, -793792, 1050864, 71619424, 168771328, 251371520, 89600000, 35840000],
  [0, 0, 242688, -53536, 11527528, 48006912, 112633856, 89600000, 44800000],
  [0, 0, 0, -197184, 339792, 14276480, 41275392, 53760000, 35840000],
  [0, 0, 0, 0, -341280, 2396544, 10811392, 17920000, 17920000],
  [0, 0, 0, 0, 0, 121344, 1617920, 2560000, 5120000],
  [0, 0, 0, 0, 0, 0, 161792, 0, 640000]
]

private theorem chkBigBP0 : check2DCert dataBigBP0
    0 1 1 (0) 1 1 (.splitY (.splitY .leaf .leaf) .leaf) = true := by decide

private theorem idBigBP0 (t u : ℝ) :
    432000000 * (disc (79 / 2000) (1+t) ((1+t)-1+(-8 / 5)*((1+t)*(t*u))) (capH (1+t) ((1+t)*(t*u))) (denom (1+t)) 1) = t^2 * eval2D dataBigBP0 t u := by
  dsimp only [dataBigBP0, eval2D, eval1D, disc, k, capH, denom]
  push_cast
  ring

theorem proofBigBP0 {t u : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hl : 0 ≤ u) (hu : u ≤ 1) :
    0 ≤ disc (79 / 2000) (1+t) ((1+t)-1+(-8 / 5)*((1+t)*(t*u))) (capH (1+t) ((1+t)*(t*u))) (denom (1+t)) 1 := by
  have h := check2DCert_sound (x := t) (y := u)
    (by decide) (by decide) (by decide) (by decide) chkBigBP0
    (by norm_num; exact ht) (by norm_num; exact ht1)
    (by norm_num; exact hl) (by norm_num; exact hu)
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 432000000)
  rw [idBigBP0]
  exact mul_nonneg (pow_nonneg ht _) h

private def dataBigBM0 : List (List ℤ) := [
  [136038624, 488268672, 582071424, 0, 0, 0, 0, 0, 0],
  [315546912, 1279246080, 1470502656, -438294528, 0, 0, 0, 0, 0],
  [275306344, 1354187456, 1173476160, -1670479744, 225539008, 0, 0, 0, 0],
  [181415472, 856795776, 150169088, -2480843008, 1020895808, -31306752, 0, 0, 0],
  [88768376, 432831312, -363188816, -1831965376, 1930292704, -224032768, 21803008, 0, 0],
  [27890576, 186635920, -385674000, -769258752, 2058725728, -658888192, 132141056, 0, 0],
  [5843961, 56336592, -211584080, -271431376, 1462782312, -1033799680, 339484672, -2560000, 640000],
  [517595, 10549824, -67116272, -114116112, 770262128, -937139584, 483561472, -17920000, 5120000],
  [-63200, 1527728, -13929696, -29543120, 292042608, -502267776, 425072640, -53760000, 17920000],
  [0, -75840, -793792, -1050864, 71619424, -168771328, 251371520, -89600000, 35840000],
  [0, 0, 242688, 53536, 11527528, -48006912, 112633856, -89600000, 44800000],
  [0, 0, 0, 197184, 339792, -14276480, 41275392, -53760000, 35840000],
  [0, 0, 0, 0, -341280, -2396544, 10811392, -17920000, 17920000],
  [0, 0, 0, 0, 0, -121344, 1617920, -2560000, 5120000],
  [0, 0, 0, 0, 0, 0, 161792, 0, 640000]
]

private theorem chkBigBM0 : check2DCert dataBigBM0
    0 1 1 (0) 1 1 .leaf = true := by decide

private theorem idBigBM0 (t u : ℝ) :
    432000000 * (disc (79 / 2000) (1+t) ((1+t)-1+(-8 / 5)*(-((1+t)*(t*u)))) (capH (1+t) (-((1+t)*(t*u)))) (denom (1+t)) 1) = t^2 * eval2D dataBigBM0 t u := by
  dsimp only [dataBigBM0, eval2D, eval1D, disc, k, capH, denom]
  push_cast
  ring

theorem proofBigBM0 {t u : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hl : 0 ≤ u) (hu : u ≤ 1) :
    0 ≤ disc (79 / 2000) (1+t) ((1+t)-1+(-8 / 5)*(-((1+t)*(t*u)))) (capH (1+t) (-((1+t)*(t*u)))) (denom (1+t)) 1 := by
  have h := check2DCert_sound (x := t) (y := u)
    (by decide) (by decide) (by decide) (by decide) chkBigBM0
    (by norm_num; exact ht) (by norm_num; exact ht1)
    (by norm_num; exact hl) (by norm_num; exact hu)
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 432000000)
  rw [idBigBM0]
  exact mul_nonneg (pow_nonneg ht _) h

end Arbor.LowScalar
end
end

section
noncomputable section
namespace Arbor.LowScalar

open BernsteinCert

private def dataBigBP1 : List (List ℤ) := [
  [582071424, -488268672, 136038624, 0, 0, 0, 0, 0, 0, 0, 0],
  [438294528, 1470502656, -1279246080, 315546912, 0, 0, 0, 0, 0, 0, 0],
  [225539008, 1670479744, 1173476160, -1354187456, 275306344, 0, 0, 0, 0, 0, 0],
  [31306752, 1020895808, 2480843008, 150169088, -856795776, 181415472, 0, 0, 0, 0, 0],
  [21803008, 224032768, 1930292704, 1831965376, -363188816, -432831312, 88768376, 0, 0, 0, 0],
  [0, 132141056, 658888192, 2058725728, 769258752, -385674000, -186635920, 27890576, 0, 0, 0],
  [640000, 2560000, 339484672, 1033799680, 1462782312, 271431376, -211584080, -56336592, 5843961, 0, 0],
  [0, 5120000, 17920000, 483561472, 937139584, 770262128, 114116112, -67116272, -10549824, 517595, 0],
  [0, 0, 17920000, 53760000, 425072640, 502267776, 292042608, 29543120, -13929696, -1527728, -63200],
  [0, 0, 0, 35840000, 89600000, 251371520, 168771328, 71619424, 1050864, -793792, 75840],
  [0, 0, 0, 0, 44800000, 89600000, 112633856, 48006912, 11527528, -53536, 242688],
  [0, 0, 0, 0, 0, 35840000, 53760000, 41275392, 14276480, 339792, -197184],
  [0, 0, 0, 0, 0, 0, 17920000, 17920000, 10811392, 2396544, -341280],
  [0, 0, 0, 0, 0, 0, 0, 5120000, 2560000, 1617920, 121344],
  [0, 0, 0, 0, 0, 0, 0, 0, 640000, 0, 161792]
]

private theorem chkBigBP1 : check2DCert dataBigBP1
    0 1 1 (0) 1 1 .leaf = true := by decide

private theorem idBigBP1 (t u : ℝ) :
    432000000 * (disc (79 / 2000) (1+t*u) ((1+t*u)-1+(-8 / 5)*((1+t*u)*t)) (capH (1+t*u) ((1+t*u)*t)) (denom (1+t*u)) 1) = t^2 * eval2D dataBigBP1 t u := by
  dsimp only [dataBigBP1, eval2D, eval1D, disc, k, capH, denom]
  push_cast
  ring

theorem proofBigBP1 {t u : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hl : 0 ≤ u) (hu : u ≤ 1) :
    0 ≤ disc (79 / 2000) (1+t*u) ((1+t*u)-1+(-8 / 5)*((1+t*u)*t)) (capH (1+t*u) ((1+t*u)*t)) (denom (1+t*u)) 1 := by
  have h := check2DCert_sound (x := t) (y := u)
    (by decide) (by decide) (by decide) (by decide) chkBigBP1
    (by norm_num; exact ht) (by norm_num; exact ht1)
    (by norm_num; exact hl) (by norm_num; exact hu)
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 432000000)
  rw [idBigBP1]
  exact mul_nonneg (pow_nonneg ht _) h

private def dataBigBM1 : List (List ℤ) := [
  [582071424, 488268672, 136038624, 0, 0, 0, 0, 0, 0, 0, 0],
  [-438294528, 1470502656, 1279246080, 315546912, 0, 0, 0, 0, 0, 0, 0],
  [225539008, -1670479744, 1173476160, 1354187456, 275306344, 0, 0, 0, 0, 0, 0],
  [-31306752, 1020895808, -2480843008, 150169088, 856795776, 181415472, 0, 0, 0, 0, 0],
  [21803008, -224032768, 1930292704, -1831965376, -363188816, 432831312, 88768376, 0, 0, 0, 0],
  [0, 132141056, -658888192, 2058725728, -769258752, -385674000, 186635920, 27890576, 0, 0, 0],
  [640000, -2560000, 339484672, -1033799680, 1462782312, -271431376, -211584080, 56336592, 5843961, 0, 0],
  [0, 5120000, -17920000, 483561472, -937139584, 770262128, -114116112, -67116272, 10549824, 517595, 0],
  [0, 0, 17920000, -53760000, 425072640, -502267776, 292042608, -29543120, -13929696, 1527728, -63200],
  [0, 0, 0, 35840000, -89600000, 251371520, -168771328, 71619424, -1050864, -793792, -75840],
  [0, 0, 0, 0, 44800000, -89600000, 112633856, -48006912, 11527528, 53536, 242688],
  [0, 0, 0, 0, 0, 35840000, -53760000, 41275392, -14276480, 339792, 197184],
  [0, 0, 0, 0, 0, 0, 17920000, -17920000, 10811392, -2396544, -341280],
  [0, 0, 0, 0, 0, 0, 0, 5120000, -2560000, 1617920, -121344],
  [0, 0, 0, 0, 0, 0, 0, 0, 640000, 0, 161792]
]

private theorem chkBigBM1 : check2DCert dataBigBM1
    0 1 1 (0) 1 1 .leaf = true := by decide

private theorem idBigBM1 (t u : ℝ) :
    432000000 * (disc (79 / 2000) (1+t*u) ((1+t*u)-1+(-8 / 5)*(-((1+t*u)*t))) (capH (1+t*u) (-((1+t*u)*t))) (denom (1+t*u)) 1) = t^2 * eval2D dataBigBM1 t u := by
  dsimp only [dataBigBM1, eval2D, eval1D, disc, k, capH, denom]
  push_cast
  ring

theorem proofBigBM1 {t u : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hl : 0 ≤ u) (hu : u ≤ 1) :
    0 ≤ disc (79 / 2000) (1+t*u) ((1+t*u)-1+(-8 / 5)*(-((1+t*u)*t))) (capH (1+t*u) (-((1+t*u)*t))) (denom (1+t*u)) 1 := by
  have h := check2DCert_sound (x := t) (y := u)
    (by decide) (by decide) (by decide) (by decide) chkBigBM1
    (by norm_num; exact ht) (by norm_num; exact ht1)
    (by norm_num; exact hl) (by norm_num; exact hu)
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 432000000)
  rw [idBigBM1]
  exact mul_nonneg (pow_nonneg ht _) h

end Arbor.LowScalar
end
end

section
noncomputable section
namespace Arbor.LowScalar

theorem positiveB {x v : ℝ} (hx : 0 ≤ x) (hvl : -x ≤ v) (hvu : v ≤ x) :
    Positive (79 / 2000) (-8 / 5) x v := by
  have hmin : -x ≤ -v := by linarith only [hvu]
  have hmax : -v ≤ x := by linarith only [hvl]
  have hsm : capL x (-v) = capL x v := by unfold capL; rw [neg_sq]
  have hst : capT x (-v) = capT x v := by unfold capT; rw [neg_sq]
  have hsg : x-1+(-8/5)*v = x-1+(8/5)*(-v) := by ring
  unfold Positive
  split_ifs with hs hm ht
  · obtain ⟨u,hl,hu,he⟩ := signed_param hmin hmax
    rw [hsg, ← hsm,he]
    exact proofSmallB hx hs hl hu
  · let Q := fun t u : ℝ =>
      0 ≤ disc (79 / 2000) (1-t/2) ((1-t/2)-1+(8 / 5)*u) (capL (1-t/2) u) 1 1
    have h := sectors (Q := Q) (t := 2*(1-x)) (u := (-v))
      (by linarith) (by linarith) (by linarith) (by linarith)
      (fun _ _ => proofMidBP0) (fun _ _ => proofMidBP1)
      (fun _ _ => proofMidBM0) (fun _ _ => proofMidBM1)
    unfold Q at h
    rw [show 1-2*(1-x)/2=x by ring] at h
    rw [hsg, ← hsm]
    exact h
  · obtain ⟨u,hl,hu,he⟩ := signed_param hvl hvu
    let Q := fun t u : ℝ =>
      0 ≤ disc (79 / 2000) (1+t) ((1+t)-1+(-8 / 5)*((1+t)*u))
        (capH (1+t) ((1+t)*u)) (denom (1+t)) 1
    have h := sectors (Q := Q) (t := x-1) (u := u)
      (by linarith) (by linarith) hl hu
      (fun _ _ => proofBigBP0) (fun _ _ => proofBigBP1)
      (fun _ _ i j l h => by simpa only [Q,mul_neg] using (proofBigBM0 i j l h))
      (fun _ _ i j l h => by simpa only [Q,mul_neg] using (proofBigBM1 i j l h))
    unfold Q at h
    rw [show 1+(x-1)=x by ring,←he] at h
    exact h
  · obtain ⟨u,hl,hu,he⟩ := signed_param hmin hmax
    have h := proofTailB (t := x-2) (u := u) (by linarith) hl hu
    rw [show 2+(x-2)=x by ring] at h
    rw [hsg, ← hst,he]
    exact h

theorem asymNeg160 (S P b y : ℝ)
    (hS : 0 ≤ S) (hP : 0 ≤ P) (hb : 0 ≤ b)
    (hb' : b = 0 ∨ b ≤ min P (2-P)) :
    let x := (S+P)/2
    let r := x-1+(-8 / 5)*((P-S)/2)
    S*(P-b)*Real.exp (1-x+3/4*b+y-y^2/6) ≤
      x+y+(79 / 2000)*(r+43/10*y)^2+(1603 / 5000)*max 0 (-x-y) := by
  dsimp only
  have h := positiveB (x := (S+P)/2) (v := (P-S)/2)
    (by linarith only [hS,hP]) (by linarith only [hP]) (by linarith only [hS])
  have hm := goal_expand (close hS hP hb hb' rfl rfl
    (by norm_num [k]) (by norm_num [k]) h y)
  rw [show 1-4*((79 / 2000):ℝ)*k=(1603 / 5000) by norm_num [k]] at hm
  exact hm

end Arbor.LowScalar
end
end

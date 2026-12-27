import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Potential
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Book
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Mixed
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Kernel

section
noncomputable section
namespace Arbor.PairPay

def q : ℝ := 49/120
def theta : ℝ := 33/20
def keep : ℝ := 7/25
def beta : ℝ := 245/1000
def coef : ℝ := 1287/10000
def peak : ℝ := 54318/100000
def margin (z : ℝ) := max (1/40 - 3*z/40) (347/80000)

def cut (B x : ℝ) := 1/2 * |B-x| + 3/2 * max 0 (x/2-B)

def ipen (K B x : ℝ) := ((6/5)*K-keep)*(B-x)^2 + cut B x

def payI (P L c : ℝ) (B : ℝ) := P*B^2 + L*|B| + c

def upperT (t : ℝ) := max 1 |t|

theorem T_le {t t₀ : ℝ} (h0 : 0 ≤ t₀) (h1 : t₀ ≤ 1) :
    upperT t - 1 ≤ |t - t₀| := by
  unfold upperT
  rw [sub_le_iff_le_add]
  refine max_le (by linarith only [abs_nonneg (t-t₀)]) ?_
  rw [abs_le]
  constructor <;> linarith only [le_abs_self (t-t₀),neg_le_abs (t-t₀),h0,h1]

theorem T_pay {t f : ℝ} (h0 : 0 ≤ t - f) (h1 : t - f ≤ 1) :
    (17/20) * (upperT t - 1)^2 ≤ 9/20 * (t-1)^2 + 2/5 * f^2 := by
  have h : 0 ≤ upperT t-1 := sub_nonneg.mpr (le_max_left _ _)
  have ha := pow_le_pow_left₀ h (T_le (t := t) (t₀ := 1) zero_le_one le_rfl) 2
  have hb := pow_le_pow_left₀ h (T_le h0 h1) 2
  rw [sq_abs] at ha hb
  rw [sub_sub_cancel] at hb
  linarith only [ha,hb]

theorem T_order {t e : ℝ} (he : |e| = 1) :
    |e*t| ≤ upperT t := by
  rw [abs_mul,he,one_mul]
  exact le_max_right _ _

theorem I_max {a b c k P L C : ℝ} (hc : 0 < 17/20-c)
    (hp : a + b^2/(17/20-c) ≤ P) (hl : k*b/(17/20-c) ≤ L)
    (hC : k^2/(4*(17/20-c))-17/20 ≤ C) (B T : ℝ) :
    a*B^2+2*b*|B| * T+c*T^2-(17/20)*(T-1)^2+(k-17/10)*T ≤ payI P L C B := by
  have he : a*B^2+2*b*|B| * T+c*T^2-(17/20)*(T-1)^2+(k-17/10)*T ≤
      (a + b^2/(17/20-c))*B^2+(k*b/(17/20-c))*|B|+
      (k^2/(4*(17/20-c))-17/20) := by
    have heq : (a + b^2/(17/20-c))*B^2+(k*b/(17/20-c))*|B|+
        (k^2/(4*(17/20-c))-17/20) -
          (a*B^2+2*b*|B| * T+c*T^2-(17/20)*(T-1)^2+(k-17/10)*T) =
        (2*(17/20-c)*T - 2*b*|B| - k)^2/(4*(17/20-c)) := by
      set D := 17/20 - c with hd
      have hD : 0 < D := hc
      rw [show c = 17/20 - D by linarith only [hd]]
      field_simp
      rw [← sq_abs B]
      ring
    apply sub_nonneg.mp
    rw [heq]
    positivity
  unfold payI
  exact he.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hp (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hl (abs_nonneg _))) hC)

theorem I_pos {P L K B x : ℝ} (hP : P ≤ 21/25) (hL : L ≤ 9/20)
    (hP0 : 0 ≤ P) (hK : P ≤ 6/5*K-keep) (hx : 0 ≤ x) (hxq : x ≤ q) (hB : 0 ≤ B) :
    P*B^2 + L*|B| - theta*B + 151/200*x ≤ ipen K B x := by
  unfold theta ipen cut
  rw [abs_of_nonneg hB]
  unfold q at hxq
  have hb := mul_le_mul_of_nonneg_right hL hB
  have hc := mul_le_mul_of_nonneg_right hK (sq_nonneg (B-x))
  have hp := le_max_left (0:ℝ) (x/2-B)
  have ha := le_max_right (0:ℝ) (x/2-B)
  have hd := neg_le_abs (B-x)
  by_cases h : x/2 ≤ B
  · have he : P*x ≤ 21/25*(49/120) :=
      mul_le_mul hP hxq hx (by norm_num)
    have hh := mul_le_mul_of_nonneg_right he (show 0 ≤ 2*B-x by linarith only [h])
    linarith only [hh,hb,hc,hp,hd,hB,hx]
  have he := mul_le_mul hP (show B ≤ 49/240 by linarith only [h,hxq]) hB (by norm_num)
  have hh := mul_le_mul_of_nonneg_right he hB
  linarith only [hh,hb,hc,ha,hd,hB,hx,h,mul_nonneg hP0 (sq_nonneg (B-x))]

theorem I_neg {P L K B x E : ℝ} (hP : 0 ≤ P)
    (hK : 0 < 6/5*K-keep-P) (hx : 0 ≤ x) (hB : B ≤ 0)
    (hl : (max (L-7/20) 0)^2 ≤ 4*(6/5*K-keep-P)*E) :
    P*B^2 + L*|B| - theta*B + 151/200*x ≤ ipen K B x + E := by
  have hh := mul_le_mul_of_nonneg_right (le_max_left (L-7/20) (0:ℝ)) (neg_nonneg.mpr hB)
  have hm := sq_nonneg (max (L-7/20) 0 + 2*(6/5*K-keep-P)*B)
  have hb : (L-7/20)*(-B) ≤ (6/5*K-keep-P)*B^2+E := by
    refine hh.trans ?_
    apply le_of_mul_le_mul_left _ hK
    linarith only [hl,hm]
  have hs : B^2 ≤ (B-x)^2 := by
    linarith only [sq_nonneg x,mul_nonpos_of_nonpos_of_nonneg hB hx]
  have hp := mul_le_mul_of_nonneg_left hs (show 0 ≤ 6/5*K-keep by linarith only [hP,hK])
  unfold theta ipen cut
  rw [abs_of_nonpos hB]
  linarith only [hp,hb,hx,neg_le_abs (B-x),le_max_right (0:ℝ) (x/2-B)]

theorem I_done {P L K x E C : ℝ} (hP : P ≤ 21/25) (hL : L ≤ 9/20)
    (hP0 : 0 ≤ P) (hK : 0 < 6/5*K-keep-P)
    (hx : 0 ≤ x) (hxq : x ≤ q) (hE : 0 ≤ E)
    (hl : (max (L-7/20) 0)^2 ≤ 4*(6/5*K-keep-P)*E) (B : ℝ) :
    payI P L C B - theta*B + 151/200*x ≤ ipen K B x + C + E := by
  unfold payI
  rcases le_total 0 B with h|h
  · linarith only [I_pos hP hL hP0 (sub_pos.mp hK).le hx hxq h,hE]
  linarith only [I_neg hP0 hK hx h hl]

end Arbor.PairPay
end
end

section
noncomputable section
namespace Arbor.PairPay

def va (z : ℝ) := 1/24 + peak/4 + 1487772/1000000*z
def vb (z : ℝ) := 1/24 + 393822/1000000*z
def vc (z : ℝ) := 1/24 + 104247/1000000*z

def vi (z B x T : ℝ) :=
  va z*B^2+2*vb z*|B| * T+vc z*T^2-17/20*(T-1)^2 - theta*B + 151/200*x + coef

def ceiling (z K c : ℝ) : Prop :=
  ∀ B x T : ℝ, 0 ≤ x → x ≤ q → vi z B x T ≤ ipen K B x + c

private theorem corner {z K c P L Q E : ℝ}
    (hc : 0 < 17/20-vc z)
    (hp : va z + vb z^2/(17/20-vc z) ≤ P)
    (hl : 17/10*vb z/(17/20-vc z) ≤ L)
    (hc' : (17/10)^2/(4*(17/20-vc z))-17/20 ≤ Q)
    (hP : P ≤ 21/25) (hL : L ≤ 9/20) (hP0 : 0 ≤ P)
    (hK : 0 < 6/5*K-keep-P) (hE : 0 ≤ E)
    (hD : (max (L-7/20) 0)^2 ≤ 4*(6/5*K-keep-P)*E)
    (hb : Q + E + coef ≤ c) : ceiling z K c := by
  intro B x T hx hxq
  have hi := I_done (C := Q) hP hL hP0 hK hx hxq hE hD B
  have hm := I_max (k := 17/10) hc hp hl hc' B T
  unfold vi
  linarith only [hi,hm,hb]

def p₀ : ℝ := 551/2000
def p₁ : ℝ := 3171/10000
def k₀ : ℝ := 9294/10000
def k₁ (z : ℝ) := k₀ + 39/10*(z-p₁)
def b₀ (z : ℝ) := 211/1000 - (1/40-3*z/40)
def b₁ (z : ℝ) := 181/400 - (1-z)/3 - 347/80000

private theorem end_zero : ceiling 0 k₀ (b₀ 0) := by
  apply corner (P := 18/100) (L := 9/100) (Q := 44/1000) (E := 0)
    <;> norm_num [va,vb,vc,peak,coef,keep,k₀,b₀,max_def]

private theorem end_first : ceiling p₀ k₀ (b₀ p₀) := by
  apply corner (P := 62/100) (L := 33/100) (Q := 77/1000) (E := 0)
    <;> norm_num [va,vb,vc,peak,coef,keep,p₀,k₀,b₀,max_def]

private theorem end_second : ceiling p₁ k₀ (b₁ p₁) := by
  apply corner (P := 69/100) (L := 37/100) (Q := 82/1000) (E := 1/1000)
    <;> norm_num [va,vb,vc,peak,coef,keep,p₁,k₀,b₁,max_def]

private theorem end_last : ceiling q (k₁ q) (b₁ q) := by
  apply corner (P := 84/100) (L := 45/100) (Q := 94/1000) (E := 6/1000)
    <;> norm_num [va,vb,vc,peak,coef,keep,p₁,k₀,k₁,b₁,q,max_def]

private theorem chord {a b K₁ K₂ c₁ c₂ z K c : ℝ}
    (h : a < b) (hz : a ≤ z) (hb : z ≤ b)
    (ha : ceiling a K₁ c₁) (hH : ceiling b K₂ c₂)
    (hk : (b-z)*K₁ + (z-a)*K₂ = (b-a)*K)
    (hc : (b-z)*c₁ + (z-a)*c₂ = (b-a)*c) : ceiling z K c := by
  intro B x T hx hxq
  have h1 := mul_le_mul_of_nonneg_left (ha B x T hx hxq) (sub_nonneg.mpr hb)
  have h2 := mul_le_mul_of_nonneg_left (hH B x T hx hxq) (sub_nonneg.mpr hz)
  have h3 := congrArg (fun r : ℝ => r * (B-x)^2) hk
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  unfold vi va vb vc ipen at h1 h2 ⊢
  linarith only [h1,h2,h3,hc]

private theorem ceiling.ge {a K c z e : ℝ} (ha : ceiling a K c)
    (hz : K ≤ z) (he : c ≤ e) : ceiling a z e := by
  intro B x T hx hxq
  refine (ha B x T hx hxq).trans (add_le_add ?_ he)
  unfold ipen
  linarith only [mul_le_mul_of_nonneg_right hz (sq_nonneg (B-x))]

private theorem c_tilt {z : ℝ} (h : p₀ ≤ z) : b₁ z ≤ Fund.C z - margin z := by
  have h1 : ¬ z < 1/10 := by unfold p₀ at h; linarith only [h]
  have h2 : ¬ z < 1/5 := by unfold p₀ at h; linarith only [h]
  have hm : 1/40 - 3*z/40 ≤ 347/80000 := by unfold p₀ at h; linarith only [h]
  have hr : BridgeLemmas.rho0 z ≤ (1-z)/3 := (min_le_right _ _).trans (min_le_right _ _)
  unfold b₁ Fund.C BridgeLemmas.SLeaf BridgeLemmas.muStar margin
  rw [ite_eq_right h1, ite_eq_right h2, max_eq_right hm]
  linarith only [hr, Fund.T_lower z]

theorem v_chords {z : ℝ} (hz : 0 < z) (hzq : z ≤ q) :
    ceiling z (Fund.K z) (Fund.C z-margin z) := by
  rcases le_total z p₀ with h|h
  · have hm : 347/80000 ≤ 1/40 - 3*z/40 := by unfold p₀ at h; linarith only [h]
    have hc : b₀ z ≤ Fund.C z - margin z := by
      rw [margin,max_eq_left hm,b₀]
      linarith only [Fund.C_lower hz.le]
    apply ceiling.ge _ (show k₀ ≤ Fund.K z from Fund.K_lower hz) hc
    exact chord (by norm_num [p₀]) hz.le h end_zero end_first (by ring) (by unfold b₀; ring)
  have hc := c_tilt h
  rcases le_total z p₁ with hn|hn
  · apply ceiling.ge _ (show k₀ ≤ Fund.K z from Fund.K_lower hz) hc
    have h0 : ceiling p₀ k₀ (b₁ p₀) := by
      rw [show b₁ p₀ = b₀ p₀ by norm_num [p₀,b₀,b₁]]
      exact end_first
    exact chord (by norm_num [p₀,p₁]) h hn h0 end_second (by ring) (by unfold b₁; ring)
  have hk : k₁ z ≤ Fund.K z := by
    apply le_trans _ (Fund.K_bridge hz)
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    unfold k₁ k₀ p₁
    linarith only [le_max_right (0:ℝ) (z-3171/10000)]
  apply ceiling.ge _ hk hc
  exact chord (by norm_num [p₁,q]) hn hzq end_second end_last
    (by unfold k₁; ring) (by unfold b₁; ring)

end Arbor.PairPay
end
end

section
noncomputable section
namespace Arbor.PairPay

theorem cross {B t s : ℝ} (he : |s|=1) : B*(s*t) ≤ |B| * upperT t :=
  (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (T_order he) (abs_nonneg _))

theorem cross_sq {t s : ℝ} (he : |s|=1) : (s*t)^2 ≤ (upperT t)^2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (T_order (t := t) he) 2

def imagV (z B x T f s ξ : ℝ) :=
  (B+s*T)^2/24 + coef*z*(17/5*B+9/10*s*T)^2 + ξ*(B^2/4) - theta*B +
  151/200*x + coef - 9/20*(T-1)^2 - 2/5*f^2

theorem v_imag {z B x T f s ξ : ℝ} (hz : 0 < z) (hzq : z ≤ q)
    (hx : 0 ≤ x) (hxq : x ≤ q) (hs : |s|=1) (hf0 : 0 ≤ T-f) (hf1 : T-f ≤ 1)
    (hξ : ξ ≤ peak) :
    imagV z B x T f s ξ ≤ ipen (Fund.K z) B x + (Fund.C z - margin z) := by
  apply le_trans _ (v_chords hz hzq B x (upperT T) hx hxq)
  have h1 : (B+s*T)^2 ≤ B^2 + 2*|B| * upperT T + upperT T ^ 2 := by
    linarith only [cross (B := B) (t := T) hs,cross_sq (t := T) hs]
  have h2 : (17/5*B+9/10*s*T)^2 ≤
      (17/5)^2*B^2 + (2*(17/5)*(9/10))*|B| * upperT T + (9/10)^2 * (upperT T)^2 := by
    linarith only [cross (B := B) (t := T) hs,cross_sq (t := T) hs]
  have h3 := mul_le_mul_of_nonneg_left h2 hz.le
  have h4 := mul_le_mul_of_nonneg_right hξ (sq_nonneg B)
  unfold imagV vi va vb vc coef
  linarith only [h1,h3,h4,T_pay hf0 hf1]

def ui (z B x T w : ℝ) :=
  (23/20*z+1/24)*B^2 + (2/24)*|B| * T + (1/24)*T^2 - 17/20*(T-1)^2 +
    w*(57915/100000*T-21879/10000*B) + 151/200*x

def imagU (z B x T f s w : ℝ) :=
  (B+s*T)^2/24 + 23/20*z*B^2 - 5*coef*w*(17/5*B+9/10*s*T) +
  151/200*x - 9/20*(T-1)^2 - 2/5*f^2

theorem ui_relax {z B x T f s w : ℝ} (hs : |s|=1) (hf0 : 0 ≤ T-f) (hf1 : T-f ≤ 1)
    (hw : 0 ≤ w) : imagU z B x T f s w ≤ ui z B x (upperT T) w := by
  have h1 := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (T_order (t := T) hs)) hw
  unfold imagU ui coef
  linarith only [cross (B := B) (t := T) hs,cross_sq (t := T) hs,T_pay hf0 hf1,h1]

theorem ui_zero {z B x T K : ℝ} (hzq : z ≤ q) (hx : 0 ≤ x) (hxq : x ≤ q)
    (hK : k₀ ≤ K) : ui z B x T 0 ≤ ipen K B x + 21/25 := by
  have hh := I_max (a := 23/20*q+1/24) (b := 1/24) (c := 1/24) (k := 17/10)
    (P := 13/25) (L := 3/25) (C := 1/20) (by norm_num)
    (by norm_num [q]) (by norm_num) (by norm_num) B T
  have hs : B^2 ≤ 8/5*(B-x)^2 + 8/3*x^2 := by linarith only [sq_nonneg (3*B-8*x)]
  have hb : |B| ≤ |B-x| + x := by
    simpa only [sub_add_cancel, abs_of_nonneg hx] using abs_add_le (B-x) x
  have hc := mul_le_mul_of_nonneg_right hK (sq_nonneg (B-x))
  have ht := mul_le_mul_of_nonneg_right hzq (sq_nonneg B)
  have hx2 := pow_le_pow_left₀ hx hxq 2
  unfold ui ipen cut keep
  unfold payI at hh
  unfold q at hxq hx2 hh ht
  unfold k₀ at hc
  linarith only [hh,hb,hc,hs,hxq,hx2,ht,le_max_left (0:ℝ) (x/2-B),
    abs_nonneg (B-x),sq_nonneg (B-x)]

theorem ui_one {z B x T K : ℝ} (hzq : z ≤ q) (hx : 0 ≤ x) (hxq : x ≤ q)
    (hK : k₀ ≤ K) : ui z B x T 1 ≤ ipen K B x + 21/25 := by
  have hh := I_max (a := 23/20*q+1/24) (b := 1/24) (c := 1/24)
    (k := 17/10+57915/100000) (P := 13/25) (L := 3/25) (C := 19/25)
    (by norm_num) (by norm_num [q]) (by norm_num) (by norm_num) B T
  have ht := mul_le_mul_of_nonneg_right hzq (sq_nonneg B)
  unfold ui
  unfold payI at hh
  have hp : 0 < 6/5*K-keep-13/25 := by unfold k₀ at hK; unfold keep; linarith
  rcases le_total 0 B with h|h
  · have hb := I_pos (P := 13/25) (L := 0) (by norm_num) (by norm_num)
      (by norm_num) (sub_pos.mp hp).le hx hxq h
    rw [abs_of_nonneg h] at hh ⊢
    unfold theta at hb
    linarith only [ht,hh,hb,h]
  · have hl : (max ((33:ℝ)/50-7/20) 0)^2 ≤ 4*(6/5*K-keep-13/25)*(2/25) := by
      norm_num [max_def,keep]
      unfold k₀ at hK
      linarith only [hK]
    have hb := I_neg (P := 13/25) (L := 33/50) (by norm_num) hp hx h hl
    rw [abs_of_nonpos h] at hh hb ⊢
    unfold theta at hb
    linarith only [ht,hh,hb,h]

theorem u_imag {z B x T f s w : ℝ} (hz : 0 < z) (hzq : z ≤ q)
    (hx : 0 ≤ x) (hxq : x ≤ q) (hs : |s|=1) (hf0 : 0 ≤ T-f) (hf1 : T-f ≤ 1)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    imagU z B x T f s w ≤ ipen (Fund.K z) B x + 21/25 := by
  refine (ui_relax hs hf0 hf1 hw).trans ?_
  have h0 := mul_le_mul_of_nonneg_left
    (ui_zero (B := B) (T := upperT T) hzq hx hxq (Fund.K_lower hz)) (sub_nonneg.mpr hw1)
  have h1 := mul_le_mul_of_nonneg_left
    (ui_one (B := B) (T := upperT T) hzq hx hxq (Fund.K_lower hz)) hw
  unfold ui at *
  linarith only [h0,h1]

end Arbor.PairPay
end
end

section
noncomputable section
namespace Arbor.PairPay

def A (z : ℝ) := 1487772/1000000*z^2 + (1/24 + (13/20)*peak)*z
def H (z : ℝ) := z/24 + 104247/1000000*z^2
def b (z : ℝ) := 1/12 + 787644/1000000*z
def J (z ν : ℝ) := 23166/100000*z + ν
def L1 (z X : ℝ) := 87516/100000 + b z * X
def cutCost (ξ : ℝ) := 9/40 + 21/500*ξ
def omega : ℝ := 7/50*peak
def h (z : ℝ) := 1-z/q
def d₀ (z : ℝ) := 2116/10000*z
def d₁ (z : ℝ) := d₀ p₁ - 73/100*(z-p₁)
def d (z : ℝ) := if z ≤ p₁ then d₀ z else d₁ z
def remain (z : ℝ) := A z - d z
def L (z X D Q : ℝ) := z*L1 z X - 2*remain z*D - 2*d z*Q

def lin (z X D Q ν : ℝ) := L z X D Q + 2*H z*X + J z ν - b z*z*Q

def intercept (z X D Q ν ξ : ℝ) :=
  (H z*X + J z ν - 3/10 - cutCost ξ)*X - (cutCost ξ + z*L1 z X)*Q +
    A z*Q^2 - remain z*(D-Q)^2

def err (z a E U : ℝ) := a*(E-U)^2 + b z*z*E*(E-U) + H z*E^2

def pen (z E U : ℝ) := keep*(E^2+U^2)+2*Fund.c z*z*(|E|+|U|)+beta*max 0 E

def realCost (z E U F : ℝ) := 20/9*Fund.K z*F^2 + pen z E U

def realV (z R B X Y ξ ν : ℝ) :=
  (R+z*B)^2/(24*z) + coef*((1+17/5*R+9/10*z*B)^2-1) +
   ξ*(13/20*R^2/z) + ν*B - cutCost ξ * Y - 3/10 * X

def realU (z R B X Y : ℝ) :=
  (R+z*B)^2/(24*z) + 23/20*(2*R+R^2) - 99/200*Y - 3/10*X

structure Domain (z X Y D : ℝ) : Prop where
  hz : 0 < z
  hq : z ≤ q
  hX : 0 ≤ X
  hx : X ≤ 1
  hY : 0 ≤ Y
  hy : Y ≤ 1
  hD : 0 ≤ D
  hd : D ≤ 1
  hgap : X - Y ≤ h z
  hleft : Y < X → 1-2*z ≤ X

structure Params (ξ ν : ℝ) : Prop where
  hξ : 0 ≤ ξ
  hb : ξ ≤ peak
  hν : 0 ≤ ν
  hd : ν ≤ 7/50 * ξ

variable {z X Y D E U F R Q ξ ν : ℝ}

theorem q_pos : 0 < q := by norm_num [q]
theorem q_half : q < 1/2 := by norm_num [q]

theorem hz0 (hz : z ≤ q) : 0 ≤ h z := by
  unfold h
  exact sub_nonneg.mpr ((div_le_one q_pos).mpr hz)

theorem b_pos (hz : 0 < z) : 0 < b z := by unfold b; positivity

theorem H_pos (hz : 0 < z) : 0 < H z := by unfold H; positivity

theorem d_nonneg (hz : 0 < z) (hq : z ≤ q) : 0 ≤ d z := by
  unfold d
  split
  · unfold d₀
    positivity
  unfold d₁ d₀ p₁
  unfold q at hq
  linarith only [hq]

theorem d_le (z : ℝ) : d z ≤ d₀ z := by
  unfold d
  split
  · exact le_rfl
  next h =>
    unfold d₁ d₀
    linarith only [h]

theorem remain_nonneg (hz : 0 < z) : 0 ≤ remain z := by
  have hh := d_le z
  unfold d₀ at hh
  unfold remain A peak
  linarith only [hh,hz,sq_nonneg z]

theorem remain_ub (hz : 0 < z) :
    remain z ≤ 20/9*Fund.K z*z^2 := by
  unfold remain d
  split
  next h =>
    have hm := mul_le_mul_of_nonneg_right (Fund.K_left z) (sq_nonneg z)
    have hh : (2/3+1/(12*z))*z^2 = 2/3*z^2+z/12 := by field_simp
    rw [hh] at hm
    unfold A peak d₀
    unfold p₁ at h
    linarith only [hm,hz,mul_le_mul_of_nonneg_right h hz.le]
  next h =>
    have hk : k₁ z ≤ Fund.K z := by
      apply le_trans _ (Fund.K_bridge hz)
      apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
      unfold k₁ k₀ p₁
      linarith only [le_max_right (0:ℝ) (z-3171/10000)]
    have hm := mul_le_mul_of_nonneg_right hk (sq_nonneg z)
    have hp := sub_nonneg.mpr (lt_of_not_ge h).le
    have h2 := sq_nonneg (z-p₁)
    have h3 := mul_nonneg h2 hp
    unfold A peak d₁ d₀ k₁ k₀ p₁ at *
    linarith only [hm,hp,h2,h3]

theorem real_expand (hz : 0 < z) (hQ : Q = Y-X) (hR : R = z*(E-U-Q))
    (hF : F = R + z*D) (hξ : ξ ≤ peak) :
    realV z R (X+E) X Y ξ ν - 20/9*Fund.K z*F^2 ≤
    err z (d z) E U - L z X D Q*U + lin z X D Q ν * E + intercept z X D Q ν ξ := by
  have hr : R^2/z = z*(E-U-Q)^2 := by rw [hR]; field_simp
  have hy : Y = Q+X := by linarith only [hQ]
  have hm : (R+z*(X+E))^2/(24*z) = z/24*(E-U-Q+(X+E))^2 := by
    rw [hR]; field_simp
  have hk : 20/9*Fund.K z*F^2 = 20/9*Fund.K z*z^2 * (E-U-Q+D)^2 := by
    rw [hF,hR]; ring
  have hu := mul_le_mul_of_nonneg_right (remain_ub hz) (sq_nonneg (E-U-Q+D))
  have hα := mul_le_mul_of_nonneg_right hξ (mul_nonneg hz.le (sq_nonneg (E-U-Q)))
  unfold realV
  rw [show 13/20*R^2/z = 13/20*(R^2/z) by ring,hr,hm,hk,hR,hy]
  unfold err lin L intercept L1 J b H remain A coef at *
  linarith only [hu,hα]

end Arbor.PairPay
end
end

section
noncomputable section
namespace Arbor.PairPay

def reserve (a E U : ℝ) := 1/125*E^2 + a*U^2
def residual (z a t : ℝ) : Prop :=
  ∀ E U, err z t E U + reserve a E U ≤ keep*(E^2+U^2)

private theorem posdef {u v t : ℝ} (hu : 0 < u) (hD : t^2 ≤ 4*u*v) (E U : ℝ) :
    0 ≤ u*E^2 + t*E*U + v*U^2 := by
  apply nonneg_of_mul_nonneg_left _ hu
  linarith only [mul_le_mul_of_nonneg_right hD (sq_nonneg U),sq_nonneg (2*u*E+t*U)]

private theorem good {z a t : ℝ}
    (hu : 0 < keep - 1/125 - t - b z * z - H z)
    (hD : (2*t + b z*z)^2 ≤
      4*(keep-1/125-t-b z*z-H z)*(keep-a-t)) : residual z a t := by
  intro E U
  unfold err reserve
  linarith only [posdef hu hD E U]

theorem res₁ : residual (1/4) (33/200) (d₀ (1/4)) := by
  apply good <;> norm_num [keep,b,H,d₀]

theorem res₂ : residual (7/25) (3/25) (d₀ (7/25)) := by
  apply good <;> norm_num [keep,b,H,d₀]

theorem res₃ : residual p₁ (1/50) (d₀ p₁) := by
  apply good <;> norm_num [keep,b,H,d₀,p₁]

theorem res₄ : residual q (1/50) (d₁ q) := by
  apply good <;> norm_num [keep,b,H,d₁,d₀,p₁,q]

variable {z q' a E U : ℝ}

theorem err_abs (hz : 0 < z) (hq : z ≤ q) (E U : ℝ) :
    err z (d z) E U ≤ err z (d z) |E| (-|U|) := by
  have ht : |E-U| ≤ |E| - -|U| := by
    rw [sub_neg_eq_add]; exact abs_sub _ _
  have h1 := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at h1
  have hn : E*(E-U) ≤ |E| * (|E|- -|U|) := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left hn (mul_nonneg (b_pos hz).le hz.le)
  unfold err
  rw [sq_abs]
  linarith only [h2,mul_le_mul_of_nonneg_left h1 (d_nonneg hz hq)]

theorem residual_left (hz : 0 < z) (hq : z ≤ q) (hu : z ≤ q')
    (hr : residual q' a (d₀ q')) : residual z a (d z) := by
  intro E U
  have h₀ := err_abs hz hq E U
  have h₁ := hr |E| (-|U|)
  unfold reserve at *
  rw [sq_abs,neg_sq,sq_abs] at h₁
  have hu' := pow_le_pow_left₀ hz.le hu 2
  have hd : d z ≤ d₀ q' := by
    refine (d_le z).trans ?_
    unfold d₀
    linarith only [hu]
  have he : H z ≤ H q' := by unfold H; linarith only [hu,hu']
  have hb : b z*z ≤ b q'*q' := by unfold b; linarith only [hu,hu']
  have h₂ := mul_le_mul_of_nonneg_right hd (sq_nonneg (|E|- -|U|))
  have h₃ := mul_le_mul_of_nonneg_right he (sq_nonneg |E|)
  have h₄ := mul_le_mul_of_nonneg_right hb
    (show 0 ≤ |E| * (|E|- -|U|) by rw [sub_neg_eq_add]; positivity)
  unfold err at *
  linarith only [h₀,h₁,h₂,h₃,h₄]

theorem residual_right (hz : p₁ ≤ z) (hq : z ≤ q) : residual z (1/50) (d₁ z) := by
  have hp : p₁ < q := by norm_num [p₁,q]
  intro E U
  have hn : 0 < z := lt_of_lt_of_le (by norm_num [p₁]) hz
  have hm : d z = d₁ z := by
    rcases hz.eq_or_lt with h|h
    · rw [← h,d,ite_eq_left (le_refl _),d₁];ring
    · exact ite_eq_right h.not_ge
  have h₀ := err_abs hn hq E U
  have h₃ := mul_le_mul_of_nonneg_left (res₃ |E| (-|U|)) (sub_nonneg.mpr hq)
  have h₄ := mul_le_mul_of_nonneg_left (res₄ |E| (-|U|)) (sub_nonneg.mpr hz)
  have h₅ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hq))
    (sub_nonneg.mpr hp.le)
  have h₆ := mul_nonneg h₅
    (show 0 ≤ |E| * (|E|- -|U|) by rw [sub_neg_eq_add]; positivity)
  have h₇ := mul_nonneg h₅ (sq_nonneg |E|)
  rw [hm] at h₀
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
  have h₈ := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hp.le)
  unfold reserve at *
  simp only [neg_sq,sq_abs] at h₃ h₄
  unfold err b H at h₃ h₄ h₈ ⊢
  unfold d₁ at h₄ h₈ ⊢
  linarith only [h₃,h₄,h₆,h₇,h₈]

theorem residual_all (hz : 0 < z) (hq : z ≤ q) : residual z (1/50) (d z) := by
  rcases le_or_gt z p₁ with h|h
  · exact residual_left hz hq h res₃
  rw [d,ite_eq_right h.not_ge]
  exact residual_right h.le hq

end Arbor.PairPay
end
end

section
noncomputable section
namespace Arbor.PairPay

def capI (z X w : ℝ) :=
  (H z*X + J z omega - 3/10 - cutCost peak)*X + (cutCost peak+z*L1 z X)*w + d₀ z*w^2
def gapU (z X w : ℝ) := z*(L1 z X - 2*Fund.c z) + 2*d₀ z*w
def gapE (z X w : ℝ) := gapU z X w + 2*H z*X + J z omega + b z*z*w - beta
def value (z X w E U : ℝ) :=
  capI z X w + gapU z X w * max 0 (-U) + gapE z X w * max 0 E

def Wins (z X w : ℝ) : Prop :=
  ∀ E U : ℝ, value z X w E U + err z (d z) E U ≤ margin z + keep*(E^2+U^2)

variable {z X Y D Q ξ ν w E U : ℝ}

theorem beta_nonneg : 0 ≤ beta := by norm_num [beta]

theorem neg_part {a b f : ℝ} (h1 : -a ≤ b) (h2 : a ≤ b+f) (x : ℝ) :
    -a*x ≤ b*|x| + f*max 0 (-x) := by
  rcases le_total x 0 with hc|hc
  · rw [max_eq_right (neg_nonneg.mpr hc),abs_of_nonpos hc]
    linarith only [mul_le_mul_of_nonneg_right h2 (neg_nonneg.mpr hc)]
  · rw [max_eq_left (neg_nonpos.mpr hc),abs_of_nonneg hc]
    linarith only [mul_le_mul_of_nonneg_right h1 hc]

theorem pos_part {a b f : ℝ} (h1 : -a ≤ b) (h2 : a ≤ b+f+beta) (x : ℝ) :
    a*x ≤ b*|x| + f*max 0 x + beta*max 0 x := by
  rcases le_total x 0 with hc|hc
  · rw [max_eq_left hc,abs_of_nonpos hc]
    linarith only [mul_le_mul_of_nonneg_right h1 (neg_nonneg.mpr hc)]
  · rw [max_eq_right hc,abs_of_nonneg hc]
    linarith only [mul_le_mul_of_nonneg_right h2 hc]

theorem lin_lower (hd : Domain z X Y D) (hp : Params ξ ν) (hQ : Q = Y-X) :
    -L z X D Q ≤ 2*Fund.c z*z ∧ -lin z X D Q ν ≤ 2*Fund.c z*z := by
  have h0 := hd.hz
  have h1 := hd.hq
  have h2 : Q ≤ 1 := by linarith only [hQ,hd.hX,hd.hy]
  have h3 := mul_le_mul_of_nonneg_left hd.hd (remain_nonneg h0)
  have h4 := mul_le_mul_of_nonneg_left h2 (d_nonneg h0 h1)
  have h5 := mul_nonneg (mul_nonneg (b_pos h0).le h0.le) hd.hX
  have h6 : -L z X D Q ≤ 2*A z - 87516/100000*z := by
    unfold L L1
    unfold remain at h3 ⊢
    linarith only [h3,h4,h5]
  have h7 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (b_pos h0).le h0.le)
  have h8 := mul_nonneg (H_pos h0).le hd.hX
  have h9 := mul_le_mul_of_nonneg_left h1 h0.le
  unfold q at h9
  unfold lin J Fund.c
  unfold A peak at h6
  unfold b at h7 ⊢
  constructor <;> linarith only [h0,h6,h7,h8,h9,hp.hν,sq_nonneg z]

theorem lin_upper (hd : Domain z X Y D) (hp : Params ξ ν) (hw : 0 ≤ w) (hQ : -w ≤ Q) :
    L z X D Q ≤ 2*Fund.c z*z + gapU z X w ∧
    lin z X D Q ν ≤ 2*Fund.c z*z + gapE z X w + beta := by
  have h0 := hd.hz
  have h1 := mul_le_mul_of_nonneg_left hQ (d_nonneg h0 hd.hq)
  have h2 := mul_le_mul_of_nonneg_right (d_le z) hw
  have h3 := mul_nonneg (remain_nonneg h0) hd.hD
  have h4 := mul_le_mul_of_nonneg_left hQ (mul_nonneg (b_pos h0).le h0.le)
  have h5 : ν ≤ omega := by unfold omega;linarith only [hp.hd,hp.hb]
  unfold lin L gapE gapU J
  constructor <;> linarith only [h1,h2,h3,h4,h5]

theorem lin_pay (hd : Domain z X Y D) (hp : Params ξ ν) (hw : 0 ≤ w)
    (hy : Q = Y-X) (hQ : -w ≤ Q) (E U : ℝ) :
    -L z X D Q*U+lin z X D Q ν*E ≤
    2*Fund.c z*z*(|E|+|U|)+beta*max 0 E+gapU z X w*max 0 (-U)+gapE z X w*max 0 E := by
  obtain ⟨h1,h2⟩ := lin_lower hd hp hy
  obtain ⟨h3,h4⟩ := lin_upper hd hp hw hQ
  linarith only [neg_part h1 h3 U,pos_part h2 h4 E]

theorem intercept_cost (hp : Params ξ ν) (hx : 0 ≤ X) (hw : 0 ≤ w) :
    (H z*X+J z ν-3/10-cutCost ξ)*X + (cutCost ξ+z*L1 z X)*w ≤
    (H z*X+J z omega-3/10-cutCost peak)*X + (cutCost peak+z*L1 z X)*w := by
  have h1 := mul_le_mul_of_nonneg_right hp.hd hx
  have h2 := mul_le_mul_of_nonneg_right hp.hb hx
  have h3 := mul_le_mul_of_nonneg_right hp.hb hw
  unfold J cutCost omega
  linarith only [h1,h2,h3]

theorem A_bound (hz : 0 < z) (hq : z ≤ q) : A z ≤ 9/40+87516/100000*z := by
  have hu := mul_le_mul_of_nonneg_left hq hz.le
  unfold q at hu hq
  unfold A peak
  linarith only [hu,hq]

theorem intercept_pos (hd : Domain z X Y D) (hp : Params ξ ν) (hy : Q = Y-X) (hQ : 0 ≤ Q) :
    intercept z X D Q ν ξ ≤ capI z X 0 := by
  have h0 := hd.hz
  have h1 : Q ≤ 1 := by linarith only [hy,hd.hy,hd.hX]
  have h2 : A z ≤ cutCost ξ + z*L1 z X := by
    have h3 := mul_nonneg (mul_nonneg (b_pos h0).le h0.le) hd.hX
    unfold cutCost L1
    linarith only [A_bound h0 hd.hq,h3,hp.hξ]
  have h3 : 0 ≤ A z := by unfold A peak; positivity
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hQ) h3
  have h5 := mul_le_mul_of_nonneg_right h2 hQ
  have h6 := mul_nonneg (remain_nonneg h0) (sq_nonneg (D-Q))
  unfold intercept capI
  linarith only [h4,h5,h6,intercept_cost (z := z) hp hd.hX (le_refl 0)]

theorem intercept_neg (hd : Domain z X Y D) (hp : Params ξ ν) (hy : Q = Y-X) (hQ : Q ≤ 0) :
    intercept z X D Q ν ξ ≤ capI z X (h z) := by
  have h0 := hd.hz
  have h1 : -Q ≤ h z := by linarith only [hy,hd.hgap]
  have h2 : 0 ≤ cutCost ξ+z*L1 z X := by
    have hb := b_pos h0
    have hi := hp.hξ
    have hx := hd.hX
    unfold cutCost L1
    positivity
  have h3 := mul_le_mul_of_nonneg_left h1 h2
  have h4 : Q^2 ≤ (D-Q)^2 := by
    linarith only [mul_nonpos_of_nonneg_of_nonpos hd.hD hQ,sq_nonneg D]
  have h5 := mul_le_mul_of_nonneg_left h4 (remain_nonneg h0)
  have h6 := mul_le_mul_of_nonneg_right (d_le z) (sq_nonneg Q)
  have h7 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (neg_nonneg.mpr hQ) h1 2)
    (show 0 ≤ d₀ z by unfold d₀;positivity)
  rw [neg_sq] at h7
  unfold intercept capI
  unfold remain at h5 ⊢
  linarith only [h3,h5,h6,h7,intercept_cost (z := z) hp hd.hX (hz0 hd.hq)]

theorem Wins.chord {a : ℝ} (hz : 0 < z) (ha : a < 1) (h1 : Wins z a w) (h2 : Wins z 1 w)
    (hlo : a ≤ X) (hhi : X ≤ 1) : Wins z X w := by
  intro E U
  have hl := mul_le_mul_of_nonneg_left (h1 E U) (sub_nonneg.mpr hhi)
  have hr := mul_le_mul_of_nonneg_left (h2 E U) (sub_nonneg.mpr hlo)
  have hc := mul_nonneg (mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi))
    (mul_nonneg (sub_nonneg.mpr ha.le) (H_pos hz).le)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ha)
  unfold value capI gapE gapU L1 at hl hr ⊢
  linarith only [hl,hr,hc]

theorem Wins.zero (hz : 0 < z) (hq : z ≤ q) (h1 : Wins z 1 (h z)) : Wins z 1 0 := by
  intro E U
  have hh : 0 ≤ h z := hz0 hq
  have hb := b_pos hz
  have hL : 0 ≤ cutCost peak + z*L1 z 1 := by unfold cutCost peak L1; positivity
  have hd : 0 ≤ d₀ z := by unfold d₀; positivity
  have he := le_max_left (0:ℝ) E
  have hu := le_max_left (0:ℝ) (-U)
  have hv := h1 E U
  unfold value capI gapE gapU at hv ⊢
  linarith only [hv,mul_nonneg hL hh,mul_nonneg hd (sq_nonneg (h z)),
    mul_nonneg (mul_nonneg hd hh) hu,mul_nonneg (mul_nonneg hd hh) he,
    mul_nonneg (mul_nonneg (mul_nonneg hb.le hz.le) hh) he]

end Arbor.PairPay
end
end

section
noncomputable section
namespace Arbor.PairPay

variable {z X w a A I E U : ℝ}

theorem margin_lb (z : ℝ) : 347/80000 ≤ margin z := le_max_right _ _
theorem margin_line (z : ℝ) : 1/40-3*z/40 ≤ margin z := le_max_left _ _

private theorem sq_pay {r p b : ℝ} (hr : 0 < r) (hp : 0 ≤ p)
    (hb : b ≤ p) (x : ℝ) :
    b*max 0 x ≤ r*x^2 + p^2/(4*r) := by
  have h1 := mul_le_mul_of_nonneg_right hb (le_max_left (0 : ℝ) x)
  have h2 : max 0 x ≤ |x| := max_le (abs_nonneg x) (le_abs_self x)
  refine (h1.trans (mul_le_mul_of_nonneg_left h2 hp)).trans ?_
  have h3 := sq_nonneg (2*r*|x|-p)
  apply le_of_mul_le_mul_left _ (show 0 < 4*r by positivity)
  rw [mul_add,mul_div_cancel₀ _ (show 4*r ≠ 0 by positivity)]
  have h4 := congrArg (fun q : ℝ => r^2*q) (sq_abs x)
  linarith only [h3,h4]

theorem may_pay (ha : 0 < a) (he : residual z a (d z))
    (hi : capI z X w ≤ I) (hu : gapU z X w ≤ U) (he' : gapE z X w ≤ E)
    (hU : 0 ≤ U) (hE : 0 ≤ E) (h : I + U^2/(4*a) + E^2/(4*(1/125)) ≤ margin z) :
    Wins z X w := by
  intro e u
  have h₀ := sq_pay ha hU hu (-u)
  rw [neg_sq] at h₀
  have h₁ := sq_pay (show (0:ℝ) < 1/125 by norm_num) hE he' e
  have h₂ := he e u
  unfold value
  unfold reserve at h₂
  linarith only [hi,h₀,h₁,h₂,h]

theorem may_zero (ha : 0 < a) (he : residual z a (d z))
    (hi : capI z X w ≤ 0) (hu : gapU z X w ≤ U) (he' : gapE z X w ≤ 0)
    (hU : 0 ≤ U) (h : U^2 ≤ (4*a)*margin z) : Wins z X w := by
  apply may_pay ha he hi hu he' hU le_rfl
  rw [zero_add,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero,div_le_iff₀ (by positivity),mul_comm]
  exact h

theorem cap_one (hz : 0 < z) : capI z 1 (h z) ≤ -153/1000 := by
  unfold capI h q H J cutCost peak omega L1 b d₀
  unfold peak
  linarith only [sq_nonneg (z-16/100),sq_nonneg (z-17/100),
    mul_nonneg hz.le (sq_nonneg z)]

theorem u_one (z : ℝ) : gapU z 1 (h z) ≤ 95/1000 := by
  unfold gapU h q L1 b d₀ Fund.c
  linarith only [sq_nonneg (z-18/100),sq_nonneg (z-17/100)]

theorem e_one (hz : 0 < z) : gapE z 1 (h z) ≤ 31/1000 := by
  unfold gapE gapU h q L1 b d₀ Fund.c H J omega peak beta
  linarith only [sq_nonneg (z-25/100),sq_nonneg (z-26/100),
    mul_nonneg hz.le (sq_nonneg (z-25/100))]

theorem wins_one (hz : 0 < z) (hq : z ≤ q) : Wins z 1 (h z) := by
  apply may_pay (by norm_num) (residual_all hz hq) (cap_one hz) (u_one z)
    (e_one hz) (by norm_num) (by norm_num)
  linarith only [margin_lb z]

theorem cap_end (hz : 0 < z) (hq : z ≤ q) : capI z (1-2*z) (h z) ≤ 0 := by
  have h1 := mul_nonneg (sq_nonneg (z-1/4)) (sub_nonneg.mpr hq)
  have h2 := mul_nonneg h1 hz.le
  unfold q at h1 h2
  unfold capI h q H J cutCost omega peak L1 b d₀
  linarith only [h1,h2,sq_nonneg (z-1/4),sq_nonneg (z-26/100)]

theorem e_end (hz : 0 < z) : gapE z (1-2*z) (h z) ≤ 0 := by
  unfold gapE gapU h q L1 b d₀ Fund.c H J omega peak beta
  linarith only [sq_nonneg (z-20/100),sq_nonneg (z-19/100),
    mul_nonneg hz.le (sq_nonneg (z-20/100))]

theorem u_end (hz : 0 < z) : gapU z (1-2*z) (h z) ≤ 84/1000 := by
  unfold gapU h q L1 b d₀ Fund.c
  linarith only [sq_nonneg (z-15/100),sq_nonneg (z-16/100),
    mul_nonneg hz.le (sq_nonneg (z-15/100))]

theorem u_line (hz : 0 < z) : gapU z (1-2*z) (h z) ≤ 175/1000 - z/2 := by
  unfold gapU h q L1 b d₀ Fund.c
  linarith only [sq_nonneg (z-215/1000),sq_nonneg (z-22/100),
    mul_nonneg hz.le (sq_nonneg (z-215/1000))]

theorem u_quarter (hz : 1/4 ≤ z) : gapU z (1-2*z) (h z) ≤ 45/1000 := by
  have h0 : 0 ≤ z := by linarith only [hz]
  unfold gapU h q L1 b d₀ Fund.c
  linarith only [hz,sq_nonneg (z-1/4),mul_nonneg h0 (sq_nonneg (z-1/4))]

theorem u_last (hz : 7/25 ≤ z) : gapU z (1-2*z) (h z) ≤ 174/10000 := by
  have h0 : 0 ≤ z := by linarith only [hz]
  unfold gapU h q L1 b d₀ Fund.c
  linarith only [hz,sq_nonneg (z-7/25),mul_nonneg h0 (sq_nonneg (z-7/25))]

theorem wins_end (hz : 0 < z) (hq : z ≤ q) : Wins z (1-2*z) (h z) := by
  have h1 := cap_end hz hq
  have h2 := e_end hz
  rcases le_total z (1/4) with h|h
  · have hs := residual_left hz hq h res₁
    rcases le_total z (19/100) with ht|ht
    · apply may_zero (by norm_num) hs h1 (u_end hz) h2 (by norm_num)
      linarith only [ht,margin_line z]
    · apply may_zero (by norm_num) hs h1 (u_line hz) h2 (by linarith only [h])
      have hc := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ht)
      linarith only [h,ht,hc,margin_line z]
  rcases le_total z (7/25) with ht|ht
  · have hs := residual_left hz hq ht res₂
    apply may_zero (by norm_num) hs h1 (u_quarter h) h2 (by norm_num)
    linarith only [margin_lb z]
  · apply may_zero (by norm_num) (residual_all hz hq) h1 (u_last ht) h2 (by norm_num)
    linarith only [margin_lb z]

theorem wins_origin (hz : 0 < z) (hq : z ≤ q) : Wins z 0 0 := by
  have h1 : capI z 0 0 ≤ 0 := by unfold capI;exact le_of_eq (by ring)
  have h2 : gapU z 0 0 ≤ 28/1000 := by
    unfold gapU L1 Fund.c
    linarith only [sq_nonneg (z-1/10),sq_nonneg (z-11/100)]
  have h3 : gapE z 0 0 ≤ 0 := by
    unfold gapE J omega peak beta
    unfold q at hq
    linarith only [h2,hq]
  rcases le_total z (7/25) with ht|ht
  · apply may_zero (by norm_num) (residual_left hz hq ht res₂) h1 h2 h3 (by norm_num)
    linarith only [margin_lb z]
  have h4 : gapU z 0 0 ≤ 0 := by
    unfold gapU L1 Fund.c
    linarith only [mul_le_mul_of_nonneg_right ht hz.le,hz]
  apply may_zero (by norm_num) (residual_all hz hq) h1 h4 h3 le_rfl
  linarith only [margin_lb z]

end Arbor.PairPay
end
end

section
noncomputable section
namespace Arbor.PairPay

variable {z X Y D E U F R ξ ν w : ℝ}

theorem use_value (hd : Domain z X Y D) (hp : Params ξ ν)
    (hR : R = z*(E-U-(Y-X))) (hF : F = R + z*D)
    (hw : 0 ≤ w) (hg : -w ≤ Y-X) (hW : Wins z X w)
    (hi : intercept z X D (Y-X) ν ξ ≤ capI z X w) :
    realV z R (X+E) X Y ξ ν ≤ realCost z E U F + margin z := by
  have he := real_expand (ν := ν) hd.hz rfl hR hF hp.hb
  have hl := lin_pay hd hp hw rfl hg E U
  have h₀ := hW E U
  unfold realCost pen
  unfold value at h₀
  linarith only [hi,he,hl,h₀]

theorem v_real (hd : Domain z X Y D) (hp : Params ξ ν)
    (hR : R = z*(E-U-(Y-X))) (hF : F = R + z*D) :
    realV z R (X+E) X Y ξ ν ≤ realCost z E U F + margin z := by
  have hz := hd.hz
  have hq := hd.hq
  have ho := wins_one hz hq
  rcases le_or_gt X Y with h₁|h₁
  · have h₂ := sub_nonneg.mpr h₁
    have h₃ := Wins.chord hz zero_lt_one (wins_origin hz hq) (Wins.zero hz hq ho) hd.hX hd.hx
    exact use_value hd hp hR hF (le_refl 0) (by simpa only [neg_zero] using h₂)
      h₃ (intercept_pos hd hp rfl h₂)
  have h₃ := Wins.chord hz (by linarith only [hz]) (wins_end hz hq) ho (hd.hleft h₁) hd.hx
  exact use_value hd hp hR hF (hz0 hq) (by linarith only [hd.hgap]) h₃
    (intercept_neg hd hp rfl (sub_nonpos.mpr h₁.le))

end Arbor.PairPay
end
end

section
noncomputable section
namespace Arbor.PairPay

def uA (z : ℝ) := 23/20+1/(24*z)
def uL (z X D : ℝ) := 23/10+X/12 - 2*uA z*z*D
def uM (z X D : ℝ) := uL z X D + (X-D)/12
def uI (z X Y D : ℝ) :=
  (z*X/24 - 159/200)*X - (99/200 + z*(23/10+X/12))*(Y-X) +
    uA z*z^2*(2*D*(Y-X)-D^2)

variable {z X Y D E U R F : ℝ}

theorem u_expand (hz : 0 < z)
    (hR : R = z*(E-U-(Y-X))) (hF : F = R + z*D) :
    realU z R (X+E) X Y =
      uA z*F^2 + F*E/12 + z*E^2/24 - z*uL z X D*U + z*uM z X D*E + uI z X Y D := by
  unfold realU uI uM uL uA
  rw [hF,hR]
  field_simp
  ring

theorem uA_eq (hz : 0 < z) : uA z*z = 23/20*z+1/24 := by
  unfold uA
  field_simp

theorem uA_le (hz : 0 < z) (hq : z ≤ q) : uA z+1/2 ≤ 20/9*Fund.K z := by
  have hb := one_div_le_one_div_of_le (show 0 < 12*z by positivity)
    (show 12*z ≤ 12*q by linarith only [hq])
  rw [uA,show 1/(24*z) = 1/(12*z)/2 by ring]
  unfold q at hb
  linarith only [Fund.K_left z,hb]

theorem u_quadratic (hd : Domain z X Y D) (F E : ℝ) :
    uA z*F^2+F*E/12+z*E^2/24 ≤ 20/9*Fund.K z*F^2 + 3/100*E^2 := by
  have hh := mul_le_mul_of_nonneg_right (uA_le hd.hz hd.hq) (sq_nonneg F)
  have ht := mul_le_mul_of_nonneg_right hd.hq (sq_nonneg E)
  unfold q at ht
  linarith only [hh,ht,sq_nonneg (12*F-E),sq_nonneg E]

theorem u_L (hd : Domain z X Y D) :
    1 ≤ uL z X D ∧ uL z X D ≤ 23/10+1/12 := by
  have hz := hd.hz
  have hq := hd.hq
  unfold q at hq
  have h1 : 0 ≤ uA z*z := by rw [uA_eq hz];positivity
  have h2 := mul_le_mul_of_nonneg_left hd.hd h1
  have h3 := mul_nonneg h1 hd.hD
  have h4 := uA_eq hz
  unfold uL
  constructor <;> linarith only [h2,h3,h4,hq,hd.hx,hd.hX]

theorem u_linear (hd : Domain z X Y D) (E U : ℝ) :
    -z*uL z X D*U + z*uM z X D*E ≤
    2*Fund.c z*z*(|E|+|U|)+beta*max 0 E + 19/100*max 0 E + 2/5*max 0 (-U) := by
  have hz := hd.hz
  have hc := Fund.c_pos hz.le
  obtain ⟨hL,hU⟩ := u_L hd
  have hl : 0 ≤ uL z X D := by linarith only [hL]
  have hm : 0 ≤ uM z X D := by unfold uM;linarith only [hL,hd.hX,hd.hd]
  have hc0 : 0 ≤ 2*Fund.c z*z := by positivity
  have h1 : z*uL z X D ≤ 2*Fund.c z*z + 2/5 := by
    unfold Fund.c
    linarith only [mul_le_mul_of_nonneg_left hU hz.le,
      sq_nonneg (z-38/100),sq_nonneg (z-39/100)]
  have h2 : z*uM z X D ≤ 2*Fund.c z*z + 19/100 + beta := by
    have hb : uM z X D ≤ 23/10+1/6 := by unfold uM; linarith only [hU,hd.hx,hd.hD]
    unfold Fund.c beta
    linarith only [mul_le_mul_of_nonneg_left hb hz.le,sq_nonneg (z-2/5)]
  have hn := neg_part (neg_nonpos.mpr (mul_nonneg hz.le hl) |>.trans hc0) h1 U
  have hp := pos_part (neg_nonpos.mpr (mul_nonneg hz.le hm) |>.trans hc0) h2 E
  linarith only [hn,hp]

theorem u_intercept (hd : Domain z X Y D) : uI z X Y D ≤ 1/25 := by
  have hz := hd.hz
  have hq := hd.hq
  have h1 := mul_le_mul_of_nonneg_left hd.hx hz.le
  have h2 := mul_le_mul_of_nonneg_right h1 hd.hX
  have hA : 0 ≤ uA z*z^2 := by unfold uA; positivity
  have hn : z/24 - 159/200 ≤ 0 := by unfold q at hq;linarith only [hq]
  have hX := mul_nonpos_of_nonpos_of_nonneg hn hd.hX
  unfold uI
  rcases le_or_gt X Y with h|h
  · have h0 := sub_nonneg.mpr h
    have h4 : (Y-X)^2 ≤ Y-X := by
      have h5 : Y-X ≤ 1 := by linarith only [hd.hy,hd.hX]
      linarith only [mul_le_mul_of_nonneg_left h5 h0]
    have he : 2*D*(Y-X)-D^2 ≤ Y-X := by linarith only [h4,sq_nonneg (D-(Y-X))]
    have ha : uA z*z^2 ≤ 99/200 := by
      rw [sq,← mul_assoc,uA_eq hz]
      unfold q at hq
      linarith only [hq,mul_le_mul_of_nonneg_right hq hz.le]
    have hk : 0 ≤ z*(23/10+X/12) := by have := hd.hX;positivity
    linarith only [mul_le_mul_of_nonneg_left he hA,mul_le_mul_of_nonneg_right ha h0,
      mul_nonneg hk h0,h2,hX]
  have hneg := mul_nonpos_of_nonneg_of_nonpos hd.hD (sub_nonpos.mpr h.le)
  have hq0 : 2*D*(Y-X)-D^2 ≤ 0 := by linarith only [hneg,sq_nonneg D]
  have h4 := mul_le_mul_of_nonpos_left (hd.hleft h) hn
  have h5 : 0 ≤ 99/200+z*(23/10+X/12) := by have := hd.hX; positivity
  have h6 : 99/200+z*(23/10+X/12) ≤ 99/200+z*(23/10+1/12) := by linarith only [h1]
  have h7 := mul_le_mul_of_nonneg_left hd.hgap h5
  have h8 := mul_le_mul_of_nonneg_right h6 (hz0 hq)
  unfold Arbor.PairPay.h q at h7 h8
  linarith only [h2,h4,h7,h8,mul_nonpos_of_nonneg_of_nonpos hA hq0,
    sq_nonneg (z-23/100),sq_nonneg (z-24/100)]

theorem u_pen (E U : ℝ) :
    (3/100)*E^2+19/100*max 0 E+2/5*max 0 (-U)+1/25 ≤ keep*(E^2+U^2)+11/50 := by
  have h1 : max 0 E ≤ |E| := max_le (abs_nonneg _) (le_abs_self _)
  have h2 : max 0 (-U) ≤ |U| := max_le (abs_nonneg _) (neg_le_abs _)
  unfold keep
  rw [← sq_abs E,← sq_abs U]
  linarith only [h1,h2,sq_nonneg (|E|-19/50),sq_nonneg (|U|-5/7)]

theorem u_real (hd : Domain z X Y D)
    (hR : R = z*(E-U-(Y-X))) (hF : F = R + z*D) :
    realU z R (X+E) X Y ≤ realCost z E U F + 11/50 := by
  rw [u_expand hd.hz hR hF]
  unfold realCost pen
  linarith only [u_quadratic hd F E,u_linear hd E U,u_intercept hd,u_pen E U]

end Arbor.PairPay
end
end

section
noncomputable section
namespace Arbor.PairPay

def yCost (z R b B s : ℝ) :=
  ((R+z*b)/2)^2/z + ((B+s)/2)^2
def realQ (z R b : ℝ) := 1+17/5*R+9/10*z*b
def imagQ (B s : ℝ) := 17/5 * B+9/10*s
def charge (z x B F E U : ℝ) :=
  Fund.C z + Fund.M z 0 x (B-x) + Fund.K z * (6/5*(B-x)^2 + 20/9*F^2) +
   2*Fund.c z*z*(|U|+|E|)
def payNeg (X E T f : ℝ) :=
  3/10 * X + keep*E^2 + 9/20*(T-1)^2 + beta*max 0 E + 2/5*f^2
def payPos (Y U p : ℝ) := p*Y + keep*U^2
def payUp (x B : ℝ) := 3/10*theta*x + keep*(B-x)^2

def vBar (z R b B s ξ ν : ℝ) :=
  yCost z R b B s / 6 + coef*(realQ z R b ^ 2 + z * imagQ B s ^ 2)
  - theta * B + ξ * (13/20*(R^2/z)+B^2/4) + ν*b
def uBar (z R b B s w : ℝ) :=
  yCost z R b B s / 6 + 23/20*((1+R)^2+z*B^2-1) -5*coef*w*imagQ B s - 233/250

theorem payout {x : ℝ} (hx : 0 ≤ x) (z B : ℝ) :
    3/10*theta*x - Fund.M z 0 x (B-x) ≤ 151/200*x - cut B x := by
  rw [Fund.M_low]
  unfold theta cut Fund.templ
  have hl : BridgeLemmas.rho0 z ≤ 13/50 := min_le_left _ _
  have hm := mul_le_mul_of_nonneg_right hl hx
  have hk : 0 ≤ z^2*x^2 := by positivity
  rw [show x+(B-x)=B by ring]
  linarith only [hm,hk]

theorem yc_eq (z R b B s : ℝ) :
    yCost z R b B s / 6 = (R+z*b)^2/(24*z)+(B+s)^2/24 := by
  unfold yCost
  simp only [div_eq_mul_inv,mul_inv]
  ring

variable {z X Y D E U F R B x T f s ξ ν w : ℝ}

theorem v_point (hd : Domain z X Y D) (hp : Params ξ ν)
    (hR : R = z*(E-U-(Y-X))) (hF : F = R + z*D)
    (hx : 0 ≤ x) (hxq : x ≤ q) (hs : |s|=1) (hf0 : 0 ≤ T-f) (hf1 : T-f ≤ 1) :
    vBar z R (X+E) B (s*T) ξ ν + payUp x B ≤
    charge z x B F E U + payPos Y U (cutCost ξ) + payNeg X E T f := by
  have hv := v_real hd hp hR hF
  have hi := v_imag (B := B) hd.hz hd.hq hx hxq hs hf0 hf1 hp.hb
  have h := payout hx z B
  unfold vBar realQ imagQ payUp charge payPos payNeg
  rw [yc_eq]
  unfold imagV ipen at hi
  unfold realV realCost pen at hv
  rw [show 13/20*R^2/z = 13/20*(R^2/z) by ring] at hv
  linarith only [hv,hi,h]

theorem u_point (hd : Domain z X Y D)
    (hR : R = z*(E-U-(Y-X))) (hF : F = R + z*D)
    (hx : 0 ≤ x) (hxq : x ≤ q) (hs : |s|=1) (hf0 : 0 ≤ T-f) (hf1 : T-f ≤ 1)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    uBar z R (X+E) B (s*T) w + payUp x B ≤
    charge z x B F E U + payPos Y U (99/200) + payNeg X E T f := by
  have hu := u_real hd hR hF
  have hi := u_imag (B := B) hd.hz hd.hq hx hxq hs hf0 hf1 hw hw1
  have h := payout hx z B
  unfold uBar imagQ payUp charge payPos payNeg
  rw [yc_eq]
  unfold imagU ipen at hi
  unfold realU realCost pen at hu
  linarith only [hu,hi,h,Fund.C_lower hd.hz.le]

end Arbor.PairPay
end
end

section
noncomputable section
namespace Arbor.PairPay
open LowRow GlobalTree LowKernel

structure Setup (r : Base) : Prop where
  left : (r.c r.l).entry.b = (fun _ => 0)
  fixed : (r.c r.l).entry.a = (fun _ => 0)
  neg_one : (r.c r.j).entry.a 0 = 1
  chi : 6/5 ≤ r.χ

def P (r : Base) := (r.c r.i).entry
def N (r : Base) := (r.c r.j).entry
def sign (r : Base) := bandSign (r.t r.j)
def sideJ (r : Base) : Spec := side (r.t r.j) (r.c r.j)

def Uval (r : Base) (z : ℝ) := yCost z (remA r.v z) ((N r).b z) (r.v.b z) (sideJ r z)
def QR (r : Base) (z : ℝ) := realQ z (remA r.v z) ((N r).b z)
def QI (r : Base) (z : ℝ) := imagQ (r.v.b z) (sideJ r z)
def addP (r : Base) (p z : ℝ) := payPos ((P r).x z) ((P r).e z) p
def addN (r : Base) (z : ℝ) :=
  payNeg ((N r).x z) ((N r).e z) ((N r).a z) ((N r).F z)
def addV (r : Base) (ξ ν z : ℝ) :=
  vBar z (remA r.v z) ((N r).b z) (r.v.b z) (sideJ r z) ξ ν
def addU (r : Base) (w z : ℝ) :=
  uBar z (remA r.v z) ((N r).b z) (r.v.b z) (sideJ r z) w

theorem spec_line (v : Entry) (z : ℝ) : v.x z = h z*v.b 0 + z/q*v.b q := by
  unfold Entry.x Jet.line Jet.slope h
  change v.b 0 + z*((v.b q-v.b 0)/q) = _
  ring

variable {r : Base} {z : ℝ}

theorem Setup.domain (a : Setup r) (hz : 0 < z) (hu : z ≤ q) :
    Domain z ((N r).x z) ((P r).x z) r.D := by
  have hEq : r.D = (P r).b q - (N r).b q := by
    rw [Base.D,a.left,add_zero];rfl
  have hD0 := r.D_bound.1
  have hb : 0 ≤ (P r).b 0 := by
    unfold P
    rcases (r.tree r.i).cond_at.2.2.1 with h|h <;> norm_num [h]
  have hn : (N r).b 0 = 0 ∨ (N r).b 0 = 1 := (r.tree r.j).cond_at.2.2.1
  have hv : (P r).x z - (N r).x z = h z * ((P r).b 0 - (N r).b 0) + z/q*r.D := by
    rw [spec_line,spec_line,hEq];ring
  have he := mul_nonneg (div_nonneg hz.le q_pos.le) hD0
  have h1 := hz0 hu
  have h2 := mul_nonneg h1 hb
  refine ⟨hz,hu,(r.xk r.j hz hu).1,(r.xk r.j hz hu).2,
    (r.xk r.i hz hu).1,(r.xk r.i hz hu).2,hD0,?_,?_,?_⟩
  · have hp : (P r).b q ≤ 1 := (r.tree r.i).cond_at.2.2.2.2.1
    have hm : 0 ≤ (N r).b q := (r.tree r.j).cond_at.2.2.2.1
    linarith only [hm,hp,hEq]
  · rcases hn with hN|hN <;> rw [hN] at hv <;> linarith only [hv,he,h1,h2]
  · intro hlo
    rcases hn with hN|hN
    · rw [hN] at hv; linarith only [hlo,hv,he,h2]
    have hs : -2*(N r).b 0 ≤ Jet.slope (N r).b := (r.tree r.j).cond_at.2.slope_lower
    unfold Entry.x Jet.line
    rw [hN] at hs ⊢
    linarith only [mul_le_mul_of_nonneg_left hs hz.le]

theorem Setup.negative_F (a : Setup r) (hz : 0 < z) (hu : z ≤ q) :
    0 ≤ (N r).a z - (N r).F z ∧ (N r).a z - (N r).F z ≤ 1 := by
  have hs : Chart.Inside (N r).a ((N r).a 0) (N r).g := (r.tree r.j).cond_at.1
  have h1 := hs.slope_lower
  have h2 := hs.slope_upper
  have he : (N r).a 0 = 1 := a.neg_one
  unfold Entry.F
  rw [sub_sub_cancel,Jet.line,he]
  rw [he] at h1 h2
  constructor <;> linarith only [hu,q_half,mul_le_mul_of_nonneg_left h1 hz.le,
    mul_le_mul_of_nonneg_left h2 hz.le]

theorem Setup.rem (a : Setup r) (z : ℝ) :
    remA r.v z = z*((N r).e z-(P r).e z-((P r).x z-(N r).x z)) := by
  rw [r.rem_eq,a.left]
  unfold Entry.e N P
  ring

theorem Setup.qr (a : Setup r) :
    LowKernel.qr (remA r.v) (N r).b (P r).b (r.c r.l).entry.b paired.k paired.d = QR r := by
  funext z
  unfold LowKernel.qr yr QR realQ N P
  rw [a.left,r.rem_eq,a.left]
  norm_num [paired]
  ring

theorem Setup.qi (a : Setup r) :
    LowKernel.qi r.v.b (sideJ r) (side (r.t r.i) (r.c r.i))
      (side (r.t r.l) (r.c r.l)) paired.k paired.d = QI r := by
  funext z
  unfold LowKernel.qi yi QI imagQ sideJ
  rw [r.col_eq]
  have he : side (r.t r.l) (r.c r.l) z = 0 := by simp [side,Entry.second,a.fixed]
  rw [he]
  norm_num [paired]
  ring

theorem Setup.n_pay (a : Setup r) (hu : z ≤ q) :
    addN r z ≤ rates (N r) 1 (9/20) z + extraPay (N r) z := by
  have h : 0 ≤ wStar z := by
    unfold wStar
    exact le_min (le_max_left _ _) (by linarith only [q_half,hu])
  have hh : (N r).a 0 = 1 := a.neg_one
  unfold addN payNeg rates extraPay outNeg Entry.J
  rw [hh]
  unfold keep beta
  split
  · linarith only [mul_nonneg h (abs_nonneg (N r).d)]
  · linarith only

theorem Setup.bill (a : Setup r) (hz : 0 < z) (hu : z ≤ q) :
    charge z (r.v.x z) (r.v.b z) (r.v.F z) ((N r).e z) ((P r).e z) ≤
      r.p.charge r.χ r.ω z := by
  have h1 := r.charge_bound (n := 1) a.chi (by linarith only [r.lives]) hz hu
  have h2 := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num)
    (Fund.c_pos hz.le).le) hz.le
  refine le_trans ?_ h1
  unfold charge Base.minCharge Entry.M N P
  rw [r.low]
  change _ ≤ Fund.C z * 1 + Fund.M z 0 (r.v.x z) (r.v.b z - r.v.x z) +
    Fund.K z * (6/5 * (r.v.b z - r.v.x z)^2 + 20/9 * r.v.F z^2) + _
  linarith only [mul_nonneg h2 (abs_nonneg ((r.c r.l).entry.e z))]

theorem payup_eq (r : Base) (z : ℝ) : payUp (r.v.x z) (r.v.b z) = rates r.v theta 0 z := by
  unfold payUp rates Entry.e keep;ring

theorem bi_eq (r : Base) (z : ℝ) :
    (N r).x z+(N r).e z = (N r).b z := by unfold Entry.e;ring

theorem Setup.v_item (a : Setup r) {ξ ν : ℝ} (hp : Params ξ ν) (hz : 0 < z) (hu : z ≤ q) :
    addV r ξ ν z + rates r.v theta 0 z ≤
      r.p.charge r.χ r.ω z + addP r (cutCost ξ) z + addN r z := by
  obtain ⟨h0,h1⟩ := a.negative_F hz hu
  have hx := r.x_bound hz hu
  have h := v_point (B := r.v.b z) (a.domain hz hu) hp (a.rem z) (r.F_eq z)
    hx.1 (hx.2.trans hu) (abs_bandSign (r.t r.j)) h0 h1
  rw [payup_eq,bi_eq] at h
  exact h.trans (add_le_add (add_le_add (a.bill hz hu) le_rfl) le_rfl)

theorem Setup.u_item (a : Setup r) {w : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hz : 0 < z) (hu : z ≤ q) :
    addU r w z + rates r.v theta 0 z ≤
      r.p.charge r.χ r.ω z + addP r (99/200) z + addN r z := by
  obtain ⟨h0,h1⟩ := a.negative_F hz hu
  have hx := r.x_bound hz hu
  have h := u_point (B := r.v.b z) (a.domain hz hu) (a.rem z) (r.F_eq z)
    hx.1 (hx.2.trans hu) (abs_bandSign (r.t r.j)) h0 h1 hw hw1
  rw [payup_eq,bi_eq] at h
  exact h.trans (add_le_add (add_le_add (a.bill hz hu) le_rfl) le_rfl)

end Arbor.PairPay
end
end

section
noncomputable section
namespace Arbor.PairPay
open LowKernel LowMixed

def rateU : ℝ := 23/20
def feeU : ℝ := (rateU+233/250)/3
def tau : ℝ := 23/33

theorem disc_cubic {a : ℝ} (ha : 0 ≤ a) :
    1-disc a+(1-disc a)^2/2+(1-disc a)^3/3 ≤ a := by
  let u := fun t : ℝ => 1-Real.exp (-t)
  let g := fun t : ℝ => t-u t-(u t)^2/2-(u t)^3/3
  have hm : MonotoneOn g (Set.Ici 0) := by
    apply BernsteinCert.monotoneOn_Ici_of_hasDerivAt_nonneg (f' := fun t => (u t)^3)
    · intro t _
      have ht := hasDerivAt_id' t
      have hu : HasDerivAt u (Real.exp (-t)) t := by
        convert (ht.neg.exp).const_sub 1 using 1
        simp only [Pi.neg_apply,mul_neg,mul_one,neg_neg]
      have h2 := ((ht.sub hu).sub ((hu.pow 2).div_const 2)).sub ((hu.pow 3).div_const 3)
      convert h2 using 1
      unfold u
      ring
    · intro t ht
      have hx : 0 ≤ u t := sub_nonneg.mpr (disc_one (Set.mem_Ici.mp ht))
      positivity
  have hv := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ha) ha
  simp only [g,u,neg_zero,Real.exp_zero] at hv
  unfold disc
  linarith only [hv]

theorem scale_cost {a : ℝ} (ha : 0 ≤ a) :
    (1-disc a)*(feeU + theta/(4*tau)) + coef*disc a*((5/2)*a)^2 ≤ 13/10*a := by
  have hv := sub_nonneg.mpr (disc_one ha)
  have hs := mul_nonneg hv (sq_nonneg ((1-disc a)-18/100))
  have ht := mul_nonneg hv (sq_nonneg ((1-disc a)-17/100))
  unfold feeU rateU theta coef tau
  linarith only [disc_square ha,disc_cubic ha,hs,ht,hv]

theorem combine {a w Y R B Q J Z C V : ℝ} (ha : 0 ≤ a)
    (hw : disc a*a = (1-disc a)*w)
    (hr : Z ≤ B+1/(4*tau)+tau*R)
    (hv : Y/6 + coef*Q - theta * B + peak*C ≤ V)
    (hu : Y/6 + rateU*R - 5*coef*w*J ≤ V + feeU) :
    Y/6 - theta*(B - ((1-disc a)*Z + 2*(39/1000)*disc a*
      (Q+((5/2)*a)^2-2*(5/2*a)*J) + (3292/10000)*disc a*C)) ≤ V + 13/10*a := by
  have hv' := mul_le_mul_of_nonneg_left hv (disc_pos a).le
  have hu' := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr (disc_one ha))
  have hr' := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr (disc_one ha))
  have hs := scale_cost ha
  have ht := congrArg (fun x => x*J) hw
  unfold coef peak theta rateU tau at *
  linarith only [hv',hu',hr',hs,ht]

end Arbor.PairPay
end
end

section
noncomputable section
namespace Arbor.PairPay
open LowRow GlobalTree LowKernel

def room (I : Moment) (r : Base) (p : ℝ) :=
  I (r.p.charge r.χ r.ω) + I (addP r p) + I (addN r) - I (rates r.v theta 0)

def quadU (I : Moment) (r : Base) :=
  quad I (fun z => 1 + remA r.v z) r.v.b
def quadV (I : Moment) (r : Base) := quad I (QR r) (QI r)
def twist (I : Moment) (r : Base) :=
  13/20*h1 I (remA r.v) + h2 I r.v.b / 4
def Y6 (I : Moment) (r : Base) := parentU I r.v r.t r.c r.j / 6
def Z (I : Moment) (r : Base) := root I (remA r.v) r.v.b

variable {W : Type*} [Fintype W] {G : W → W → Prop}
  (sp : SpeSplit G (bias G)) {r : Base} {ξ ν w : ℝ}

theorem Setup.v_cash (a : Setup r) (hp : Params ξ ν) :
    sp.moment (addV r ξ ν) ≤ room sp.moment r (cutCost ξ) := by
  have h := Fund.moment_mono_pos (f := fun z => addV r ξ ν z + rates r.v theta 0 z)
    (g := fun z => r.p.charge r.χ r.ω z + addP r (cutCost ξ) z + addN r z)
    sp (fun _ hz hu => a.v_item hp hz hu)
  rw [sp.moment_add,sp.moment_add,sp.moment_add] at h
  exact le_sub_iff_add_le.mpr h

theorem Setup.u_cash (a : Setup r) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    sp.moment (addU r w) ≤ room sp.moment r (99/200) := by
  have h := Fund.moment_mono_pos (f := fun z => addU r w z + rates r.v theta 0 z)
    (g := fun z => r.p.charge r.χ r.ω z + addP r (99/200) z + addN r z)
    sp (fun _ hz hu => a.u_item hw hw1 hz hu)
  rw [sp.moment_add,sp.moment_add,sp.moment_add] at h
  exact le_sub_iff_add_le.mpr h

theorem Setup.v_sum (a : Setup r) (hp : Params ξ ν) :
    Y6 sp.moment r + coef*quadV sp.moment r - theta*sp.moment r.v.b +
      ξ*twist sp.moment r + ν*sp.moment (N r).b ≤ room sp.moment r (cutCost ξ) := by
  apply le_trans _ (a.v_cash sp hp)
  change _ ≤ sp.moment (fun z => Uval r z/6 + coef*(QR r z^2 + z*QI r z^2)
    -theta*r.v.b z + ξ*(13/20*(remA r.v z^2/z)+r.v.b z^2/4) + ν*(N r).b z)
  rw [sp.moment_add,sp.moment_add,sp.moment_sub,sp.moment_add,sp.moment_div,
    sp.moment_smul,sp.moment_smul,sp.moment_smul,sp.moment_add (fun z => 13/20*(remA r.v z^2/z)) (fun z => r.v.b z^2/4),sp.moment_smul,
    sp.moment_div,sp.moment_smul]
  exact le_rfl

theorem Setup.u_sum [Nonempty W] (a : Setup r) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    Y6 sp.moment r + rateU*quadU sp.moment r - 5*coef*w*sp.moment (QI r) ≤
      room sp.moment r (99/200) + feeU := by
  have h := a.u_cash sp hw hw1
  change sp.moment (fun z => Uval r z/6 + rateU*((1+remA r.v z)^2+z*r.v.b z^2-1)
    - 5*coef*w*QI r z - 233/250) ≤ _ at h
  rw [sp.moment_sub, sp.moment_sub, sp.moment_add, sp.moment_div, sp.moment_smul,
    sp.moment_sub, sp.moment_smul, sp.moment_const,sp.moment_const] at h
  have hm : dot (bias G) (bias G) ≤ 1/3 := by
    rw [dot_self];exact skew_bias_sq_le G
  change Y6 sp.moment r + rateU*(quadU sp.moment r - 1*dot (bias G) (bias G))
      - 5*coef*w*sp.moment (QI r) - 233/250 * dot (bias G) (bias G) ≤ _ at h
  unfold feeU rateU at *
  linarith only [h,hm]

theorem room_mono (r : Base) {p p' : ℝ} (h : p ≤ p') :
    room sp.moment r p ≤ room sp.moment r p' := by
  have hi : sp.moment (addP r p) ≤ sp.moment (addP r p') := by
    apply Fund.moment_mono_pos
    intro z hz hu
    unfold addP payPos P
    exact add_le_add (mul_le_mul_of_nonneg_right h (r.xk r.i hz hu).1) le_rfl
  unfold room
  linarith only [hi]

theorem Setup.mu_eq (a : Setup r) :
    mu sp.moment (remA r.v) = sp.moment (N r).b - sp.moment (P r).b := by
  rw [← sp.moment_sub]
  unfold mu
  apply Fund.moment_eq_pos
  intro z hz _
  rw [r.rem_eq,a.left,sub_zero,mul_div_cancel_left₀ _ hz.ne']
  rfl

theorem Setup.n_cost {m l c : ℝ} (a : Setup r)
    (hp : Pay sp m l c 1 (fun z => rates (N r) 1 (9/20) z + extraPay (N r) z)) :
    m - l + sp.moment (addN r) ≤ c := by
  have h := hp.weaken (g := addN r) (fun z _ hu => a.n_pay hu)
  simpa only [Pay,one_mul] using h

end Arbor.PairPay
end
end

section
noncomputable section
namespace Arbor.PairPay
open LowRow GlobalTree LowKernel LowMixed

def clip (I : Moment) (r : Base) (a : ℝ) :=
  pairClip I (remA r.v) r.v.b (N r).b a 0.14 0.65

def rebate (I : Moment) (r : Base) (a : ℝ) :=
  I r.v.b - ((1-disc a)*Z I r + 2*(39/1000)*disc a*
      (quadV I r+((5/2)*a)^2-2*(5/2*a)*I (QI r)) + (3292/10000)*disc a*clip I r a)

variable {W : Type*} [Fintype W] {G : W → W → Prop}
  (sp : SpeSplit G (bias G)) {r : Base} {a ξ ν l : ℝ}

theorem Setup.rebate_eq (h : Setup r) (a : ℝ) :
    parentL sp.moment paired r.v r.t r.c r.i r.l r.j a ((5/2)*a)
        (pairClip sp.moment (remA r.v) r.v.b (r.c r.j).entry.b a 0.14 0.65) =
      rebate sp.moment r a := by
  unfold parentL lam
  have hr := h.qr
  have hi := h.qi
  unfold N P at hr
  unfold sideJ at hi
  rw [hr,hi]
  unfold rebate loss shifted Config.β paired
  unfold Z quadV clip N
  norm_num

theorem Setup.clip_zero (h : Setup r) (hl : l ≤ sp.moment (P r).b) :
    ∃ ξ, Params ξ (7/50*ξ) ∧
      peak * clip sp.moment r 0 + 7/50*ξ*l ≤
        ξ*twist sp.moment r + (7/50*ξ)*sp.moment (N r).b := by
  by_cases hs : 1 < size sp.moment (remA r.v) r.v.b
  · refine ⟨peak,⟨by norm_num [peak],le_rfl,by norm_num [peak],le_rfl⟩,?_⟩
    rw [clip,pairClip,ite_eq_left rfl,ite_eq_left hs,h.mu_eq sp]
    unfold twist peak
    linarith only [hl]
  refine ⟨0,⟨le_rfl,by norm_num [peak],by norm_num,le_rfl⟩,?_⟩
  rw [clip,pairClip,ite_eq_left rfl,ite_eq_right hs]
  norm_num

theorem clip_pos (r : Base) (ha : 0 < a) :
    ∃ ν, Params peak ν ∧
      peak * clip sp.moment r a = peak*twist sp.moment r + ν*sp.moment (N r).b := by
  unfold clip pairClip twist
  rw [ite_eq_right ha.ne']
  rcases le_total (sp.moment (N r).b) 0 with h|h
  · refine ⟨0,⟨by norm_num [peak],le_rfl,le_rfl,by norm_num [peak]⟩,?_⟩
    rw [max_eq_right h];ring
  · refine ⟨7/50*peak,⟨by norm_num [peak],le_rfl,by norm_num [peak],le_rfl⟩,?_⟩
    rw [max_eq_left h];ring

theorem Setup.zero (h : Setup r) (hl : l ≤ sp.moment (P r).b) :
    ∃ ξ, 0 ≤ ξ ∧ ξ ≤ peak ∧
      Y6 sp.moment r - theta*rebate sp.moment r 0 + 7/50*ξ*l ≤ room sp.moment r (cutCost ξ) := by
  obtain ⟨x,hx,hc⟩ := h.clip_zero sp hl
  have hv := h.v_sum sp hx
  refine ⟨x,hx.hξ,hx.hb,?_⟩
  unfold rebate
  rw [show disc 0 = 1 by simp [disc]]
  unfold theta coef peak at *
  linarith only [hc,hv]

theorem Setup.pos_price [Nonempty W] (h : Setup r) (ha : 0 < a) :
    Y6 sp.moment r - theta*rebate sp.moment r a ≤ room sp.moment r (99/200) + 13/10*a := by
  obtain ⟨ν,hp,he⟩ := clip_pos sp r ha
  obtain ⟨w,hw,hw1,hw'⟩ := disc_blend ha.le
  have hv : Y6 sp.moment r + coef*quadV sp.moment r - theta*sp.moment r.v.b +
      peak*clip sp.moment r a ≤ room sp.moment r (99/200) := by
    have hh := (h.v_sum sp hp).trans (room_mono sp r
      (show cutCost peak ≤ 99/200 by norm_num [cutCost,peak]))
    linarith only [he,hh]
  have hr : Z sp.moment r ≤ sp.moment r.v.b + 1/(4*tau) + tau*quadU sp.moment r :=
    root_le sp _ _ (by norm_num [tau])
  exact combine ha.le hw' hr hv (h.u_sum sp hw hw1)

end Arbor.PairPay
end
end

section
noncomputable section
namespace Arbor.PairPay

open LowRow GlobalTree LowKernel

variable {W : Type*} [Fintype W] {G : W → W → Prop}
  {sp : SpeSplit G (bias G)} {r : Base} {cap : Fin 3 → ℝ}

theorem high_purchase (x : Book sp r cap) (hi : x.plus r.i 0) :
    x.m r.i - 33/20*x.l r.i + sp.moment (addP r (99/200)) ≤ cap r.i := by
  have h : Pay sp (x.m r.i) (x.l r.i) (cap r.i) (33/20) (posFee (P r) 0 (33/20)) :=
    hi _ (Or.inr rfl)
  have he : posFee (P r) 0 (33/20) = addP r (99/200) := by
    funext z
    unfold posFee addP payPos keep
    ring
  rw [he] at h
  exact h

theorem low_purchase (x : Book sp r cap) (hi : x.plus r.i 0)
    {ξ : ℝ} (h0 : 0 ≤ ξ) (h1 : ξ ≤ peak) :
    x.m r.i - (3/4+7/50*ξ)*x.l r.i + sp.moment (addP r (cutCost ξ)) ≤ cap r.i := by
  let v := 7/45*ξ
  have hv : 0 ≤ v := by unfold v; positivity
  have hw : 0 ≤ 1-v := by unfold v; unfold peak at h1; linarith only [h1]
  have hi₁ : Pay sp (x.m r.i) (x.l r.i) (cap r.i) (3/4) (posFee (P r) 0 (3/4)) :=
    hi _ (Or.inl rfl)
  have hi₂ : Pay sp (x.m r.i) (x.l r.i) (cap r.i) (33/20) (posFee (P r) 0 (33/20)) :=
    hi _ (Or.inr rfl)
  have h := Pay.interp hi₁ hi₂ hw hv (by ring)
  have he : (fun z => (1-v)*posFee (P r) 0 (3/4) z + v*posFee (P r) 0 (33/20) z) =
      addP r (cutCost ξ) := by
    funext z
    unfold posFee addP payPos cutCost keep v
    ring
  rw [he,show (1-v)*(3/4)+v*(33/20) = 3/4+7/50*ξ by unfold v; ring] at h
  exact h

theorem allocation [Nonempty W] (a : Setup r) (x : Book sp r cap) (hi : x.plus r.i 0)
    (hl : x.l r.l = 0) :
    x.m r.i - x.l r.i + pos (ell (x.l r.i) (x.l r.l))/2 +
      Y6 sp.moment r - theta*rebate sp.moment r x.a ≤
      cap r.i + sp.moment (r.p.charge r.χ r.ω) + sp.moment (addN r) - sp.moment (rates r.v theta 0) := by
  have he : ell (x.l r.i) (x.l r.l) = x.l r.i/2 := by rw [ell,hl,add_zero]
  rcases le_or_gt 0 (x.l r.i) with h|h
  · have hx : x.a = 0 := by
      rw [Book.a,stdA,he,LowKernel.neg,max_eq_right (by linarith only [h])]
    have hs : pos (ell (x.l r.i) (x.l r.l)) = x.l r.i/2 := by
      rw [he,pos,max_eq_left (by positivity)]
    rw [hx,hs]
    obtain ⟨ξ,h0,h1,hp⟩ := a.zero sp (x.leg r.i)
    have hi' := low_purchase x hi h0 h1
    unfold room at hp
    linarith only [hp,hi']
  · have hx : x.a = -(x.l r.i/2) := by
      rw [Book.a,stdA,he,LowKernel.neg,max_eq_left (by linarith only [h])]
    have hs : pos (ell (x.l r.i) (x.l r.l)) = 0 := by
      rw [he,pos,max_eq_right (by linarith only [h])]
    have hp := a.pos_price sp (show 0 < x.a by linarith only [h,hx])
    have hi' := high_purchase x hi
    unfold room at hp
    linarith only [hp,hi',hs,hx]

theorem pairOK [Nonempty W] (sp : SpeSplit G (bias G)) (r : Base) (cap : Fin 3 → ℝ) :
    LowRow.PairOK sp r cap := by
  intro x hi hl hj ha hc
  obtain ⟨⟨hm,hl,hp,hb⟩,h0⟩ := hl
  have h : Setup r := ⟨hb,h0,ha,hc⟩
  have hh := allocation h x hi hl
  have hn := h.n_cost (m := x.m r.j) (l := x.l r.j) (c := cap r.j) sp hj
  unfold Book.highPay Book.pays Book.pairL Pay
  rw [h.rebate_eq sp,r.cost_eq]
  unfold Book.amount stdM
  unfold Y6 theta at hh
  linarith only [hh,hn,hm,hl,hp]

end Arbor.PairPay
end
end

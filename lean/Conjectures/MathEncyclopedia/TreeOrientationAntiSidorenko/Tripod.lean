import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Potential
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.RatIntervalCert

section
noncomputable section

namespace Arbor.HighRow

open Fund

def beta (z : ℝ) := 2 * Fund.c z

def Tier (θ d t : ℝ) : Prop :=
  (1/2 ≤ θ ∧ θ ≤ 1 ∧ d = 1 ∧ t = 3/4) ∨ (θ = 33/20 ∧ d = 0 ∧ t = 1)

structure Shape (z n X W R F : ℝ) : Prop where
  zpos : 0 < z
  zle : z ≤ q
  nval : n = 1 ∨ n = 2
  xlo : 0 ≤ X
  xhi : X ≤ 1
  wlo : 0 ≤ W
  whi : W ≤ n
  flo : R ≤ F
  fhi : F ≤ R + n*z
  gap : W < X → 1 - 2*z ≤ X ∧ X ≤ 1 - (1/q - n)*z ∧ X - W ≤ 1 - z/q

def Kind (z n a₀ χ s cU cW a X E N f : ℝ) : Prop :=
  (n = 2 ∧ χ = 67/50 ∧ s = 0 ∧ cU = 11/20 ∧ cW = BridgeLemmas.cWLeafE z ∧
      ((a₀ = 1 ∧ a = 11/60) ∨ (a₀ = 0 ∧ a = 0))) ∨
  (n = 2 ∧ χ = 1 ∧ s = 1 ∧ cU = 11/20 ∧ cW = 1/20 ∧ a = 0 ∧ (a₀ = 1 ∨ a₀ = -1)) ∨
  (n = 2 ∧ χ = 1 ∧ s = 0 ∧ cU = 1/2 ∧ cW = 1/20 ∧ a = 0 ∧
      a₀ = -1 ∧ X = 0 ∧ E = 0 ∧ N = 0 ∧ f = 0) ∨
  (n = 1 ∧ χ = 1 ∧ s = 0 ∧ cU = 13/20 ∧ cW = 3/20 ∧ a = 63/400 ∧ a₀ = 1)

def spent (z θ d δ x e R F : ℝ) : ℝ :=
  3/10*θ*x + d*(9/20*R^2 + 2/5*F^2 + 49/200*max e 0 + bval z*δ) + 7/25*e^2

def bank (z χ s x e R F X W E : ℝ) : ℝ :=
  Fund.M z 1 x e + (1+s)*Fund.C z + K z*(χ*e^2+20/9*F^2) +
    beta z*(|R-z*E+z*(W-X)| + z*|E|)

def uCost (z t R x e : ℝ) : ℝ := t*((1+R)^2 + z*(x+e)^2)

def uCred (θ t X W : ℝ) : ℝ := 21/50*W + 9/40*X + 3*(169/120 - θ^2/(4*t))

def vCost (z θ cU a₀ x e R F X E N f : ℝ) : ℝ :=
  θ/5*((1 + 7/4*R + 3/4*z*(X+E))^2 + z*(7/4*(x+e) + 3/4*(a₀+N))^2) +
    cU*θ/2*((F+z*E)^2 + z*(e+f)^2) - θ*(x+e)

def vCred (cW a x e X W E N f : ℝ) : ℝ :=
  cW*W + 9/40*X + a*(x+e-1-N)^2 + 9/20*N^2 + 2/5*f^2 + 7/25*E^2 + 49/200*max E 0

def UGoal (z θ d t χ s δ x e R F X W E : ℝ) : Prop :=
  uCost z t R x e + spent z θ d δ x e R F ≤ bank z χ s x e R F X W E + uCred θ t X W

def VGoal (z θ d χ s δ x e R F X W E N f a₀ cU cW a : ℝ) : Prop :=
  vCost z θ cU a₀ x e R F X E N f + spent z θ d δ x e R F ≤
    bank z χ s x e R F X W E + vCred cW a x e X W E N f

theorem beta_eq (z : ℝ) : beta z = 1/3 + 8/3*z := by
  unfold beta Fund.c
  ring

theorem beta_pos {z : ℝ} (hz : 0 ≤ z) : 0 < beta z :=
  mul_pos (by norm_num) (c_pos hz)

theorem bval_nn {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ q) : 0 ≤ bval z := by
  have hr : 19/100 ≤ BridgeLemmas.rho0 z := by
    unfold BridgeLemmas.rho0
    unfold q at hu
    exact le_min (by norm_num) (le_min (by linarith) (by linarith))
  have hs := pow_le_pow_left₀ hz hu 2
  unfold q at hs
  exact mul_nonneg hz (by linarith)

theorem x_in {z δ x : ℝ} (hz : 0 ≤ z) (hu : z ≤ q) (hd : 0 ≤ δ) (hd' : δ ≤ 2)
    (hx : x = 1-z*δ) : 0 ≤ x ∧ x ≤ 1 := by
  unfold q at hu
  constructor <;> nlinarith only [hx,hu,mul_nonneg hz hd,mul_le_mul_of_nonneg_left hd' hz]

end Arbor.HighRow
end
end

section
noncomputable section
namespace Arbor.HighRow

open Fund

def room (t : ℝ) : ℝ := 21/5 - 18/5*t

def uA (d t : ℝ) : ℝ := t+9/20*d

def uDiff (z d t : ℝ) : ℝ := 20/9*K z - 2/5*d - uA d t

theorem Tier.small {θ d t : ℝ} (h : Tier θ d t) :
    (t = 3/4 ∧ d = 1) ∨ (t = 1 ∧ d = 0) := by
  rcases h with ⟨_,_,h1,h2⟩ | ⟨_,h1,h2⟩
  · exact Or.inl ⟨h2,h1⟩
  · exact Or.inr ⟨h2,h1⟩

theorem Tier.bounds {θ d t : ℝ} (h : Tier θ d t) :
    0 ≤ θ ∧ 0 ≤ d ∧ d ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ uA d t := by
  unfold uA
  rcases h with ⟨h1,h2,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · norm_num
    linarith
  · norm_num

theorem discr_bound {a b c : ℝ} (ha : 0 < a) (h : b^2 ≤ 4*a*c) (x : ℝ) :
    b*x ≤ a*x^2+c := by
  apply le_of_mul_le_mul_left _ (show 0 < 4*a by positivity)
  linarith only [sq_nonneg (2*a*x-b),h]

theorem room_large {z θ d t : ℝ} (_hz : 0 ≤ z) (hu : z ≤ q) (ht : Tier θ d t) :
    0 ≤ room t-t*z := by
  unfold room
  unfold q at hu
  rcases ht.small with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> linarith

theorem uDiff_pos {z θ d t : ℝ} (hz : 0 < z) (ht : Tier θ d t) :
    0 < uDiff z d t := by
  unfold uDiff uA
  rcases ht.small with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> linarith only [K_lower hz]

theorem u_cubic {z θ d t : ℝ} (hz : 0 ≤ z) (hu : z ≤ q) (ht : Tier θ d t) :
    z*(2*t-beta z)^2 ≤ 4*((40/27-t-17/20*d)*z+5/27)*(room t-t*z) := by
  rw [beta_eq]
  have h := sub_nonneg.mpr hu
  have h1 := pow_nonneg h 3
  have h2 := mul_nonneg hz (sq_nonneg (q-z))
  have h3 := mul_nonneg (sq_nonneg z) h
  have h4 := pow_nonneg hz 3
  unfold q at h1 h2 h3
  unfold room
  rcases ht.small with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · linarith only [h1,h2,h3,h4]
  · linarith only [h1,h2,h3,h4]

theorem u_cubicK {z θ d t : ℝ} (hz : 0 < z) (hu : z ≤ q) (ht : Tier θ d t) :
    (2*t-beta z)^2 ≤ 4*uDiff z d t*(room t-t*z) := by
  have hk := mul_le_mul_of_nonneg_left (K_left z) hz.le
  have hv : z*(1/(12*z))=1/12 := by field_simp
  have hk' : (40/27-t-17/20*d)*z+5/27 ≤ z*uDiff z d t := by
    unfold uDiff uA
    linarith only [hk,hv]
  apply le_of_mul_le_mul_left _ hz
  linarith only [u_cubic hz.le hu ht, mul_le_mul_of_nonneg_right hk' (room_large hz.le hu ht)]

theorem template_cut {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ q) :
    (21/50 + beta z*z)*(1-z/q) ≤ 129/200*(1-2*z) := by
  rw [beta_eq]
  unfold q at hu ⊢
  rcases le_total z (1/5) with h|h
  · linarith only [h,pow_nonneg hz 3,mul_le_mul_of_nonneg_left h hz]
  · have h3 := mul_nonneg (sq_nonneg (z-3/10)) (show 0 ≤ z+3/5 by linarith)
    linarith only [h3,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu),h,hu]

theorem u_template {z n X W R F : ℝ} (hs : Shape z n X W R F) :
    beta z*z*(X-W) ≤ 21/50*W + 9/40*X := by
  have hb := mul_nonneg (beta_pos hs.zpos.le).le hs.zpos.le
  rcases le_or_gt X W with h|h
  · linarith only [mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr h),hs.wlo,hs.xlo]
  have hg := hs.gap h
  have hp : 0 ≤ 21/50 + beta z*z := by linarith only [hb]
  linarith only [mul_le_mul_of_nonneg_left hg.2.2 hp,template_cut hs.zpos.le hs.zle,hg.1]

theorem k_tilt {z θ d t : ℝ} (hz : 0 < z) (ht : Tier θ d t) :
    6494/10000 - 3171/10000*t ≤ K z - 7/25 - t*z := by
  have hx : 9294/10000+39/10*max 0 (z-3171/10000) ≤ K z :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans (K_bridge hz)
  rcases ht.small with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    linarith only [hx,le_max_left (0:ℝ) (z-3171/10000),le_max_right (0:ℝ) (z-3171/10000)]

theorem u_scalar {z θ d t : ℝ} (hz : 0 < z) (ht : Tier θ d t) (e : ℝ) :
    (2*t*q-1/2+49/200*d)*|e| ≤ (K z-7/25-t*z)*e^2+2/25 := by
  have hk := k_tilt hz ht
  have hh : (2*t*q-1/2+49/200*d)^2 ≤ 4*(6494/10000-3171/10000*t)*(2/25) := by
    unfold q
    rcases ht.small with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num
  have hp : 0 < 6494/10000-3171/10000*t := by
    rcases ht.small with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num
  have hb := discr_bound hp hh |e|
  rw [sq_abs] at hb
  exact hb.trans (add_le_add_left (mul_le_mul_of_nonneg_right hk (sq_nonneg _)) _)

theorem u_constant {θ d t : ℝ} (ht : Tier θ d t) :
    t + room t + 3/10*θ + 2/25 ≤ 3*(169/120 - θ^2/(4*t)) := by
  unfold room
  rcases ht with ⟨h1,h2,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · norm_num
    nlinarith
  · norm_num

end Arbor.HighRow
end
end

section
noncomputable section
namespace Arbor.HighRow

open Fund

def auxU (z d t R F X W E : ℝ) : ℝ :=
  2*t*R + uA d t*R^2 - (20/9*K z-2/5*d)*F^2 -
    beta z*(|R-z*E+z*(W-X)|+z*|E|) - 21/50*W - 9/40*X

theorem Shape.whi2 {z n X W R F : ℝ} (hs : Shape z n X W R F) : W ≤ 2 := by
  have h := hs.whi
  rcases hs.nval with rfl | rfl <;> linarith

theorem Shape.fhi2 {z n X W R F : ℝ} (hs : Shape z n X W R F) : F ≤ R+2*z := by
  have h := hs.fhi
  rcases hs.nval with rfl | rfl <;> linarith only [h,hs.zpos]

theorem u_pos_R {z n X W R F θ d t : ℝ} (hs : Shape z n X W R F) (ht : Tier θ d t)
    (h : 0 ≤ R) (E : ℝ) : auxU z d t R F X W E ≤ room t-t*z := by
  have h1 : R + z*(W-X) ≤ |R-z*E+z*(W-X)|+z*|E| := by
    linarith only [le_abs_self (R-z*E+z*(W-X)),mul_le_mul_of_nonneg_left (le_abs_self E) hs.zpos.le]
  have hK := uDiff_pos hs.zpos ht
  have hK0 : 0 ≤ 20/9*K z-2/5*d := by
    unfold uDiff at hK
    linarith only [hK,ht.bounds.2.2.2.2.2]
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h hs.flo 2) hK0
  have h4 := discr_bound hK (u_cubicK hs.zpos hs.zle ht) R
  unfold uDiff at h4
  unfold auxU
  linarith only [h3,h4,u_template hs,mul_le_mul_of_nonneg_left h1 (beta_pos hs.zpos.le).le]

theorem u_neg_R {z n X W R F θ d t : ℝ} (hs : Shape z n X W R F) (ht : Tier θ d t)
    (h : R ≤ 0) (E : ℝ) : auxU z d t R F X W E ≤ 0 := by
  have hK := uDiff_pos hs.zpos ht
  unfold uDiff at hK
  have hK0 : 0 ≤ 20/9*K z-2/5*d := by linarith only [hK,ht.bounds.2.2.2.2.2]
  have hz := hs.zpos.le
  have hu := hs.zle
  have ha : uA d t*z ≤ t := by
    unfold q at hu
    unfold uA
    rcases ht.small with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> linarith
  have hb := (beta_pos hz).le
  unfold auxU
  rcases le_total (-R) (2*z) with hr|hr
  · have hc : 0 ≤ |R-z*E+z*(W-X)|+z*|E| := by positivity
    have hl : 0 ≤ 2*t+uA d t*R := by
      linarith only [mul_le_mul_of_nonneg_left hr ht.bounds.2.2.2.2.2,ha]
    linarith only [mul_nonpos_of_nonneg_of_nonpos hl h,mul_nonneg hK0 (sq_nonneg F),
      mul_nonneg hb hc,hs.wlo,hs.xlo]
  · have hy : 0 ≤ -R-2*z := sub_nonneg.mpr hr
    have hF : (-R-2*z)^2 ≤ F^2 := by
      have hF' : -R - 2*z ≤ -F := by linarith only [hs.fhi2]
      simpa only [neg_sq] using pow_le_pow_left₀ hy hF' 2
    have hM : -R-2*z ≤ |R-z*E+z*(W-X)|+z*|E| := by
      linarith only [neg_le_abs (R-z*E+z*(W-X)),mul_le_mul_of_nonneg_left (neg_le_abs E) hz,
        mul_le_mul_of_nonneg_left hs.whi2 hz,mul_nonneg hz hs.xlo]
    have hcoef : 4*uA d t*z-2*t-beta z ≤ 0 := by
      unfold q at hu
      rw [beta_eq]
      unfold uA
      rcases ht.small with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> linarith
    linarith only [mul_le_mul_of_nonneg_left hF hK0,mul_le_mul_of_nonneg_left hM hb,
      mul_nonpos_of_nonpos_of_nonneg hcoef hy,mul_nonneg hK.le (sq_nonneg (-R-2*z)),
      mul_le_mul_of_nonneg_left ha hz,hs.wlo,hs.xlo]

theorem u_imag {z θ d t x χ : ℝ} (hz : 0 < z) (hu : z ≤ q) (ht : Tier θ d t)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hχ : 1 ≤ χ) (e : ℝ) :
    t*z*(x+e)^2 + 3/10*θ*x - (χ*K z-7/25)*e^2 - 1/2*|e| + 49/200*d*max e 0 ≤
    t*z + 3/10*θ + 2/25 := by
  obtain ⟨htθ,h0,_,ht0,_⟩ := ht.bounds
  have h1 : x^2 ≤ 1 := by nlinarith only [mul_le_mul_of_nonneg_left hx' hx,hx']
  have h2 : z*x*e ≤ q*|e| := by
    have hzx : z*x ≤ q := by linarith only [mul_le_mul_of_nonneg_left hx' hz.le,hu]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg hz.le hx)).trans (mul_le_mul_of_nonneg_right hzx (abs_nonneg _))
  have hk := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hχ (K_pos hz.le).le) (sq_nonneg e)
  have he : max e 0 ≤ |e| := max_le (le_abs_self e) (abs_nonneg _)
  linarith only [u_scalar hz ht e,hk,mul_le_mul_of_nonneg_left h2 ht0,
    mul_le_mul_of_nonneg_left h1 (mul_nonneg ht0 hz.le),mul_le_mul_of_nonneg_left hx' htθ,
    mul_le_mul_of_nonneg_left he h0]

theorem u_common {z n X W R F E δ x e θ d t χ s : ℝ}
    (hs : Shape z n X W R F) (ht : Tier θ d t) (hd : 0 ≤ δ) (hx : x = 1-z*δ)
    (hs₀ : 0 ≤ s) :
    uCost z t R x e + spent z θ d δ x e R F - bank z χ s x e R F X W E -
      (21/50*W + 9/40*X) ≤
    auxU z d t R F X W E + t +
    (t*z*(x+e)^2 + 3/10*θ*x - (χ*K z-7/25)*e^2 - 1/2*|e| + 49/200*d*max e 0) := by
  have hz := hs.zpos.le
  have hi : 0 ≤ 9/20*z^4*δ^2 := by positivity
  have hc := mul_nonneg hs₀ (le_trans (by norm_num : (0:ℝ) ≤ 211/1000) (C_lower hz))
  have hb := mul_le_mul_of_nonneg_right ht.bounds.2.2.1 (mul_nonneg (bval_nn hz hs.zle) hd)
  have hm := M_high z δ e
  rw [← hx] at hm
  unfold uCost spent bank auxU uA
  linarith only [hm,hi,hb,hc,le_max_left (0:ℝ) (-aval z),
    le_max_left (0:ℝ) (18/25*x-(x+e))]

theorem row_u {z n X W R F E δ x e θ d t χ s : ℝ}
    (hs : Shape z n X W R F) (ht : Tier θ d t) (hd : 0 ≤ δ) (hd' : δ ≤ 2)
    (hx : x = 1-z*δ) (hχ : 1 ≤ χ) (hs₀ : 0 ≤ s) :
    UGoal z θ d t χ s δ x e R F X W E := by
  have hx0 := x_in hs.zpos.le hs.zle hd hd' hx
  have hr : auxU z d t R F X W E ≤ room t-t*z := by
    rcases le_total 0 R with h|h
    · exact u_pos_R hs ht h E
    · exact (u_neg_R hs ht h E).trans (room_large hs.zpos.le hs.zle ht)
  have h := u_common (E:=E) (χ:=χ) (e:=e) hs ht hd hx hs₀
  unfold UGoal uCred
  linarith only [h,hr,u_imag hs.zpos hs.zle ht hx0.1 hx0.2 hχ e,u_constant ht]

end Arbor.HighRow
end
end

section
noncomputable section

namespace Arbor.HighRow

open Fund

def realV (z θ d cU cW X W R F E : ℝ) : ℝ :=
  θ/5*((1+7/4*R+3/4*z*(X+E))^2-1) + cU*θ/2*(F+z*E)^2 +
    d*(9/20*R^2+2/5*F^2) - K z*(20/9*F^2) -
    (cW*W+9/40*X+7/25*E^2+49/200*max E 0) -
    beta z*(|R-z*E+z*(W-X)|+z*|E|)

def imagV (z θ d χ s δ x e N f a₀ cU a : ℝ) : ℝ :=
  θ/5 + 5/4*θ*z*(7/10*(x+e)+3/10*(a₀+N))^2 + cU*θ*z/2*(e+f)^2 -
    θ*(x+e) + 3/10*θ*x + d*(49/200*max e 0+bval z*δ) -
    (χ*K z-7/25)*e^2 - a*(x+e-1-N)^2 - 9/20*N^2 - 2/5*f^2 -
    Fund.M z 1 x e - (1+s)*Fund.C z

theorem zipV {z θ d χ s δ x e R F X W E N f a₀ cU cW a r : ℝ}
    (hR : realV z θ d cU cW X W R F E ≤ r)
    (hI : imagV z θ d χ s δ x e N f a₀ cU a ≤ -r) :
    VGoal z θ d χ s δ x e R F X W E N f a₀ cU cW a := by
  unfold VGoal vCost spent bank vCred
  unfold realV at hR
  unfold imagV at hI
  linarith only [hR,hI]

end Arbor.HighRow
end
end

section
namespace Arbor.HighRow
namespace Imag

open RatIntervalCert

structure Parabola (α : Type) where
  a : α
  b : α
  c : α

structure Pack (α : Type) where
  p : Parabola α
  slope : α
  start : α
  delta : α

section Numbers
variable {α : Type} [Field α]

def val (P : Parabola α) (x : α) := P.a*x^2 + P.b*x + P.c
def vertex (P : Parabola α) := -P.b / (2*P.a)

def jy (p a : α) := 9/20+a-9/100*p

def nq (p a a₀ : α) (fixed : Bool) : Parabola α :=
  let k := 21/100*p+a
  let m := 9/100*p*a₀-a
  let inv := if fixed then 0 else 1/jy p a
  ⟨49/100*p-a+k^2*inv, 42/100*p*a₀+2*a+2*k*m*inv, 9/100*p*a₀^2-a+m^2*inv⟩

def rq (r : α) (fixed : Bool) : α := if fixed then r else 2/5*r/(2/5-r)

def pack (P : Parabola α) (θ χ s K r h₀ h₁ h₂ : α) : Pack α :=
  ⟨⟨P.a-h₂, -2*P.a-P.b+7/10*θ-h₁,
      P.a+P.b-7/10*θ+P.c+θ/5-h₀-11/1000-211/1000*s⟩,
    P.a, 2*P.a+P.b-θ, χ*K-7/25-r-P.a⟩

def dual (D : Pack α) (u v : α) : Parabola α :=
  let e₀ := D.start-u+v
  ⟨D.p.a+D.slope^2/D.delta,
   D.p.b-7/25*v-D.slope*e₀/D.delta,
   D.p.c+7/25*v+e₀^2/(4*D.delta)⟩

variable [LinearOrder α]

def rho (z : α) := min (13/50) (min (3/10-z/5) ((1-z)/3))
def mu (z : α) :=
  if z < 1/10 then (43/100 : α) else if z < 1/5 then 4409/10000 else 447/1000

def kbound (l h : α) :=
  max (2/3+1/(12*h)) (max (1/6+5/6*l+625/126*l^2)
    (9294/10000+39/10*max 0 (l-3171/10000)))

def acut (l : α) := max 0 (mu l+9/20*l^2-2*rho l)
def dcut (d h : α) := (1-d)*(rho h-9/10*h^2)

def block (θ d χ s a₀ cU a l h : α) (fixed : Bool) : Pack α :=
  pack (nq (5/4*θ*h) a a₀ fixed) θ χ s (kbound l h) (rq (cU*θ*h/2) fixed)
    (acut l) (dcut d h) (9/20*l^2)
end Numbers

def rat (x : QPt) := (x.num : ℚ) / x.den

def checkQ (P : Parabola ℚ) (l h target : ℚ) : Bool :=
  decide (val P l ≤ target) && decide (val P h ≤ target) &&
    (decide (0 ≤ P.a) || decide (vertex P ≤ l) || decide (h ≤ vertex P) ||
      decide (val P (vertex P) ≤ target))

def checkPair (D : Pack ℚ) (d lim : ℚ) (l h : QPt) (w : QPt × QPt) : Bool :=
  let u := rat w.1
  let v := rat w.2
  decide (-(1/2) ≤ u) && decide (u ≤ 1/2-49/200*d) &&
    decide (0 ≤ v) && decide (v ≤ 3/2) &&
    checkQ (dual D u v) (rat l) (rat h) (-lim)

def checks (θ d χ s cU a l h : ℚ) (D : Pack ℚ) : Bool :=
  decide (0 ≤ θ) && decide (d ≤ 1) && decide (0 ≤ χ) &&
    decide (0 ≤ s) && decide (0 ≤ cU) && decide (0 ≤ l) &&
    decide (0 < jy (5/4*θ*h) a) && decide (cU*θ*h/2 < 2/5) &&
    decide (0 < D.delta)

def twice (p : QPt) : QPt := ⟨2*p.num, p.den⟩
end Imag

open RatIntervalCert Imag

def checkImag (θ d χ s a₀ cU a lo hi lim : QPt) (fixed : Bool)
    (pieces : List (QPt × QPt × QPt × QPt)) : Bool :=
  let D := block (rat θ) (rat d) (rat χ) (rat s) (rat a₀) (rat cU) (rat a)
    (rat lo) (rat hi) fixed
  checks (rat θ) (rat d) (rat χ) (rat s) (rat cU) (rat a) (rat lo) (rat hi) D &&
    checkCoverW ⟨0,1⟩ (twice hi) (checkPair D (rat d) (rat lim)) pieces

end Arbor.HighRow
end

section
namespace Arbor.HighRow

open RatIntervalCert Imag

namespace Re

section
variable {α : Type} [Field α]

def unitA (θ d : α) : α := 49/80*θ+9/20*d
def lin (θ : α) : α := 7/10*θ
def mcoef (θ z : α) : α := 21/40*θ*z
def epsC (θ z X : α) : α := θ*z*(3/10+9/40*z*X)
def tmp (θ z X : α) : α := θ*z*(3/10+9/80*z*X)
def cross (θ cU h : α) : α := (21/40+cU)*θ*h
def e2 (θ cU h : α) : α := 7/25-(9/80+cU/2)*θ*h^2
def betaL (l : α) : α := 1/3+8/3*l
def excess (w l h : α) : α := (w+betaL l*h)*(1-l/(49/120))

variable [LinearOrder α]

def fee (low : Bool) (cW z : α) : α :=
  if low then max 0 (9/20*z^2-65/10000) else cW

def delta (θ d cU l h : α) : α := 20/9*kbound l h-2/5*d-cU*θ/2-unitA θ d

def gamma (θ d cU l h : α) : α :=
  e2 θ cU h - (cross θ cU h)^2/(4*delta θ d cU l h)

def neg (θ d w n l h : α) : α :=
  max 0 (unitA θ d*n^2*h^2-lin θ*n*l-n*min w (l/3)) +
  max 0 (tmp θ h 1 - 9/40 - min w (l/3))

def value (A G p Q S : α) : α :=
  (max 0 Q)^2/(4*A) + (max 0 (p*max 0 Q/(2*A)+S))^2/(4*G)

def edge (θ d cU w l h X : α) : α :=
  value (delta θ d cU l h) (gamma θ d cU l h) (cross θ cU h)
    (lin θ+mcoef θ h*X-betaL l) (epsC θ h X-49/200) +
    (tmp θ h X - 9/40 - w)*X
end

def check (θ d cU w n l h lim : ℚ) : Bool :=
  decide (0 ≤ l) && decide (h ≤ (49/120:ℚ)) &&
  decide (0 ≤ w) && decide (0 ≤ cU) &&
  decide (0 < delta θ d cU l h) && decide (0 < gamma θ d cU l h) &&
  decide (neg θ d w n l h ≤ lim) &&
  decide (edge θ d cU w l h 0 ≤ lim) &&
  decide (edge θ d cU w l h 1 + excess w l h ≤ lim) &&
  decide (edge θ d cU w l h (1-2*h) + excess w l h ≤ lim)

end Re

structure Factors where
  θ : QPt
  d : QPt
  n : QPt
  χ : QPt
  s : QPt
  a₀ : QPt
  cU : QPt
  cW : QPt
  a : QPt
  low : Bool
  fixed : Bool

abbrev Part := QPt × List (QPt × QPt × QPt × QPt)
abbrev Table := List (QPt × QPt × Part)

def checkPart (r : Factors) (lo hi : QPt) (data : Part) : Bool :=
  Re.check (rat r.θ) (rat r.d) (rat r.cU) (Re.fee r.low (rat r.cW) (rat lo)) (rat r.n)
      (rat lo) (rat hi) (rat data.1) &&
    checkImag r.θ r.d r.χ r.s r.a₀ r.cU r.a lo hi data.1 r.fixed data.2

def checkV (r : Factors) (ps : Table) : Bool :=
  checkCoverW ⟨0,1⟩ ⟨49,120⟩ (checkPart r) ps

end Arbor.HighRow
end

section
namespace Arbor.HighRow.Mesh

def parCrossHalf : Factors := ⟨⟨1,2⟩,⟨1,1⟩,⟨1,1⟩,⟨1,1⟩,⟨0,1⟩,⟨1,1⟩,⟨13,20⟩,⟨3,20⟩,⟨63,400⟩,false,false⟩

def dataCrossHalf : Table := [
  (⟨0,1⟩,⟨1,10⟩,⟨379,50000⟩,[(⟨0,1⟩,⟨1,5⟩,⟨-37,100⟩,⟨0,1⟩)]),
  (⟨1,10⟩,⟨1,5⟩,⟨1,50000⟩,[(⟨0,1⟩,⟨2,5⟩,⟨-27,100⟩,⟨0,1⟩)]),
  (⟨1,5⟩,⟨1,4⟩,⟨961,50000⟩,[(⟨0,1⟩,⟨1,2⟩,⟨-231,1000⟩,⟨0,1⟩)]),
  (⟨1,4⟩,⟨7,25⟩,⟨527,25000⟩,[(⟨0,1⟩,⟨14,25⟩,⟨-53,250⟩,⟨0,1⟩)]),
  (⟨7,25⟩,⟨3,10⟩,⟨89,5000⟩,[(⟨0,1⟩,⟨3,5⟩,⟨-1,5⟩,⟨0,1⟩)]),
  (⟨3,10⟩,⟨3171,10000⟩,⟨807,50000⟩,[(⟨0,1⟩,⟨3171,5000⟩,⟨-187,1000⟩,⟨0,1⟩)]),
  (⟨3171,10000⟩,⟨7,20⟩,⟨2959,100000⟩,[(⟨0,1⟩,⟨7,10⟩,⟨-37,250⟩,⟨0,1⟩)]),
  (⟨7,20⟩,⟨3,8⟩,⟨1011,100000⟩,[(⟨0,1⟩,⟨3,4⟩,⟨-61,500⟩,⟨0,1⟩)]),
  (⟨3,8⟩,⟨49,120⟩,⟨1,50000⟩,[(⟨0,1⟩,⟨49,60⟩,⟨-87,1000⟩,⟨0,1⟩)])]

theorem okCrossHalf : checkV parCrossHalf dataCrossHalf = true := by decide +kernel

def parCrossOne : Factors := ⟨⟨1,1⟩,⟨1,1⟩,⟨1,1⟩,⟨1,1⟩,⟨0,1⟩,⟨1,1⟩,⟨13,20⟩,⟨3,20⟩,⟨63,400⟩,false,false⟩

def dataCrossOne : Table := [
  (⟨0,1⟩,⟨1,10⟩,⟨68,3125⟩,[(⟨0,1⟩,⟨1,5⟩,⟨-1,2⟩,⟨0,1⟩)]),
  (⟨1,10⟩,⟨1,5⟩,⟨2723,100000⟩,[(⟨0,1⟩,⟨2,5⟩,⟨-1,2⟩,⟨0,1⟩)]),
  (⟨1,5⟩,⟨1,4⟩,⟨777,20000⟩,[(⟨0,1⟩,⟨1,2⟩,⟨-1,2⟩,⟨0,1⟩)]),
  (⟨1,4⟩,⟨7,25⟩,⟨2021,50000⟩,[(⟨0,1⟩,⟨14,25⟩,⟨-1,2⟩,⟨0,1⟩)]),
  (⟨7,25⟩,⟨29,100⟩,⟨263,10000⟩,[(⟨0,1⟩,⟨29,50⟩,⟨-1,2⟩,⟨0,1⟩)]),
  (⟨29,100⟩,⟨3,10⟩,⟨683,25000⟩,[(⟨0,1⟩,⟨3,5⟩,⟨-1,2⟩,⟨0,1⟩)]),
  (⟨3,10⟩,⟨3171,10000⟩,⟨3429,100000⟩,[(⟨0,1⟩,⟨3171,5000⟩,⟨-1,2⟩,⟨0,1⟩)]),
  (⟨3171,10000⟩,⟨6671,20000⟩,⟨1,32⟩,[(⟨0,1⟩,⟨6671,10000⟩,⟨-1,2⟩,⟨0,1⟩)]),
  (⟨6671,20000⟩,⟨7,20⟩,⟨2611,100000⟩,[(⟨0,1⟩,⟨7,10⟩,⟨-1,2⟩,⟨0,1⟩)]),
  (⟨7,20⟩,⟨3,8⟩,⟨1233,50000⟩,[(⟨0,1⟩,⟨3,4⟩,⟨-357,1000⟩,⟨0,1⟩)]),
  (⟨3,8⟩,⟨49,120⟩,⟨69,6250⟩,[(⟨0,1⟩,⟨49,60⟩,⟨-319,1000⟩,⟨0,1⟩)])]

theorem okCrossOne : checkV parCrossOne dataCrossOne = true := by decide +kernel

def parCrossTop : Factors := ⟨⟨33,20⟩,⟨0,1⟩,⟨1,1⟩,⟨1,1⟩,⟨0,1⟩,⟨1,1⟩,⟨13,20⟩,⟨3,20⟩,⟨63,400⟩,false,false⟩

def dataCrossTop : Table := [
  (⟨0,1⟩,⟨1,10⟩,⟨9449,100000⟩,[(⟨0,1⟩,⟨1,5⟩,⟨-1,2⟩,⟨31,100⟩)]),
  (⟨1,10⟩,⟨1,5⟩,⟨16727,100000⟩,[(⟨0,1⟩,⟨2,5⟩,⟨-1,2⟩,⟨83,200⟩)]),
  (⟨1,5⟩,⟨9,40⟩,⟨8551,100000⟩,[(⟨0,1⟩,⟨9,20⟩,⟨-1,2⟩,⟨209,500⟩)]),
  (⟨9,40⟩,⟨1,4⟩,⟨8983,100000⟩,[(⟨0,1⟩,⟨1,2⟩,⟨-1,2⟩,⟨419,1000⟩)]),
  (⟨1,4⟩,⟨53,200⟩,⟨3827,50000⟩,[(⟨0,1⟩,⟨53,100⟩,⟨-1,2⟩,⟨21,50⟩)]),
  (⟨53,200⟩,⟨7,25⟩,⟨1861,25000⟩,[(⟨0,1⟩,⟨7,25⟩,⟨-1,2⟩,⟨61,250⟩),(⟨7,25⟩,⟨14,25⟩,⟨-1,2⟩,⟨421,1000⟩)]),
  (⟨7,25⟩,⟨57,200⟩,⟨6013,100000⟩,[(⟨0,1⟩,⟨57,200⟩,⟨-1,2⟩,⟨6,25⟩),(⟨57,200⟩,⟨57,100⟩,⟨-1,2⟩,⟨421,1000⟩)]),
  (⟨57,200⟩,⟨29,100⟩,⟨2941,50000⟩,[(⟨0,1⟩,⟨29,100⟩,⟨-1,2⟩,⟨18,125⟩),(⟨29,100⟩,⟨29,50⟩,⟨-1,2⟩,⟨211,500⟩)]),
  (⟨29,100⟩,⟨59,200⟩,⟨1147,20000⟩,[(⟨0,1⟩,⟨59,200⟩,⟨-1,2⟩,⟨69,500⟩),(⟨59,200⟩,⟨177,400⟩,⟨-1,2⟩,⟨327,1000⟩),(⟨177,400⟩,⟨59,100⟩,⟨-1,2⟩,⟨211,500⟩)]),
  (⟨59,200⟩,⟨3,10⟩,⟨1393,25000⟩,[(⟨0,1⟩,⟨3,10⟩,⟨-1,2⟩,⟨131,1000⟩),(⟨3,10⟩,⟨9,20⟩,⟨-1,2⟩,⟨13,40⟩),(⟨9,20⟩,⟨3,5⟩,⟨-1,2⟩,⟨211,500⟩)]),
  (⟨3,10⟩,⟨12171,40000⟩,⟨5327,100000⟩,[(⟨0,1⟩,⟨12171,40000⟩,⟨-1,2⟩,⟨63,500⟩),(⟨12171,40000⟩,⟨36513,80000⟩,⟨-1,2⟩,⟨81,250⟩),(⟨36513,80000⟩,⟨12171,20000⟩,⟨-1,2⟩,⟨423,1000⟩)]),
  (⟨12171,40000⟩,⟨6171,20000⟩,⟨2583,50000⟩,[(⟨0,1⟩,⟨6171,20000⟩,⟨-1,2⟩,⟨121,1000⟩),(⟨6171,20000⟩,⟨18513,40000⟩,⟨-1,2⟩,⟨34,125⟩),(⟨18513,40000⟩,⟨6171,10000⟩,⟨-1,2⟩,⟨373,1000⟩)]),
  (⟨6171,20000⟩,⟨12513,40000⟩,⟨1249,25000⟩,[(⟨0,1⟩,⟨12513,40000⟩,⟨-1,2⟩,⟨29,250⟩),(⟨12513,40000⟩,⟨37539,80000⟩,⟨-1,2⟩,⟨27,100⟩),(⟨37539,80000⟩,⟨87591,160000⟩,⟨-1,2⟩,⟨373,1000⟩),(⟨87591,160000⟩,⟨12513,20000⟩,⟨-1,2⟩,⟨53,125⟩)]),
  (⟨12513,40000⟩,⟨25197,80000⟩,⟨4629,100000⟩,[(⟨0,1⟩,⟨25197,160000⟩,⟨-1,2⟩,⟨61,1000⟩),(⟨25197,160000⟩,⟨25197,80000⟩,⟨-1,2⟩,⟨33,200⟩),(⟨25197,80000⟩,⟨75591,160000⟩,⟨-1,2⟩,⟨269,1000⟩),(⟨75591,160000⟩,⟨176379,320000⟩,⟨-1,2⟩,⟨93,250⟩),(⟨176379,320000⟩,⟨25197,40000⟩,⟨-1,2⟩,⟨53,125⟩)]),
  (⟨25197,80000⟩,⟨3171,10000⟩,⟨2673,50000⟩,[(⟨0,1⟩,⟨3171,20000⟩,⟨-1,2⟩,⟨29,500⟩),(⟨3171,20000⟩,⟨3171,10000⟩,⟨-1,2⟩,⟨163,1000⟩),(⟨3171,10000⟩,⟨9513,20000⟩,⟨-1,2⟩,⟨267,1000⟩),(⟨9513,20000⟩,⟨22197,40000⟩,⟨-1,2⟩,⟨173,500⟩),(⟨22197,40000⟩,⟨3171,5000⟩,⟨-1,2⟩,⟨199,500⟩)]),
  (⟨3171,10000⟩,⟨101801,320000⟩,⟨167,3125⟩,[(⟨0,1⟩,⟨101801,640000⟩,⟨-1,2⟩,⟨7,125⟩),(⟨101801,640000⟩,⟨101801,320000⟩,⟨-1,2⟩,⟨161,1000⟩),(⟨101801,320000⟩,⟨305403,640000⟩,⟨-1,2⟩,⟨133,500⟩),(⟨305403,640000⟩,⟨712607,1280000⟩,⟨-1,2⟩,⟨69,200⟩),(⟨712607,1280000⟩,⟨101801,160000⟩,⟨-1,2⟩,⟨199,500⟩)]),
  (⟨101801,320000⟩,⟨10213,32000⟩,⟨4299,100000⟩,[(⟨0,1⟩,⟨10213,64000⟩,⟨-1,2⟩,⟨13,250⟩),(⟨10213,64000⟩,⟨10213,32000⟩,⟨-1,2⟩,⟨79,500⟩),(⟨10213,32000⟩,⟨30639,64000⟩,⟨-1,2⟩,⟨33,125⟩),(⟨30639,64000⟩,⟨71491,128000⟩,⟨-1,2⟩,⟨43,125⟩),(⟨71491,128000⟩,⟨10213,16000⟩,⟨-1,2⟩,⟨397,1000⟩)]),
  (⟨10213,32000⟩,⟨25697,80000⟩,⟨271,6250⟩,[(⟨0,1⟩,⟨25697,160000⟩,⟨-1,2⟩,⟨23,500⟩),(⟨25697,160000⟩,⟨25697,80000⟩,⟨-1,2⟩,⟨153,1000⟩),(⟨25697,80000⟩,⟨77091,160000⟩,⟨-1,2⟩,⟨261,1000⟩),(⟨77091,160000⟩,⟨179879,320000⟩,⟨-1,2⟩,⟨171,500⟩),(⟨179879,320000⟩,⟨25697,40000⟩,⟨-1,2⟩,⟨99,250⟩)]),
  (⟨25697,80000⟩,⟨13013,40000⟩,⟨551,12500⟩,[(⟨0,1⟩,⟨13013,80000⟩,⟨-1,2⟩,⟨17,500⟩),(⟨13013,80000⟩,⟨13013,40000⟩,⟨-1,2⟩,⟨18,125⟩),(⟨13013,40000⟩,⟨39039,80000⟩,⟨-1,2⟩,⟨51,200⟩),(⟨39039,80000⟩,⟨91091,160000⟩,⟨-1,2⟩,⟨169,500⟩),(⟨91091,160000⟩,⟨13013,20000⟩,⟨-1,2⟩,⟨197,500⟩)]),
  (⟨13013,40000⟩,⟨5271,16000⟩,⟨421,10000⟩,[(⟨0,1⟩,⟨5271,32000⟩,⟨-1,2⟩,⟨17,1000⟩),(⟨5271,32000⟩,⟨5271,16000⟩,⟨-1,2⟩,⟨33,250⟩),(⟨5271,16000⟩,⟨15813,32000⟩,⟨-1,2⟩,⟨247,1000⟩),(⟨15813,32000⟩,⟨36897,64000⟩,⟨-1,2⟩,⟨83,250⟩),(⟨36897,64000⟩,⟨5271,8000⟩,⟨-1,2⟩,⟨39,100⟩)]),
  (⟨5271,16000⟩,⟨6671,20000⟩,⟨4013,100000⟩,[(⟨0,1⟩,⟨6671,40000⟩,⟨-1,2⟩,⟨1,1000⟩),(⟨6671,40000⟩,⟨6671,20000⟩,⟨-1,2⟩,⟨3,25⟩),(⟨6671,20000⟩,⟨20013,40000⟩,⟨-1,2⟩,⟨119,500⟩),(⟨20013,40000⟩,⟨46697,80000⟩,⟨-1,2⟩,⟨327,1000⟩),(⟨46697,80000⟩,⟨6671,10000⟩,⟨-1,2⟩,⟨193,500⟩)]),
  (⟨6671,20000⟩,⟨13671,40000⟩,⟨1033,25000⟩,[(⟨0,1⟩,⟨13671,80000⟩,⟨-487,1000⟩,⟨0,1⟩),(⟨13671,80000⟩,⟨13671,40000⟩,⟨-1,2⟩,⟨51,500⟩),(⟨13671,40000⟩,⟨13671,32000⟩,⟨-1,2⟩,⟨49,250⟩),(⟨13671,32000⟩,⟨41013,80000⟩,⟨-1,2⟩,⟨129,500⟩),(⟨41013,80000⟩,⟨95697,160000⟩,⟨-1,2⟩,⟨8,25⟩),(⟨95697,160000⟩,⟨41013,64000⟩,⟨-1,2⟩,⟨367,1000⟩),(⟨41013,64000⟩,⟨13671,20000⟩,⟨-1,2⟩,⟨199,500⟩)]),
  (⟨13671,40000⟩,⟨7,20⟩,⟨37,1000⟩,[(⟨0,1⟩,⟨7,40⟩,⟨-229,500⟩,⟨0,1⟩),(⟨7,40⟩,⟨7,20⟩,⟨-1,2⟩,⟨39,500⟩),(⟨7,20⟩,⟨7,16⟩,⟨-1,2⟩,⟨177,1000⟩),(⟨7,16⟩,⟨21,40⟩,⟨-1,2⟩,⟨61,250⟩),(⟨21,40⟩,⟨49,80⟩,⟨-1,2⟩,⟨31,100⟩),(⟨49,80⟩,⟨21,32⟩,⟨-1,2⟩,⟨9,25⟩),(⟨21,32⟩,⟨7,10⟩,⟨-1,2⟩,⟨393,1000⟩)]),
  (⟨7,20⟩,⟨57,160⟩,⟨1537,50000⟩,[(⟨0,1⟩,⟨57,320⟩,⟨-87,200⟩,⟨0,1⟩),(⟨57,320⟩,⟨57,160⟩,⟨-1,2⟩,⟨7,125⟩),(⟨57,160⟩,⟨171,320⟩,⟨-1,2⟩,⟨49,250⟩),(⟨171,320⟩,⟨399,640⟩,⟨-1,2⟩,⟨301,1000⟩),(⟨399,640⟩,⟨57,80⟩,⟨-1,2⟩,⟨371,1000⟩)]),
  (⟨57,160⟩,⟨29,80⟩,⟨531,20000⟩,[(⟨0,1⟩,⟨29,160⟩,⟨-413,1000⟩,⟨0,1⟩),(⟨29,160⟩,⟨29,80⟩,⟨-1,2⟩,⟨19,500⟩),(⟨29,80⟩,⟨87,160⟩,⟨-1,2⟩,⟨23,125⟩),(⟨87,160⟩,⟨203,320⟩,⟨-1,2⟩,⟨147,500⟩),(⟨203,320⟩,⟨29,40⟩,⟨-1,2⟩,⟨367,1000⟩)]),
  (⟨29,80⟩,⟨3,8⟩,⟨1293,50000⟩,[(⟨0,1⟩,⟨3,32⟩,⟨-33,100⟩,⟨0,1⟩),(⟨3,32⟩,⟨3,16⟩,⟨-407,1000⟩,⟨0,1⟩),(⟨3,16⟩,⟨9,32⟩,⟨-121,250⟩,⟨0,1⟩),(⟨9,32⟩,⟨3,8⟩,⟨-1,2⟩,⟨13,250⟩),(⟨3,8⟩,⟨15,32⟩,⟨-1,2⟩,⟨131,1000⟩),(⟨15,32⟩,⟨9,16⟩,⟨-1,2⟩,⟨209,1000⟩),(⟨9,16⟩,⟨21,32⟩,⟨-1,2⟩,⟨36,125⟩),(⟨21,32⟩,⟨45,64⟩,⟨-1,2⟩,⟨347,1000⟩),(⟨45,64⟩,⟨3,4⟩,⟨-1,2⟩,⟨193,500⟩)]),
  (⟨3,8⟩,⟨23,60⟩,⟨153,12500⟩,[(⟨0,1⟩,⟨23,240⟩,⟨-257,1000⟩,⟨0,1⟩),(⟨23,240⟩,⟨23,120⟩,⟨-379,1000⟩,⟨0,1⟩),(⟨23,120⟩,⟨23,60⟩,⟨-1,2⟩,⟨0,1⟩),(⟨23,60⟩,⟨23,40⟩,⟨-1,2⟩,⟨3,20⟩),(⟨23,40⟩,⟨161,240⟩,⟨-1,2⟩,⟨69,250⟩),(⟨161,240⟩,⟨23,30⟩,⟨-1,2⟩,⟨9,25⟩)]),
  (⟨23,60⟩,⟨47,120⟩,⟨19,5000⟩,[(⟨0,1⟩,⟨47,480⟩,⟨-223,1000⟩,⟨0,1⟩),(⟨47,480⟩,⟨47,240⟩,⟨-351,1000⟩,⟨0,1⟩),(⟨47,240⟩,⟨47,120⟩,⟨-12,25⟩,⟨0,1⟩),(⟨47,120⟩,⟨47,80⟩,⟨-1,2⟩,⟨17,125⟩),(⟨47,80⟩,⟨329,480⟩,⟨-1,2⟩,⟨27,100⟩),(⟨329,480⟩,⟨47,60⟩,⟨-1,2⟩,⟨179,500⟩)]),
  (⟨47,120⟩,⟨2,5⟩,⟨1,50000⟩,[(⟨0,1⟩,⟨1,10⟩,⟨-47,250⟩,⟨0,1⟩),(⟨1,10⟩,⟨1,5⟩,⟨-81,250⟩,⟨0,1⟩),(⟨1,5⟩,⟨2,5⟩,⟨-459,1000⟩,⟨0,1⟩),(⟨2,5⟩,⟨3,5⟩,⟨-1,2⟩,⟨123,1000⟩),(⟨3,5⟩,⟨7,10⟩,⟨-1,2⟩,⟨33,125⟩),(⟨7,10⟩,⟨4,5⟩,⟨-1,2⟩,⟨357,1000⟩)]),
  (⟨2,5⟩,⟨97,240⟩,⟨1,50000⟩,[(⟨0,1⟩,⟨97,960⟩,⟨-171,1000⟩,⟨0,1⟩),(⟨97,960⟩,⟨97,480⟩,⟨-263,1000⟩,⟨0,1⟩),(⟨97,480⟩,⟨97,240⟩,⟨-449,1000⟩,⟨0,1⟩),(⟨97,240⟩,⟨97,160⟩,⟨-1,2⟩,⟨111,1000⟩),(⟨97,160⟩,⟨97,120⟩,⟨-1,2⟩,⟨153,500⟩)]),
  (⟨97,240⟩,⟨13,32⟩,⟨1,50000⟩,[(⟨0,1⟩,⟨13,128⟩,⟨-81,500⟩,⟨0,1⟩),(⟨13,128⟩,⟨13,64⟩,⟨-32,125⟩,⟨0,1⟩),(⟨13,64⟩,⟨13,32⟩,⟨-443,1000⟩,⟨0,1⟩),(⟨13,32⟩,⟨39,64⟩,⟨-1,2⟩,⟨21,200⟩),(⟨39,64⟩,⟨13,16⟩,⟨-1,2⟩,⟨38,125⟩)]),
  (⟨13,32⟩,⟨391,960⟩,⟨1,50000⟩,[(⟨0,1⟩,⟨391,3840⟩,⟨-79,500⟩,⟨0,1⟩),(⟨391,3840⟩,⟨391,1920⟩,⟨-63,250⟩,⟨0,1⟩),(⟨391,1920⟩,⟨391,960⟩,⟨-441,1000⟩,⟨0,1⟩),(⟨391,960⟩,⟨391,640⟩,⟨-1,2⟩,⟨103,1000⟩),(⟨391,640⟩,⟨391,480⟩,⟨-1,2⟩,⟨303,1000⟩)]),
  (⟨391,960⟩,⟨49,120⟩,⟨1,50000⟩,[(⟨0,1⟩,⟨49,480⟩,⟨-153,1000⟩,⟨0,1⟩),(⟨49,480⟩,⟨49,240⟩,⟨-31,125⟩,⟨0,1⟩),(⟨49,240⟩,⟨49,120⟩,⟨-219,500⟩,⟨0,1⟩),(⟨49,120⟩,⟨49,80⟩,⟨-1,2⟩,⟨101,1000⟩),(⟨49,80⟩,⟨49,60⟩,⟨-1,2⟩,⟨151,500⟩)])]

theorem okCrossTop : checkV parCrossTop dataCrossTop = true := by decide +kernel

end Arbor.HighRow.Mesh
end

section
namespace Arbor.HighRow.Mesh

def parOneHalf : Factors := ⟨⟨1,2⟩,⟨1,1⟩,⟨2,1⟩,⟨67,50⟩,⟨0,1⟩,⟨1,1⟩,⟨11,20⟩,⟨0,1⟩,⟨11,60⟩,true,false⟩

def dataOneHalf : Table := [
  (⟨0,1⟩,⟨1,10⟩,⟨3027,100000⟩,[(⟨0,1⟩,⟨1,5⟩,⟨-91,250⟩,⟨0,1⟩)]),
  (⟨1,10⟩,⟨1,5⟩,⟨2551,50000⟩,[(⟨0,1⟩,⟨2,5⟩,⟨-259,1000⟩,⟨0,1⟩)]),
  (⟨1,5⟩,⟨1,4⟩,⟨163,6250⟩,[(⟨0,1⟩,⟨1,2⟩,⟨-217,1000⟩,⟨0,1⟩)]),
  (⟨1,4⟩,⟨7,25⟩,⟨2779,100000⟩,[(⟨0,1⟩,⟨14,25⟩,⟨-49,250⟩,⟨0,1⟩)]),
  (⟨7,25⟩,⟨3,10⟩,⟨2819,100000⟩,[(⟨0,1⟩,⟨3,5⟩,⟨-23,125⟩,⟨0,1⟩)]),
  (⟨3,10⟩,⟨3171,10000⟩,⟨139,5000⟩,[(⟨0,1⟩,⟨3171,5000⟩,⟨-177,1000⟩,⟨0,1⟩)]),
  (⟨3171,10000⟩,⟨7,20⟩,⟨7111,100000⟩,[(⟨0,1⟩,⟨7,10⟩,⟨-29,200⟩,⟨0,1⟩)]),
  (⟨7,20⟩,⟨3,8⟩,⟨2079,25000⟩,[(⟨0,1⟩,⟨3,4⟩,⟨-59,500⟩,⟨0,1⟩)]),
  (⟨3,8⟩,⟨47,120⟩,⟨11,125⟩,[(⟨0,1⟩,⟨47,60⟩,⟨-101,1000⟩,⟨0,1⟩)]),
  (⟨47,120⟩,⟨49,120⟩,⟨2629,25000⟩,[(⟨0,1⟩,⟨49,60⟩,⟨-83,1000⟩,⟨0,1⟩)])]

theorem okOneHalf : checkV parOneHalf dataOneHalf = true := by decide +kernel

def parOneOne : Factors := ⟨⟨1,1⟩,⟨1,1⟩,⟨2,1⟩,⟨67,50⟩,⟨0,1⟩,⟨1,1⟩,⟨11,20⟩,⟨0,1⟩,⟨11,60⟩,true,false⟩

def dataOneOne : Table := [
  (⟨0,1⟩,⟨1,10⟩,⟨1063,25000⟩,[(⟨0,1⟩,⟨1,5⟩,⟨-1,2⟩,⟨0,1⟩)]),
  (⟨1,10⟩,⟨1,5⟩,⟨1501,50000⟩,[(⟨0,1⟩,⟨2,5⟩,⟨-1,2⟩,⟨0,1⟩)]),
  (⟨1,5⟩,⟨1,4⟩,⟨3743,100000⟩,[(⟨0,1⟩,⟨1,2⟩,⟨-1,2⟩,⟨0,1⟩)]),
  (⟨1,4⟩,⟨7,25⟩,⟨589,12500⟩,[(⟨0,1⟩,⟨14,25⟩,⟨-1,2⟩,⟨0,1⟩)]),
  (⟨7,25⟩,⟨29,100⟩,⟨489,12500⟩,[(⟨0,1⟩,⟨29,50⟩,⟨-1,2⟩,⟨0,1⟩)]),
  (⟨29,100⟩,⟨3,10⟩,⟨4039,100000⟩,[(⟨0,1⟩,⟨3,5⟩,⟨-1,2⟩,⟨0,1⟩)]),
  (⟨3,10⟩,⟨3171,10000⟩,⟨919,20000⟩,[(⟨0,1⟩,⟨3171,5000⟩,⟨-1,2⟩,⟨0,1⟩)]),
  (⟨3171,10000⟩,⟨6671,20000⟩,⟨4343,100000⟩,[(⟨0,1⟩,⟨6671,10000⟩,⟨-99,200⟩,⟨0,1⟩)]),
  (⟨6671,20000⟩,⟨7,20⟩,⟨771,20000⟩,[(⟨0,1⟩,⟨7,10⟩,⟨-61,125⟩,⟨0,1⟩)]),
  (⟨7,20⟩,⟨3,8⟩,⟨3553,100000⟩,[(⟨0,1⟩,⟨3,4⟩,⟨-69,200⟩,⟨0,1⟩)]),
  (⟨3,8⟩,⟨47,120⟩,⟨1341,100000⟩,[(⟨0,1⟩,⟨47,60⟩,⟨-43,250⟩,⟨0,1⟩)]),
  (⟨47,120⟩,⟨49,120⟩,⟨141,4000⟩,[(⟨0,1⟩,⟨49,60⟩,⟨-67,500⟩,⟨0,1⟩)])]

theorem okOneOne : checkV parOneOne dataOneOne = true := by decide +kernel

def parOneTop : Factors := ⟨⟨33,20⟩,⟨0,1⟩,⟨2,1⟩,⟨67,50⟩,⟨0,1⟩,⟨1,1⟩,⟨11,20⟩,⟨0,1⟩,⟨11,60⟩,true,false⟩

def dataOneTop : Table := [
  (⟨0,1⟩,⟨1,10⟩,⟨1129,12500⟩,[(⟨0,1⟩,⟨1,5⟩,⟨-1,2⟩,⟨13,200⟩)]),
  (⟨1,10⟩,⟨1,5⟩,⟨13281,100000⟩,[(⟨0,1⟩,⟨2,5⟩,⟨-1,2⟩,⟨133,500⟩)]),
  (⟨1,5⟩,⟨1,4⟩,⟨1149,10000⟩,[(⟨0,1⟩,⟨1,2⟩,⟨-1,2⟩,⟨37,125⟩)]),
  (⟨1,4⟩,⟨53,200⟩,⟨8391,100000⟩,[(⟨0,1⟩,⟨53,100⟩,⟨-1,2⟩,⟨303,1000⟩)]),
  (⟨53,200⟩,⟨7,25⟩,⟨8291,100000⟩,[(⟨0,1⟩,⟨14,25⟩,⟨-1,2⟩,⟨311,1000⟩)]),
  (⟨7,25⟩,⟨29,100⟩,⟨3819,50000⟩,[(⟨0,1⟩,⟨29,50⟩,⟨-1,2⟩,⟨79,250⟩)]),
  (⟨29,100⟩,⟨3,10⟩,⟨3699,50000⟩,[(⟨0,1⟩,⟨3,10⟩,⟨-1,2⟩,⟨8,125⟩),(⟨3,10⟩,⟨3,5⟩,⟨-1,2⟩,⟨8,25⟩)]),
  (⟨3,10⟩,⟨6171,20000⟩,⟨3497,50000⟩,[(⟨0,1⟩,⟨6171,20000⟩,⟨-1,2⟩,⟨59,1000⟩),(⟨6171,20000⟩,⟨6171,10000⟩,⟨-1,2⟩,⟨13,40⟩)]),
  (⟨6171,20000⟩,⟨3171,10000⟩,⟨669,10000⟩,[(⟨0,1⟩,⟨3171,10000⟩,⟨-1,2⟩,⟨53,1000⟩),(⟨3171,10000⟩,⟨3171,5000⟩,⟨-1,2⟩,⟨329,1000⟩)]),
  (⟨3171,10000⟩,⟨13013,40000⟩,⟨6319,100000⟩,[(⟨0,1⟩,⟨13013,40000⟩,⟨-1,2⟩,⟨0,1⟩),(⟨13013,40000⟩,⟨13013,20000⟩,⟨-1,2⟩,⟨83,250⟩)]),
  (⟨13013,40000⟩,⟨6671,20000⟩,⟨297,5000⟩,[(⟨0,1⟩,⟨6671,20000⟩,⟨-1,2⟩,⟨0,1⟩),(⟨6671,20000⟩,⟨6671,10000⟩,⟨-1,2⟩,⟨327,1000⟩)]),
  (⟨6671,20000⟩,⟨13671,40000⟩,⟨1387,25000⟩,[(⟨0,1⟩,⟨13671,40000⟩,⟨-417,1000⟩,⟨0,1⟩),(⟨13671,40000⟩,⟨13671,20000⟩,⟨-1,2⟩,⟨323,1000⟩)]),
  (⟨13671,40000⟩,⟨7,20⟩,⟨1281,25000⟩,[(⟨0,1⟩,⟨7,20⟩,⟨-48,125⟩,⟨0,1⟩),(⟨7,20⟩,⟨7,10⟩,⟨-1,2⟩,⟨8,25⟩)]),
  (⟨7,20⟩,⟨29,80⟩,⟨97,2000⟩,[(⟨0,1⟩,⟨29,80⟩,⟨-167,500⟩,⟨0,1⟩),(⟨29,80⟩,⟨87,160⟩,⟨-1,2⟩,⟨33,250⟩),(⟨87,160⟩,⟨29,40⟩,⟨-1,2⟩,⟨161,500⟩)]),
  (⟨29,80⟩,⟨3,8⟩,⟨3927,100000⟩,[(⟨0,1⟩,⟨3,8⟩,⟨-283,1000⟩,⟨0,1⟩),(⟨3,8⟩,⟨9,16⟩,⟨-1,2⟩,⟨57,500⟩),(⟨9,16⟩,⟨3,4⟩,⟨-1,2⟩,⟨161,500⟩)]),
  (⟨3,8⟩,⟨23,60⟩,⟨1319,50000⟩,[(⟨0,1⟩,⟨23,60⟩,⟨-31,125⟩,⟨0,1⟩),(⟨23,60⟩,⟨23,30⟩,⟨-1,2⟩,⟨49,500⟩)]),
  (⟨23,60⟩,⟨47,120⟩,⟨357,20000⟩,[(⟨0,1⟩,⟨47,120⟩,⟨-107,500⟩,⟨0,1⟩),(⟨47,120⟩,⟨47,60⟩,⟨-1,2⟩,⟨11,125⟩)]),
  (⟨47,120⟩,⟨2,5⟩,⟨417,50000⟩,[(⟨0,1⟩,⟨2,5⟩,⟨-179,1000⟩,⟨0,1⟩),(⟨2,5⟩,⟨4,5⟩,⟨-1,2⟩,⟨39,500⟩)]),
  (⟨2,5⟩,⟨97,240⟩,⟨1,50000⟩,[(⟨0,1⟩,⟨97,240⟩,⟨-81,500⟩,⟨0,1⟩),(⟨97,240⟩,⟨97,120⟩,⟨-1,2⟩,⟨17,250⟩)]),
  (⟨97,240⟩,⟨49,120⟩,⟨1,50000⟩,[(⟨0,1⟩,⟨49,120⟩,⟨-18,125⟩,⟨0,1⟩),(⟨49,120⟩,⟨49,60⟩,⟨-1,2⟩,⟨8,125⟩)])]

theorem okOneTop : checkV parOneTop dataOneTop = true := by decide +kernel

def parMatchHalf : Factors := ⟨⟨1,2⟩,⟨1,1⟩,⟨2,1⟩,⟨67,50⟩,⟨0,1⟩,⟨0,1⟩,⟨11,20⟩,⟨0,1⟩,⟨0,1⟩,true,false⟩

def dataMatchHalf : Table := [
  (⟨0,1⟩,⟨1,10⟩,⟨3027,100000⟩,[(⟨0,1⟩,⟨1,5⟩,⟨-9,20⟩,⟨0,1⟩)]),
  (⟨1,10⟩,⟨1,5⟩,⟨2551,50000⟩,[(⟨0,1⟩,⟨2,5⟩,⟨-17,40⟩,⟨0,1⟩)]),
  (⟨1,5⟩,⟨1,4⟩,⟨163,6250⟩,[(⟨0,1⟩,⟨1,2⟩,⟨-421,1000⟩,⟨0,1⟩)]),
  (⟨1,4⟩,⟨7,25⟩,⟨2779,100000⟩,[(⟨0,1⟩,⟨14,25⟩,⟨-211,500⟩,⟨0,1⟩)]),
  (⟨7,25⟩,⟨3,10⟩,⟨2819,100000⟩,[(⟨0,1⟩,⟨3,5⟩,⟨-53,125⟩,⟨0,1⟩)]),
  (⟨3,10⟩,⟨3171,10000⟩,⟨139,5000⟩,[(⟨0,1⟩,⟨3171,5000⟩,⟨-213,500⟩,⟨0,1⟩)]),
  (⟨3171,10000⟩,⟨6671,20000⟩,⟨371,10000⟩,[(⟨0,1⟩,⟨6671,10000⟩,⟨-429,1000⟩,⟨0,1⟩)]),
  (⟨6671,20000⟩,⟨7,20⟩,⟨1249,25000⟩,[(⟨0,1⟩,⟨7,10⟩,⟨-433,1000⟩,⟨0,1⟩)]),
  (⟨7,20⟩,⟨3,8⟩,⟨2079,25000⟩,[(⟨0,1⟩,⟨3,4⟩,⟨-11,25⟩,⟨0,1⟩)]),
  (⟨3,8⟩,⟨47,120⟩,⟨11,125⟩,[(⟨0,1⟩,⟨47,60⟩,⟨-89,200⟩,⟨0,1⟩)]),
  (⟨47,120⟩,⟨49,120⟩,⟨2629,25000⟩,[(⟨0,1⟩,⟨49,60⟩,⟨-113,250⟩,⟨0,1⟩)])]

theorem okMatchHalf : checkV parMatchHalf dataMatchHalf = true := by decide +kernel

def parMatchOne : Factors := ⟨⟨1,1⟩,⟨1,1⟩,⟨2,1⟩,⟨67,50⟩,⟨0,1⟩,⟨0,1⟩,⟨11,20⟩,⟨0,1⟩,⟨0,1⟩,true,false⟩

def dataMatchOne : Table := [
  (⟨0,1⟩,⟨1,10⟩,⟨1063,25000⟩,[(⟨0,1⟩,⟨1,5⟩,⟨-1,2⟩,⟨0,1⟩)]),
  (⟨1,10⟩,⟨1,5⟩,⟨1501,50000⟩,[(⟨0,1⟩,⟨2,5⟩,⟨-1,2⟩,⟨2,125⟩)]),
  (⟨1,5⟩,⟨1,4⟩,⟨3743,100000⟩,[(⟨0,1⟩,⟨1,2⟩,⟨-1,2⟩,⟨109,1000⟩)]),
  (⟨1,4⟩,⟨7,25⟩,⟨589,12500⟩,[(⟨0,1⟩,⟨14,25⟩,⟨-1,2⟩,⟨157,1000⟩)]),
  (⟨7,25⟩,⟨29,100⟩,⟨489,12500⟩,[(⟨0,1⟩,⟨29,50⟩,⟨-1,2⟩,⟨173,1000⟩)]),
  (⟨29,100⟩,⟨3,10⟩,⟨4039,100000⟩,[(⟨0,1⟩,⟨3,5⟩,⟨-1,2⟩,⟨47,250⟩)]),
  (⟨3,10⟩,⟨3171,10000⟩,⟨919,20000⟩,[(⟨0,1⟩,⟨3171,5000⟩,⟨-1,2⟩,⟨107,500⟩)]),
  (⟨3171,10000⟩,⟨6671,20000⟩,⟨4343,100000⟩,[(⟨0,1⟩,⟨6671,10000⟩,⟨-1,2⟩,⟨47,200⟩)]),
  (⟨6671,20000⟩,⟨7,20⟩,⟨771,20000⟩,[(⟨0,1⟩,⟨7,10⟩,⟨-1,2⟩,⟨243,1000⟩)]),
  (⟨7,20⟩,⟨3,8⟩,⟨3553,100000⟩,[(⟨0,1⟩,⟨3,4⟩,⟨-1,2⟩,⟨267,1000⟩)]),
  (⟨3,8⟩,⟨47,120⟩,⟨1341,100000⟩,[(⟨0,1⟩,⟨47,60⟩,⟨-1,2⟩,⟨139,500⟩)]),
  (⟨47,120⟩,⟨49,120⟩,⟨141,4000⟩,[(⟨0,1⟩,⟨49,60⟩,⟨-1,2⟩,⟨299,1000⟩)])]

theorem okMatchOne : checkV parMatchOne dataMatchOne = true := by decide +kernel

def parMatchTop : Factors := ⟨⟨33,20⟩,⟨0,1⟩,⟨2,1⟩,⟨67,50⟩,⟨0,1⟩,⟨0,1⟩,⟨11,20⟩,⟨0,1⟩,⟨0,1⟩,true,false⟩

def dataMatchTop : Table := [
  (⟨0,1⟩,⟨1,10⟩,⟨1129,12500⟩,[(⟨0,1⟩,⟨1,5⟩,⟨-1,2⟩,⟨69,250⟩)]),
  (⟨1,10⟩,⟨1,5⟩,⟨13281,100000⟩,[(⟨0,1⟩,⟨2,5⟩,⟨-1,2⟩,⟨121,200⟩)]),
  (⟨1,5⟩,⟨1,4⟩,⟨1149,10000⟩,[(⟨0,1⟩,⟨1,2⟩,⟨-1,2⟩,⟨139,200⟩)]),
  (⟨1,4⟩,⟨7,25⟩,⟨9751,100000⟩,[(⟨0,1⟩,⟨14,25⟩,⟨-1,2⟩,⟨93,125⟩)]),
  (⟨7,25⟩,⟨3,10⟩,⟨8407,100000⟩,[(⟨0,1⟩,⟨3,5⟩,⟨-1,2⟩,⟨97,125⟩)]),
  (⟨3,10⟩,⟨3171,10000⟩,⟨2013,25000⟩,[(⟨0,1⟩,⟨3171,5000⟩,⟨-1,2⟩,⟨201,250⟩)]),
  (⟨3171,10000⟩,⟨13013,40000⟩,⟨6319,100000⟩,[(⟨0,1⟩,⟨13013,20000⟩,⟨-1,2⟩,⟨102,125⟩)]),
  (⟨13013,40000⟩,⟨6671,20000⟩,⟨297,5000⟩,[(⟨0,1⟩,⟨6671,10000⟩,⟨-1,2⟩,⟨41,50⟩)]),
  (⟨6671,20000⟩,⟨7,20⟩,⟨6001,100000⟩,[(⟨0,1⟩,⟨7,10⟩,⟨-1,2⟩,⟨419,500⟩)]),
  (⟨7,20⟩,⟨29,80⟩,⟨97,2000⟩,[(⟨0,1⟩,⟨29,40⟩,⟨-1,2⟩,⟨423,500⟩)]),
  (⟨29,80⟩,⟨3,8⟩,⟨3927,100000⟩,[(⟨0,1⟩,⟨3,8⟩,⟨-1,2⟩,⟨423,1000⟩),(⟨3,8⟩,⟨3,4⟩,⟨-1,2⟩,⟨859,1000⟩)]),
  (⟨3,8⟩,⟨47,120⟩,⟨2957,100000⟩,[(⟨0,1⟩,⟨47,120⟩,⟨-1,2⟩,⟨101,250⟩),(⟨47,120⟩,⟨47,60⟩,⟨-1,2⟩,⟨221,250⟩)]),
  (⟨47,120⟩,⟨49,120⟩,⟨1091,100000⟩,[(⟨0,1⟩,⟨49,120⟩,⟨-1,2⟩,⟨189,500⟩),(⟨49,120⟩,⟨49,60⟩,⟨-1,2⟩,⟨911,1000⟩)])]

theorem okMatchTop : checkV parMatchTop dataMatchTop = true := by decide +kernel

end Arbor.HighRow.Mesh
end

section
namespace Arbor.HighRow.Mesh

def parTripleHalf : Factors := ⟨⟨1,2⟩,⟨1,1⟩,⟨2,1⟩,⟨1,1⟩,⟨1,1⟩,⟨1,1⟩,⟨11,20⟩,⟨1,20⟩,⟨0,1⟩,false,false⟩

def dataTripleHalf : Table := [
  (⟨0,1⟩,⟨1,10⟩,⟨3027,100000⟩,[(⟨0,1⟩,⟨1,5⟩,⟨-53,125⟩,⟨0,1⟩)]),
  (⟨1,10⟩,⟨1,5⟩,⟨1,50000⟩,[(⟨0,1⟩,⟨2,5⟩,⟨-371,1000⟩,⟨0,1⟩)]),
  (⟨1,5⟩,⟨1,4⟩,⟨91,5000⟩,[(⟨0,1⟩,⟨1,2⟩,⟨-353,1000⟩,⟨0,1⟩)]),
  (⟨1,4⟩,⟨7,25⟩,⟨2631,100000⟩,[(⟨0,1⟩,⟨14,25⟩,⟨-173,500⟩,⟨0,1⟩)]),
  (⟨7,25⟩,⟨3,10⟩,⟨2637,100000⟩,[(⟨0,1⟩,⟨3,5⟩,⟨-171,500⟩,⟨0,1⟩)]),
  (⟨3,10⟩,⟨3171,10000⟩,⟨2619,100000⟩,[(⟨0,1⟩,⟨3171,5000⟩,⟨-339,1000⟩,⟨0,1⟩)]),
  (⟨3171,10000⟩,⟨7,20⟩,⟨4861,100000⟩,[(⟨0,1⟩,⟨7,10⟩,⟨-337,1000⟩,⟨0,1⟩)]),
  (⟨7,20⟩,⟨3,8⟩,⟨8041,100000⟩,[(⟨0,1⟩,⟨3,4⟩,⟨-42,125⟩,⟨0,1⟩)]),
  (⟨3,8⟩,⟨49,120⟩,⟨14189,100000⟩,[(⟨0,1⟩,⟨49,60⟩,⟨-339,1000⟩,⟨0,1⟩)])]

theorem okTripleHalf : checkV parTripleHalf dataTripleHalf = true := by decide +kernel

def parTripleOne : Factors := ⟨⟨1,1⟩,⟨1,1⟩,⟨2,1⟩,⟨1,1⟩,⟨1,1⟩,⟨1,1⟩,⟨11,20⟩,⟨1,20⟩,⟨0,1⟩,false,false⟩

def dataTripleOne : Table := [
  (⟨0,1⟩,⟨1,10⟩,⟨1063,25000⟩,[(⟨0,1⟩,⟨1,5⟩,⟨-1,2⟩,⟨0,1⟩)]),
  (⟨1,10⟩,⟨1,5⟩,⟨273,25000⟩,[(⟨0,1⟩,⟨2,5⟩,⟨-1,2⟩,⟨3,100⟩)]),
  (⟨1,5⟩,⟨1,4⟩,⟨3783,100000⟩,[(⟨0,1⟩,⟨1,2⟩,⟨-1,2⟩,⟨8,125⟩)]),
  (⟨1,4⟩,⟨7,25⟩,⟨1141,25000⟩,[(⟨0,1⟩,⟨14,25⟩,⟨-1,2⟩,⟨2,25⟩)]),
  (⟨7,25⟩,⟨3,10⟩,⟨2259,50000⟩,[(⟨0,1⟩,⟨3,5⟩,⟨-1,2⟩,⟨9,100⟩)]),
  (⟨3,10⟩,⟨3171,10000⟩,⟨2217,50000⟩,[(⟨0,1⟩,⟨3171,5000⟩,⟨-1,2⟩,⟨49,500⟩)]),
  (⟨3171,10000⟩,⟨7,20⟩,⟨2681,50000⟩,[(⟨0,1⟩,⟨7,10⟩,⟨-1,2⟩,⟨109,1000⟩)]),
  (⟨7,20⟩,⟨3,8⟩,⟨1769,50000⟩,[(⟨0,1⟩,⟨3,4⟩,⟨-1,2⟩,⟨101,1000⟩)]),
  (⟨3,8⟩,⟨49,120⟩,⟨2091,25000⟩,[(⟨0,1⟩,⟨49,60⟩,⟨-54,125⟩,⟨0,1⟩)])]

theorem okTripleOne : checkV parTripleOne dataTripleOne = true := by decide +kernel

def parTripleTop : Factors := ⟨⟨33,20⟩,⟨0,1⟩,⟨2,1⟩,⟨1,1⟩,⟨1,1⟩,⟨1,1⟩,⟨11,20⟩,⟨1,20⟩,⟨0,1⟩,false,false⟩

def dataTripleTop : Table := [
  (⟨0,1⟩,⟨1,10⟩,⟨1129,12500⟩,[(⟨0,1⟩,⟨1,5⟩,⟨-1,2⟩,⟨83,200⟩)]),
  (⟨1,10⟩,⟨1,5⟩,⟨14057,100000⟩,[(⟨0,1⟩,⟨2,5⟩,⟨-1,2⟩,⟨27,50⟩)]),
  (⟨1,5⟩,⟨1,4⟩,⟨11529,100000⟩,[(⟨0,1⟩,⟨1,2⟩,⟨-1,2⟩,⟨137,250⟩)]),
  (⟨1,4⟩,⟨7,25⟩,⟨4801,50000⟩,[(⟨0,1⟩,⟨14,25⟩,⟨-1,2⟩,⟨343,1000⟩)]),
  (⟨7,25⟩,⟨3,10⟩,⟨329,4000⟩,[(⟨0,1⟩,⟨3,10⟩,⟨-1,2⟩,⟨53,250⟩),(⟨3,10⟩,⟨3,5⟩,⟨-1,2⟩,⟨219,500⟩)]),
  (⟨3,10⟩,⟨3171,10000⟩,⟨1483,20000⟩,[(⟨0,1⟩,⟨3171,10000⟩,⟨-1,2⟩,⟨187,1000⟩),(⟨3171,10000⟩,⟨3171,5000⟩,⟨-1,2⟩,⟨431,1000⟩)]),
  (⟨3171,10000⟩,⟨6671,20000⟩,⟨451,6250⟩,[(⟨0,1⟩,⟨6671,40000⟩,⟨-1,2⟩,⟨91,1000⟩),(⟨6671,40000⟩,⟨6671,20000⟩,⟨-1,2⟩,⟨111,500⟩),(⟨6671,20000⟩,⟨20013,40000⟩,⟨-1,2⟩,⟨177,500⟩),(⟨20013,40000⟩,⟨46697,80000⟩,⟨-1,2⟩,⟨453,1000⟩),(⟨46697,80000⟩,⟨6671,10000⟩,⟨-1,2⟩,⟨519,1000⟩)]),
  (⟨6671,20000⟩,⟨7,20⟩,⟨237,4000⟩,[(⟨0,1⟩,⟨7,20⟩,⟨-1,2⟩,⟨19,200⟩),(⟨7,20⟩,⟨21,40⟩,⟨-1,2⟩,⟨159,500⟩),(⟨21,40⟩,⟨7,10⟩,⟨-1,2⟩,⟨467,1000⟩)]),
  (⟨7,20⟩,⟨3,8⟩,⟨543,10000⟩,[(⟨0,1⟩,⟨3,16⟩,⟨-453,1000⟩,⟨0,1⟩),(⟨3,16⟩,⟨3,8⟩,⟨-1,2⟩,⟨21,200⟩),(⟨3,8⟩,⟨9,16⟩,⟨-1,2⟩,⟨277,1000⟩),(⟨9,16⟩,⟨21,32⟩,⟨-1,2⟩,⟨203,500⟩),(⟨21,32⟩,⟨3,4⟩,⟨-1,2⟩,⟨493,1000⟩)]),
  (⟨3,8⟩,⟨49,120⟩,⟨3649,100000⟩,[(⟨0,1⟩,⟨49,240⟩,⟨-333,1000⟩,⟨0,1⟩),(⟨49,240⟩,⟨49,120⟩,⟨-1,2⟩,⟨3,200⟩),(⟨49,120⟩,⟨49,80⟩,⟨-1,2⟩,⟨28,125⟩),(⟨49,80⟩,⟨343,480⟩,⟨-1,2⟩,⟨19,50⟩),(⟨343,480⟩,⟨49,60⟩,⟨-1,2⟩,⟨97,200⟩)])]

theorem okTripleTop : checkV parTripleTop dataTripleTop = true := by decide +kernel

def parAllHalf : Factors := ⟨⟨1,2⟩,⟨1,1⟩,⟨2,1⟩,⟨1,1⟩,⟨1,1⟩,⟨-1,1⟩,⟨11,20⟩,⟨1,20⟩,⟨0,1⟩,false,false⟩

def dataAllHalf : Table := [
  (⟨0,1⟩,⟨1,10⟩,⟨3027,100000⟩,[(⟨0,1⟩,⟨1,5⟩,⟨-477,1000⟩,⟨0,1⟩)]),
  (⟨1,10⟩,⟨1,5⟩,⟨1,50000⟩,[(⟨0,1⟩,⟨2,5⟩,⟨-239,500⟩,⟨0,1⟩)]),
  (⟨1,5⟩,⟨1,4⟩,⟨91,5000⟩,[(⟨0,1⟩,⟨1,2⟩,⟨-489,1000⟩,⟨0,1⟩)]),
  (⟨1,4⟩,⟨7,25⟩,⟨2631,100000⟩,[(⟨0,1⟩,⟨14,25⟩,⟨-249,500⟩,⟨0,1⟩)]),
  (⟨7,25⟩,⟨3,10⟩,⟨2637,100000⟩,[(⟨0,1⟩,⟨3,5⟩,⟨-1,2⟩,⟨0,1⟩)]),
  (⟨3,10⟩,⟨3171,10000⟩,⟨2619,100000⟩,[(⟨0,1⟩,⟨3171,5000⟩,⟨-1,2⟩,⟨0,1⟩)]),
  (⟨3171,10000⟩,⟨7,20⟩,⟨4861,100000⟩,[(⟨0,1⟩,⟨7,10⟩,⟨-1,2⟩,⟨0,1⟩)]),
  (⟨7,20⟩,⟨3,8⟩,⟨8041,100000⟩,[(⟨0,1⟩,⟨3,4⟩,⟨-1,2⟩,⟨0,1⟩)]),
  (⟨3,8⟩,⟨49,120⟩,⟨14189,100000⟩,[(⟨0,1⟩,⟨49,60⟩,⟨-1,2⟩,⟨0,1⟩)])]

theorem okAllHalf : checkV parAllHalf dataAllHalf = true := by decide +kernel

def parAllOne : Factors := ⟨⟨1,1⟩,⟨1,1⟩,⟨2,1⟩,⟨1,1⟩,⟨1,1⟩,⟨-1,1⟩,⟨11,20⟩,⟨1,20⟩,⟨0,1⟩,false,false⟩

def dataAllOne : Table := [
  (⟨0,1⟩,⟨1,10⟩,⟨1063,25000⟩,[(⟨0,1⟩,⟨1,5⟩,⟨-1,2⟩,⟨0,1⟩)]),
  (⟨1,10⟩,⟨1,5⟩,⟨273,25000⟩,[(⟨0,1⟩,⟨2,5⟩,⟨-1,2⟩,⟨251,1000⟩)]),
  (⟨1,5⟩,⟨1,4⟩,⟨3783,100000⟩,[(⟨0,1⟩,⟨1,2⟩,⟨-1,2⟩,⟨43,125⟩)]),
  (⟨1,4⟩,⟨7,25⟩,⟨1141,25000⟩,[(⟨0,1⟩,⟨14,25⟩,⟨-1,2⟩,⟨99,250⟩)]),
  (⟨7,25⟩,⟨3,10⟩,⟨2259,50000⟩,[(⟨0,1⟩,⟨3,5⟩,⟨-1,2⟩,⟨43,100⟩)]),
  (⟨3,10⟩,⟨3171,10000⟩,⟨2217,50000⟩,[(⟨0,1⟩,⟨3171,5000⟩,⟨-1,2⟩,⟨459,1000⟩)]),
  (⟨3171,10000⟩,⟨7,20⟩,⟨2681,50000⟩,[(⟨0,1⟩,⟨7,10⟩,⟨-1,2⟩,⟨64,125⟩)]),
  (⟨7,20⟩,⟨3,8⟩,⟨1769,50000⟩,[(⟨0,1⟩,⟨3,4⟩,⟨-1,2⟩,⟨107,200⟩)]),
  (⟨3,8⟩,⟨49,120⟩,⟨2091,25000⟩,[(⟨0,1⟩,⟨49,60⟩,⟨-1,2⟩,⟨589,1000⟩)])]

theorem okAllOne : checkV parAllOne dataAllOne = true := by decide +kernel

def parAllTop : Factors := ⟨⟨33,20⟩,⟨0,1⟩,⟨2,1⟩,⟨1,1⟩,⟨1,1⟩,⟨-1,1⟩,⟨11,20⟩,⟨1,20⟩,⟨0,1⟩,false,false⟩

def dataAllTop : Table := [
  (⟨0,1⟩,⟨1,10⟩,⟨1129,12500⟩,[(⟨0,1⟩,⟨1,5⟩,⟨-1,2⟩,⟨119,200⟩)]),
  (⟨1,10⟩,⟨1,5⟩,⟨14057,100000⟩,[(⟨0,1⟩,⟨2,5⟩,⟨-1,2⟩,⟨459,500⟩)]),
  (⟨1,5⟩,⟨1,4⟩,⟨11529,100000⟩,[(⟨0,1⟩,⟨1,2⟩,⟨-1,2⟩,⟨1031,1000⟩)]),
  (⟨1,4⟩,⟨7,25⟩,⟨4801,50000⟩,[(⟨0,1⟩,⟨14,25⟩,⟨-1,2⟩,⟨1099,1000⟩)]),
  (⟨7,25⟩,⟨3,10⟩,⟨329,4000⟩,[(⟨0,1⟩,⟨3,5⟩,⟨-1,2⟩,⟨229,200⟩)]),
  (⟨3,10⟩,⟨3171,10000⟩,⟨1483,20000⟩,[(⟨0,1⟩,⟨3171,10000⟩,⟨-1,2⟩,⟨941,1000⟩),(⟨3171,10000⟩,⟨3171,5000⟩,⟨-1,2⟩,⟨237,200⟩)]),
  (⟨3171,10000⟩,⟨6671,20000⟩,⟨451,6250⟩,[(⟨0,1⟩,⟨6671,20000⟩,⟨-1,2⟩,⟨827,1000⟩),(⟨6671,20000⟩,⟨20013,40000⟩,⟨-1,2⟩,⟨128,125⟩),(⟨20013,40000⟩,⟨6671,10000⟩,⟨-1,2⟩,⟨289,250⟩)]),
  (⟨6671,20000⟩,⟨7,20⟩,⟨237,4000⟩,[(⟨0,1⟩,⟨7,20⟩,⟨-1,2⟩,⟨201,250⟩),(⟨7,20⟩,⟨7,10⟩,⟨-1,2⟩,⟨1101,1000⟩)]),
  (⟨7,20⟩,⟨3,8⟩,⟨543,10000⟩,[(⟨0,1⟩,⟨3,8⟩,⟨-1,2⟩,⟨787,1000⟩),(⟨3,8⟩,⟨3,4⟩,⟨-1,2⟩,⟨283,250⟩)]),
  (⟨3,8⟩,⟨49,120⟩,⟨3649,100000⟩,[(⟨0,1⟩,⟨49,120⟩,⟨-1,2⟩,⟨761,1000⟩),(⟨49,120⟩,⟨49,80⟩,⟨-1,2⟩,⟨1179,1000⟩),(⟨49,80⟩,⟨49,60⟩,⟨-1,2⟩,⟨347,250⟩)])]

theorem okAllTop : checkV parAllTop dataAllTop = true := by decide +kernel

def parFixedHalf : Factors := ⟨⟨1,2⟩,⟨1,1⟩,⟨2,1⟩,⟨1,1⟩,⟨0,1⟩,⟨-1,1⟩,⟨1,2⟩,⟨1,20⟩,⟨0,1⟩,false,true⟩

def dataFixedHalf : Table := [
  (⟨0,1⟩,⟨1,10⟩,⟨3027,100000⟩,[(⟨0,1⟩,⟨1,5⟩,⟨-477,1000⟩,⟨0,1⟩)]),
  (⟨1,10⟩,⟨1,5⟩,⟨1,50000⟩,[(⟨0,1⟩,⟨2,5⟩,⟨-479,1000⟩,⟨0,1⟩)]),
  (⟨1,5⟩,⟨1,4⟩,⟨91,5000⟩,[(⟨0,1⟩,⟨1,2⟩,⟨-489,1000⟩,⟨0,1⟩)]),
  (⟨1,4⟩,⟨7,25⟩,⟨2631,100000⟩,[(⟨0,1⟩,⟨14,25⟩,⟨-249,500⟩,⟨0,1⟩)]),
  (⟨7,25⟩,⟨3,10⟩,⟨2637,100000⟩,[(⟨0,1⟩,⟨3,5⟩,⟨-1,2⟩,⟨0,1⟩)]),
  (⟨3,10⟩,⟨3171,10000⟩,⟨2619,100000⟩,[(⟨0,1⟩,⟨3171,5000⟩,⟨-1,2⟩,⟨0,1⟩)]),
  (⟨3171,10000⟩,⟨7,20⟩,⟨4861,100000⟩,[(⟨0,1⟩,⟨7,10⟩,⟨-1,2⟩,⟨0,1⟩)]),
  (⟨7,20⟩,⟨3,8⟩,⟨8041,100000⟩,[(⟨0,1⟩,⟨3,4⟩,⟨-1,2⟩,⟨0,1⟩)]),
  (⟨3,8⟩,⟨47,120⟩,⟨2539,25000⟩,[(⟨0,1⟩,⟨47,60⟩,⟨-1,2⟩,⟨0,1⟩)]),
  (⟨47,120⟩,⟨2,5⟩,⟨2197,20000⟩,[(⟨0,1⟩,⟨4,5⟩,⟨-1,2⟩,⟨0,1⟩)]),
  (⟨2,5⟩,⟨49,120⟩,⟨12439,100000⟩,[(⟨0,1⟩,⟨49,60⟩,⟨-1,2⟩,⟨0,1⟩)])]

theorem okFixedHalf : checkV parFixedHalf dataFixedHalf = true := by decide +kernel

def parFixedOne : Factors := ⟨⟨1,1⟩,⟨1,1⟩,⟨2,1⟩,⟨1,1⟩,⟨0,1⟩,⟨-1,1⟩,⟨1,2⟩,⟨1,20⟩,⟨0,1⟩,false,true⟩

def dataFixedOne : Table := [
  (⟨0,1⟩,⟨1,10⟩,⟨1063,25000⟩,[(⟨0,1⟩,⟨1,5⟩,⟨-1,2⟩,⟨0,1⟩)]),
  (⟨1,10⟩,⟨1,5⟩,⟨33,3125⟩,[(⟨0,1⟩,⟨2,5⟩,⟨-1,2⟩,⟨123,500⟩)]),
  (⟨1,5⟩,⟨1,4⟩,⟨3783,100000⟩,[(⟨0,1⟩,⟨1,2⟩,⟨-1,2⟩,⟨337,1000⟩)]),
  (⟨1,4⟩,⟨7,25⟩,⟨1141,25000⟩,[(⟨0,1⟩,⟨14,25⟩,⟨-1,2⟩,⟨387,1000⟩)]),
  (⟨7,25⟩,⟨3,10⟩,⟨2259,50000⟩,[(⟨0,1⟩,⟨3,5⟩,⟨-1,2⟩,⟨21,50⟩)]),
  (⟨3,10⟩,⟨3171,10000⟩,⟨2217,50000⟩,[(⟨0,1⟩,⟨3171,5000⟩,⟨-1,2⟩,⟨447,1000⟩)]),
  (⟨3171,10000⟩,⟨6671,20000⟩,⟨211,5000⟩,[(⟨0,1⟩,⟨6671,10000⟩,⟨-1,2⟩,⟨59,125⟩)]),
  (⟨6671,20000⟩,⟨7,20⟩,⟨3779,100000⟩,[(⟨0,1⟩,⟨7,10⟩,⟨-1,2⟩,⟨97,200⟩)]),
  (⟨7,20⟩,⟨3,8⟩,⟨1769,50000⟩,[(⟨0,1⟩,⟨3,4⟩,⟨-1,2⟩,⟨517,1000⟩)]),
  (⟨3,8⟩,⟨47,120⟩,⟨1349,50000⟩,[(⟨0,1⟩,⟨47,60⟩,⟨-1,2⟩,⟨267,500⟩)]),
  (⟨47,120⟩,⟨2,5⟩,⟨99,3125⟩,[(⟨0,1⟩,⟨4,5⟩,⟨-1,2⟩,⟨271,500⟩)]),
  (⟨2,5⟩,⟨49,120⟩,⟨152,3125⟩,[(⟨0,1⟩,⟨49,60⟩,⟨-1,2⟩,⟨111,200⟩)])]

theorem okFixedOne : checkV parFixedOne dataFixedOne = true := by decide +kernel

def parFixedTop : Factors := ⟨⟨33,20⟩,⟨0,1⟩,⟨2,1⟩,⟨1,1⟩,⟨0,1⟩,⟨-1,1⟩,⟨1,2⟩,⟨1,20⟩,⟨0,1⟩,false,true⟩

def dataFixedTop : Table := [
  (⟨0,1⟩,⟨1,10⟩,⟨8837,100000⟩,[(⟨0,1⟩,⟨1,5⟩,⟨-1,2⟩,⟨74,125⟩)]),
  (⟨1,10⟩,⟨1,5⟩,⟨6787,50000⟩,[(⟨0,1⟩,⟨2,5⟩,⟨-1,2⟩,⟨453,500⟩)]),
  (⟨1,5⟩,⟨1,4⟩,⟨1407,12500⟩,[(⟨0,1⟩,⟨1,2⟩,⟨-1,2⟩,⟨253,250⟩)]),
  (⟨1,4⟩,⟨7,25⟩,⟨9457,100000⟩,[(⟨0,1⟩,⟨14,25⟩,⟨-1,2⟩,⟨1073,1000⟩)]),
  (⟨7,25⟩,⟨3,10⟩,⟨2037,25000⟩,[(⟨0,1⟩,⟨3,5⟩,⟨-1,2⟩,⟨557,500⟩)]),
  (⟨3,10⟩,⟨3171,10000⟩,⟨59,800⟩,[(⟨0,1⟩,⟨3171,5000⟩,⟨-1,2⟩,⟨23,20⟩)]),
  (⟨3171,10000⟩,⟨6671,20000⟩,⟨3339,50000⟩,[(⟨0,1⟩,⟨6671,10000⟩,⟨-1,2⟩,⟨591,500⟩)]),
  (⟨6671,20000⟩,⟨7,20⟩,⟨1481,25000⟩,[(⟨0,1⟩,⟨7,10⟩,⟨-1,2⟩,⟨301,250⟩)]),
  (⟨7,20⟩,⟨29,80⟩,⟨151,3125⟩,[(⟨0,1⟩,⟨29,40⟩,⟨-1,2⟩,⟨1221,1000⟩)]),
  (⟨29,80⟩,⟨3,8⟩,⟨3963,100000⟩,[(⟨0,1⟩,⟨3,4⟩,⟨-1,2⟩,⟨621,500⟩)]),
  (⟨3,8⟩,⟨23,60⟩,⟨2741,100000⟩,[(⟨0,1⟩,⟨23,30⟩,⟨-1,2⟩,⟨251,200⟩)]),
  (⟨23,60⟩,⟨47,120⟩,⟨967,50000⟩,[(⟨0,1⟩,⟨47,60⟩,⟨-1,2⟩,⟨159,125⟩)]),
  (⟨47,120⟩,⟨2,5⟩,⟨517,50000⟩,[(⟨0,1⟩,⟨4,5⟩,⟨-1,2⟩,⟨1289,1000⟩)]),
  (⟨2,5⟩,⟨49,120⟩,⟨19,50000⟩,[(⟨0,1⟩,⟨49,60⟩,⟨-1,2⟩,⟨327,250⟩)])]

theorem okFixedTop : checkV parFixedTop dataFixedTop = true := by decide +kernel

end Arbor.HighRow.Mesh
end

section
namespace Arbor.HighRow.Re

open RatIntervalCert Imag
section
variable (θ d cU w n l h X A G p Q S : ℚ)
theorem cast_fee (low : Bool) :
    (↑(fee low w l) : ℝ) = fee low (w:ℝ) (l:ℝ) := by
  cases low <;> simp [fee]

theorem cast_excess :
    (↑(excess w l h) : ℝ) = excess (w:ℝ) (l:ℝ) (h:ℝ) := by
  simp [excess,betaL]

theorem cast_delta :
    (↑(delta θ d cU l h) : ℝ) = delta (θ:ℝ) (d:ℝ) (cU:ℝ) (l:ℝ) (h:ℝ) := by
  simp [delta,unitA,kbound]

theorem cast_gamma :
    (↑(gamma θ d cU l h) : ℝ) = gamma (θ:ℝ) (d:ℝ) (cU:ℝ) (l:ℝ) (h:ℝ) := by
  simp [gamma,e2,cross,cast_delta]

theorem cast_neg :
    (↑(neg θ d w n l h) : ℝ) = neg (θ:ℝ) (d:ℝ) (w:ℝ) (n:ℝ) (l:ℝ) (h:ℝ) := by
  simp [neg,unitA,lin,tmp]

theorem cast_value :
    (↑(value A G p Q S) : ℝ) = value (A:ℝ) (G:ℝ) (p:ℝ) (Q:ℝ) (S:ℝ) := by
  simp [value]

theorem cast_edge :
    (↑(edge θ d cU w l h X) : ℝ) = edge (θ:ℝ) (d:ℝ) (cU:ℝ) (w:ℝ) (l:ℝ) (h:ℝ) (X:ℝ) := by
  simp [edge,cast_value,cast_delta,cast_gamma,betaL,cross,epsC,lin,mcoef,tmp]
end

structure Good (θ d cU w n l h lim : ℝ) : Prop where
  lpos : 0 ≤ l
  hle : h ≤ Fund.q
  wpos : 0 ≤ w
  upos : 0 ≤ cU
  dpos : 0 < delta θ d cU l h
  gpos : 0 < gamma θ d cU l h
  neg_le : neg θ d w n l h ≤ lim
  left_le : edge θ d cU w l h 0 ≤ lim
  right_le : edge θ d cU w l h 1 + excess w l h ≤ lim
  mid_le : edge θ d cU w l h (1-2*h) + excess w l h ≤ lim

theorem check_sound {θ d cU w n l h lim : ℚ} (hc : check θ d cU w n l h lim = true) :
    Good θ d cU w n l h lim := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨A,B⟩,C⟩,D⟩,E⟩,F⟩,G⟩,H⟩,I⟩,J⟩ := hc
  have hA := Rat.cast_nonneg (K:=ℝ) |>.2 A
  have hB := Rat.cast_le (K:=ℝ) |>.2 B
  have hC := Rat.cast_nonneg (K:=ℝ) |>.2 C
  have hD := Rat.cast_nonneg (K:=ℝ) |>.2 D
  have hE := Rat.cast_pos (K:=ℝ) |>.2 E
  have hF := Rat.cast_pos (K:=ℝ) |>.2 F
  have hG := Rat.cast_le (K:=ℝ) |>.2 G
  have hH := Rat.cast_le (K:=ℝ) |>.2 H
  have hI := Rat.cast_le (K:=ℝ) |>.2 I
  have hJ := Rat.cast_le (K:=ℝ) |>.2 J
  refine ⟨hA,?_,hC,hD,?_,?_,?_,?_,?_,?_⟩
  · simpa [Fund.q] using hB
  · simpa only [cast_delta] using hE
  · simpa only [cast_gamma] using hF
  · simpa only [cast_neg] using hG
  · simpa [cast_edge] using hH
  · simpa [cast_edge,cast_excess] using hI
  · simpa [cast_edge,cast_excess] using hJ

end Arbor.HighRow.Re
end

section
noncomputable section
namespace Arbor.HighRow.Re

open RatIntervalCert
open Imag (kbound)

variable {z n X W R F E θ d t cU cW w l h lim : ℝ}

structure Domain (z n X W R F θ d cU cW w l h lim : ℝ) : Prop where
  sh : Shape z n X W R F
  good : Good θ d cU w n l h lim
  hlo : l ≤ z
  hhi : z ≤ h
  fee : w ≤ cW
  tier : ∃ t, Tier θ d t

namespace Domain

variable (hj : Domain z n X W R F θ d cU cW w l h lim)
include hj

theorem gridK : kbound l h ≤ Fund.K z :=
  (BridgeLemmas.K_fork_ge_grid_lb hj.good.lpos hj.sh.zpos hj.hlo hj.hhi).trans
    (Fund.K_bridge hj.sh.zpos)

theorem θpos : 0 ≤ θ := by obtain ⟨_,ht⟩ := hj.tier; exact ht.bounds.1

theorem θhi : θ ≤ 33/20 := by
  obtain ⟨_,ht⟩ := hj.tier
  rcases ht with ⟨_,hu,_,_⟩ | ⟨rfl,_,_⟩ <;> linarith

theorem apos : 0 ≤ unitA θ d := by
  obtain ⟨_,ht⟩ := hj.tier
  unfold unitA
  linarith only [ht.bounds.1,ht.bounds.2.1]

theorem npos : 0 ≤ n := by rcases hj.sh.nval with rfl|rfl <;> norm_num
theorem nhi : n ≤ 2 := by rcases hj.sh.nval with rfl|rfl <;> norm_num
theorem hpos : 0 ≤ h := hj.sh.zpos.le.trans hj.hhi

theorem bmono : 0 ≤ betaL l ∧ betaL l ≤ beta z := by
  unfold betaL
  rw [beta_eq]
  constructor <;> linarith only [hj.hlo,hj.good.lpos]

theorem ppos : 0 ≤ cross θ cU h := by
  unfold cross
  have hh := hj.hpos
  have hθ := hj.θpos
  have hc := hj.good.upos
  positivity

theorem kpos : 0 ≤ e2 θ cU h := by
  have hG := hj.good.gpos
  unfold gamma at hG
  have hD := hj.good.dpos
  linarith only [hG,show 0 ≤ cross θ cU h ^2/(4*delta θ d cU l h) by positivity]

theorem monoK (x : ℝ) :
    (delta θ d cU l h + unitA θ d)*x^2 ≤
      (20/9*Fund.K z-2/5*d-cU*θ/2)*x^2 := by
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold delta
  linarith only [hj.gridK]

theorem monoE (x : ℝ) : e2 θ cU h*x^2 ≤ e2 θ cU z*x^2 := by
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold e2
  have hn := mul_nonneg (show 0 ≤ 9/80+cU/2 by linarith only [hj.good.upos]) hj.θpos
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hj.sh.zpos.le hj.hhi 2) hn]

theorem monoM : 0 ≤ mcoef θ z ∧ mcoef θ z ≤ mcoef θ h := by
  unfold mcoef
  constructor
  · linarith only [mul_nonneg hj.θpos hj.sh.zpos.le]
  · linarith only [mul_le_mul_of_nonneg_left hj.hhi hj.θpos]

theorem monoC : 0 ≤ epsC θ z X ∧ epsC θ z X ≤ epsC θ h X := by
  unfold epsC
  have hz := hj.sh.zpos.le
  have hx := hj.sh.xlo
  have hθ := hj.θpos
  have hh := hj.hpos
  constructor
  · positivity
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hj.hhi hθ)
      (by linarith only [mul_le_mul_of_nonneg_right hj.hhi hx]) (by positivity) (by positivity)

theorem monoT : tmp θ z X ≤ tmp θ h X ∧ tmp θ h X ≤ tmp θ h 1 := by
  unfold tmp
  have hz := hj.sh.zpos.le
  have hx := hj.sh.xlo
  have hθ := hj.θpos
  have hh := hj.hpos
  exact ⟨mul_le_mul (mul_le_mul_of_nonneg_left hj.hhi hθ)
    (by linarith only [mul_le_mul_of_nonneg_right hj.hhi hx]) (by positivity) (by positivity),
    mul_le_mul_of_nonneg_left (by linarith only [mul_le_mul_of_nonneg_left hj.sh.xhi hh])
      (by positivity)⟩

theorem monoP : mcoef θ z + cU*θ*z ≤ cross θ cU h := by
  unfold mcoef cross
  have hθ := hj.θpos
  have hc := hj.good.upos
  linarith only [mul_le_mul_of_nonneg_left hj.hhi
    (show 0 ≤ (21/40+cU)*θ by positivity)]

theorem uv_bound {Y V : ℝ} :
    cross θ cU h * |Y| * |V| ≤ delta θ d cU l h*Y^2 + e2 θ cU h*V^2 := by
  have hD := hj.good.dpos
  have hG := hj.good.gpos
  unfold gamma at hG
  have hc : (cross θ cU h * |V|)^2 ≤ 4*delta θ d cU l h*(e2 θ cU h * V^2) := by
    rw [mul_pow,sq_abs]
    have hd := (div_lt_iff₀ (show 0 < 4*delta θ d cU l h by positivity)).mp (sub_pos.mp hG)
    linarith only [mul_le_mul_of_nonneg_right hd.le (sq_nonneg V)]
  have hh := discr_bound hD hc |Y|
  rw [sq_abs] at hh
  linarith only [hh]

end Domain

def raw (z θ d cU w X W R F E : ℝ) : ℝ :=
  unitA θ d*R^2 + (lin θ+mcoef θ z*X)*R + (tmp θ z X-9/40)*X +
    (epsC θ z X + mcoef θ z*R + cU*θ*z*F)*E -
    (20/9*Fund.K z-2/5*d-cU*θ/2)*F^2 - e2 θ cU z*E^2 - 49/200*max E 0 -
    w*W - beta z*(|R-z*E+z*(W-X)|+z*|E|)

theorem real_le_raw (hj : Domain z n X W R F θ d cU cW w l h lim) :
    realV z θ d cU cW X W R F E ≤ raw z θ d cU w X W R F E := by
  unfold realV raw unitA lin mcoef tmp epsC e2
  linarith only [mul_le_mul_of_nonneg_right hj.fee hj.sh.wlo]

end Arbor.HighRow.Re
end
end

section
noncomputable section
namespace Arbor.HighRow.Re

open RatIntervalCert

variable {z n X W R F E θ d t cU cW w l h lim : ℝ}

theorem lin_sq {A : ℝ} (ha : 0 < A) (b x : ℝ) :
    b*x ≤ A*x^2+b^2/(4*A) := by
  apply discr_bound ha
  rw [mul_div_cancel₀ _ (show 4*A ≠ 0 by positivity)]

theorem bilinear {A k p Q S Y : ℝ} (ha : 0 < A) (hg : 0 < k - p^2/(4*A))
    (hR : 0 ≤ R) (hF : R ≤ F) (hY : 0 ≤ Y) :
    Q*R + p*F*Y + S*Y - A*F^2 - k*Y^2 ≤ value A (k-p^2/(4*A)) p Q S := by
  have h1 := mul_le_mul (le_max_right (0:ℝ) Q) hF hR (le_max_left _ _)
  have h2 := lin_sq ha (max 0 Q + p*Y) F
  have h3 := lin_sq hg (max 0 (p*max 0 Q/(2*A)+S)) Y
  have h4 := mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) (p*max 0 Q/(2*A)+S)) hY
  have h5 : (max 0 Q+p*Y)^2/(4*A) = (max 0 Q)^2/(4*A) + p*max 0 Q/(2*A)*Y +
      p^2/(4*A)*Y^2 := by field_simp; ring
  rw [h5] at h2
  unfold value
  linarith only [h1,h2,h3,h4]

def adj (θ d cU w l h R F Y X : ℝ) : ℝ :=
  (lin θ+mcoef θ h*X-betaL l)*R + cross θ cU h*F*Y + (epsC θ h X-49/200)*Y -
    delta θ d cU l h*F^2-e2 θ cU h*Y^2 + (tmp θ h X-9/40-w)*X

theorem adj_edge {Y : ℝ} (hj : Domain z n X W R F θ d cU cW w l h lim)
    (hR : 0 ≤ R) (hY : 0 ≤ Y) (T : ℝ) : adj θ d cU w l h R F Y T ≤ edge θ d cU w l h T := by
  unfold adj edge
  exact add_le_add_left (bilinear hj.good.dpos hj.good.gpos hR hj.sh.flo hY) _

theorem adj_between {Y a b m : ℝ} (hθ : 0 ≤ θ) (ha : a ≤ X) (hb : X ≤ b)
    (hu : adj θ d cU w l h R F Y a ≤ m) (hv : adj θ d cU w l h R F Y b ≤ m) :
    adj θ d cU w l h R F Y X ≤ m := by
  rcases ha.eq_or_lt with rfl | h1
  · exact hu
  have hab : 0 < b-a := by linarith
  have h2 := sub_nonneg.mpr hb
  have h3 := sub_nonneg.mpr ha
  have h4 : 0 ≤ 9/80*θ*h^2*(b-a)*(X-a)*(b-X) := by positivity
  have hh :
      (b-a)*adj θ d cU w l h R F Y X + 9/80*θ*h^2*(b-a)*(X-a)*(b-X) =
      (b-X)*adj θ d cU w l h R F Y a + (X-a)*adj θ d cU w l h R F Y b := by
    unfold adj tmp epsC
    ring
  apply le_of_mul_le_mul_left _ hab
  linarith only [h4,hh,mul_le_mul_of_nonneg_left hu h2,mul_le_mul_of_nonneg_left hv h3]

theorem excess_nn (hj : Domain z n X W R F θ d cU cW w l h lim) : 0 ≤ excess w l h := by
  have h1 := hj.bmono.1
  have h2 := hj.hpos
  have h3 := hj.good.wpos
  have h4 : 0 ≤ 1-l/(49/120) := by
    rw [sub_nonneg,div_le_iff₀ (by norm_num)]
    have ht : z ≤ 49/120 := hj.sh.zle
    linarith only [hj.hlo,ht]
  exact mul_nonneg (by positivity) h4

theorem adj_sum {Y : ℝ} (hj : Domain z n X W R F θ d cU cW w l h lim)
    (hR : 0 ≤ R) (hY : 0 ≤ Y) :
    adj θ d cU w l h R F Y X + (w+betaL l*z)*(X-W) ≤ lim := by
  have hx1 := (adj_edge hj hR hY 1).trans (le_sub_iff_add_le.mpr hj.good.right_le)
  have hnn := add_nonneg hj.good.wpos (mul_nonneg hj.bmono.1 hj.sh.zpos.le)
  rcases le_or_gt X W with hlt|hlt
  · have hx0 := (adj_edge hj hR hY 0).trans hj.good.left_le
    have hx1' := hx1.trans (sub_le_self _ (excess_nn hj))
    have ha := adj_between hj.θpos hj.sh.xlo hj.sh.xhi hx0 hx1'
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hnn (sub_nonpos.mpr hlt))).trans ha
  · have hxm := (adj_edge hj hR hY (1-2*h)).trans (le_sub_iff_add_le.mpr hj.good.mid_le)
    have hxlo : 1-2*h ≤ X := by linarith only [hj.hhi,(hj.sh.gap hlt).1]
    have ha := adj_between hj.θpos hxlo hj.sh.xhi hxm hx1
    have hb : (w+betaL l*z)*(X-W) ≤ excess w l h := by
      have hk : 1-z/Fund.q ≤ 1-l/(49/120) :=
        sub_le_sub_left (div_le_div_of_nonneg_right hj.hlo Fund.q_pos.le) _
      exact mul_le_mul (add_le_add_right (mul_le_mul_of_nonneg_left hj.hhi hj.bmono.1) _)
        ((hj.sh.gap hlt).2.2.trans hk) (sub_nonneg.mpr hlt.le)
        (add_nonneg hj.good.wpos (mul_nonneg hj.bmono.1 hj.hpos))
    linarith only [ha,hb]

end Arbor.HighRow.Re
end
end

section
noncomputable section
namespace Arbor.HighRow.Re

variable {z n X W R F E θ d cU cW w l h lim η t y : ℝ}

structure Tilt (θ z n η : ℝ) : Prop where
  pos : 0 ≤ η
  cap : η ≤ beta z
  tail : η + mcoef θ z*n ≤ beta z + 3/10*θ

theorem small_tilt (hj : Domain z n X W R F θ d cU cW w l h lim) :
    Tilt θ z n (min w (l/3)/z) := by
  have hp : 0 ≤ min w (l/3) := le_min hj.good.wpos (by linarith only [hj.good.lpos])
  have ht : min w (l/3)/z ≤ 1/3 := (div_le_iff₀ hj.sh.zpos).mpr
    (le_trans (min_le_right _ _) (by linarith only [hj.hlo]))
  refine ⟨div_nonneg hp hj.sh.zpos.le,?_,?_⟩
  · rw [beta_eq]
    linarith only [ht,hj.sh.zpos]
  · have h1 := mul_le_mul_of_nonneg_left hj.nhi hj.monoM.1
    unfold mcoef at h1 ⊢
    rw [beta_eq]
    linarith only [ht,h1,mul_le_mul_of_nonneg_right hj.θhi hj.sh.zpos.le,hj.θpos,hj.sh.zpos]

theorem crest_tilt (hj : Domain z n X W R F θ d cU cW w l h lim) (hs : Tilt θ z n η) :
    Tilt θ z n (max η (2*unitA θ d*n*z-lin θ)) := by
  have hn := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj.nhi hj.apos) hj.sh.zpos.le
  have hn' := mul_le_mul_of_nonneg_left hj.nhi hj.monoM.1
  have hu : z ≤ 49/120 := hj.sh.zle
  have hz := hj.sh.zpos.le
  have hθ := hj.θpos
  have h1 : 2*unitA θ d*(2:ℝ)*z-lin θ ≤ beta z ∧
      2*unitA θ d*(2:ℝ)*z-lin θ + mcoef θ z*2 ≤ beta z+3/10*θ := by
    rw [beta_eq]
    unfold unitA lin mcoef
    obtain ⟨_,ht⟩ := hj.tier
    rcases ht with ⟨ha,hb,rfl,_⟩ | ⟨rfl,rfl,_⟩
    · constructor <;> linarith only [hz,hu,ha,hb,mul_le_mul_of_nonneg_left hu hθ,
        mul_le_mul_of_nonneg_right hb hz]
    · constructor <;> linarith only [hz,hu]
  refine ⟨hs.pos.trans (le_max_left _ _),max_le hs.cap ?_,?_⟩
  · linarith only [hn,h1.1]
  · rw [← le_sub_iff_add_le]
    exact max_le (by linarith only [hs.tail]) (by linarith only [hn,hn',h1.2])

theorem eps_coef (hj : Domain z n X W R F θ d cU cW w l h lim)
    (hη : Tilt θ z n η) (ht : 0 ≤ t) (ht' : t ≤ n*z) :
    -(beta z*z) ≤ epsC θ z X-η*z-mcoef θ z*t ∧
      epsC θ z X-η*z-mcoef θ z*t ≤ beta z*z+49/200 := by
  have hz := hj.sh.zpos.le
  have hT := mul_nonneg hj.θpos hz
  constructor
  · have h1 := mul_le_mul_of_nonneg_right hη.tail hz
    have h2 := mul_le_mul_of_nonneg_left ht' hj.monoM.1
    have h3 := mul_nonneg (mul_nonneg hT hz) hj.sh.xlo
    unfold epsC
    linarith only [h1,h2,h3]
  · have h1 := mul_nonneg hj.monoM.1 ht
    have h2 := mul_nonneg hη.pos hz
    have h3 := mul_le_mul_of_nonneg_left hj.sh.xhi (mul_nonneg hT hz)
    have h4 := mul_le_mul_of_nonneg_right hj.θhi hz
    have h5 := mul_le_mul_of_nonneg_right h4 hz
    have h6 : z ≤ 49/120 := hj.sh.zle
    rw [beta_eq]
    unfold epsC
    linarith only [h1,h2,h3,h4,h5,h6,sq_nonneg z]

theorem eps_paid (hj : Domain z n X W R F θ d cU cW w l h lim)
    (hη : Tilt θ z n η) (ht : 0 ≤ t) (ht' : t ≤ n*z) :
    (epsC θ z X-η*z-mcoef θ z*t)*E ≤ beta z*z*|E|+49/200*max E 0 := by
  obtain ⟨h1,h2⟩ := eps_coef hj hη ht ht'
  rcases le_total 0 E with h|h
  · rw [max_eq_left h,abs_of_nonneg h]
    linarith only [mul_le_mul_of_nonneg_right h2 h]
  · rw [max_eq_right h,abs_of_nonpos h]
    linarith only [mul_le_mul_of_nonpos_right h1 h]

theorem cross_paid (hj : Domain z n X W R F θ d cU cW w l h lim)
    (hy : 0 ≤ y) (hy' : y ≤ |F|) :
    (-mcoef θ z*y + cU*θ*z*F)*E ≤
    delta θ d cU l h*F^2 + e2 θ cU h*E^2 := by
  have hz := hj.sh.zpos.le
  have ha : 0 ≤ cU*θ*z := mul_nonneg (mul_nonneg hj.good.upos hj.θpos) hz
  have hc : |-mcoef θ z*y + cU*θ*z*F| ≤ cross θ cU h*|F| := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg hj.monoM.1,abs_of_nonneg hy,abs_of_nonneg ha]
    linarith only [mul_le_mul_of_nonneg_left hy' hj.monoM.1,
      mul_le_mul_of_nonneg_right hj.monoP (abs_nonneg F)]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right hc (abs_nonneg E)).trans hj.uv_bound

end Arbor.HighRow.Re
end
end

section
noncomputable section
namespace Arbor.HighRow.Re

variable {z n X W R F E θ d cU cW w l h lim : ℝ}

theorem nonneg_cross (hj : Domain z n X W R F θ d cU cW w l h lim) (hR : 0 ≤ R) :
    (epsC θ z X + mcoef θ z*R + cU*θ*z*F)*E ≤
      (epsC θ h X + cross θ cU h*F)*max E 0 := by
  have hf := hR.trans hj.sh.flo
  have hu := mul_nonneg (mul_nonneg (mul_nonneg hj.good.upos hj.θpos) hj.sh.zpos.le) hf
  have hn := add_nonneg (add_nonneg hj.monoC.1 (mul_nonneg hj.monoM.1 hR)) hu
  refine (mul_le_mul_of_nonneg_left (le_max_left E 0) hn).trans ?_
  apply mul_le_mul_of_nonneg_right _ (le_max_right _ _)
  linarith only [hj.monoC.2,mul_le_mul_of_nonneg_left hj.sh.flo hj.monoM.1,
    mul_le_mul_of_nonneg_right hj.monoP hf]

theorem nonneg_pen (hj : Domain z n X W R F θ d cU cW w l h lim) :
    betaL l*(R+z*(W-X)) ≤ beta z*(|R-z*E+z*(W-X)|+z*|E|) := by
  refine (mul_le_mul_of_nonneg_left ?_ hj.bmono.1).trans
    (mul_le_mul_of_nonneg_right hj.bmono.2
      (add_nonneg (abs_nonneg _) (mul_nonneg hj.sh.zpos.le (abs_nonneg _))))
  linarith only [le_abs_self (R-z*E+z*(W-X)),
    mul_le_mul_of_nonneg_left (le_abs_self E) hj.sh.zpos.le]

theorem re_pos (hj : Domain z n X W R F θ d cU cW w l h lim) (hR : 0 ≤ R) :
    realV z θ d cU cW X W R F E ≤ lim := by
  refine (real_le_raw hj).trans (le_trans ?_ (adj_sum hj hR (le_max_right E 0)))
  have h1 : e2 θ cU h*(max E 0)^2 ≤ e2 θ cU z*E^2 := by
    have hy : max E 0 ≤ |E| := max_le (le_abs_self _) (abs_nonneg _)
    have hy' := pow_le_pow_left₀ (le_max_right E 0) hy 2
    rw [sq_abs] at hy'
    exact (mul_le_mul_of_nonneg_left hy' hj.kpos).trans (hj.monoE E)
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hj.sh.flo 2) hj.apos
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj.monoM.2 hj.sh.xlo) hR
  have h4 := mul_le_mul_of_nonneg_right hj.monoT.1 hj.sh.xlo
  unfold raw adj
  linarith only [h1,h2,h3,h4,hj.monoK F,nonneg_pen (E:=E) hj,nonneg_cross (E:=E) hj hR]

end Arbor.HighRow.Re
end
end

section
noncomputable section
namespace Arbor.HighRow.Re

variable {z n X W R F E θ d cU cW w l h lim η t y : ℝ}

theorem polquad {a b t r : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hr : t ≤ r) :
    a*t^2 + b*t ≤ max 0 (a*r^2 + b*r) := by
  have h1 : a*t^2 + b*t ≤ (a*r+b)*t := by
    linarith only [mul_nonneg (mul_nonneg ha ht) (sub_nonneg.mpr hr)]
  rcases le_total (a*r+b) 0 with h|h
  · exact (h1.trans (mul_nonpos_of_nonpos_of_nonneg h ht)).trans (le_max_left _ _)
  · exact (h1.trans (le_trans (mul_le_mul_of_nonneg_left hr h)
      (by apply le_of_eq; ring))).trans (le_max_right _ _)

def roof (θ d w n l h : ℝ) : ℝ :=
  max 0 (unitA θ d*n^2*h^2-lin θ*n*l-n*min w (l/3))

theorem endpoint (hj : Domain z n X W R F θ d cU cW w l h lim) :
    max 0 (unitA θ d*(n*z)^2-lin θ*n*z-n*min w (l/3)) ≤ roof θ d w n l h := by
  unfold roof
  apply max_le_max (le_refl _)
  have hb : 0 ≤ lin θ := by unfold lin; linarith only [hj.θpos]
  have h1 := mul_le_mul_of_nonneg_left hj.hlo (mul_nonneg hb hj.npos)
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hj.sh.zpos.le hj.hhi 2)
    (mul_nonneg hj.apos (sq_nonneg n))
  linarith only [h1,h2]

theorem dual_exists (hj : Domain z n X W R F θ d cU cW w l h lim)
    (hR : R ≤ 0) :
    ∃ η t y, Tilt θ z n η ∧ min w (l/3) ≤ η*z ∧ 0 ≤ t ∧ t ≤ n*z ∧
      0 ≤ y ∧ y ≤ |F| ∧ R = -t-y ∧
      unitA θ d*(R^2-F^2) + lin θ*R + η*R + (η*z-w)*W ≤ roof θ d w n l h := by
  let v := min w (l/3)
  let u := v/z
  have huv : u*z=v := div_mul_cancel₀ v hj.sh.zpos.ne'
  have hav : v ≤ w := min_le_left _ _
  have hnz := mul_nonneg hj.npos hj.sh.zpos.le
  have hc := endpoint hj
  rcases le_total (-R) (n*z) with ht|ht
  · refine ⟨u,-R,0,small_tilt hj,huv.ge,neg_nonneg.mpr hR,ht,le_rfl,abs_nonneg F,by ring,?_⟩
    have hp := polquad (b:=-lin θ-u) hj.apos (neg_nonneg.mpr hR) ht
    rw [show unitA θ d*(n*z)^2+(-lin θ-u)*(n*z) =
      unitA θ d*(n*z)^2-lin θ*n*z-n*min w (l/3) by
        change _ = _-_-n*v
        rw [← huv]
        ring] at hp
    have hc' := hp.trans hc
    have hw : u*z-w ≤ 0 := sub_nonpos.mpr (huv.le.trans hav)
    linarith only [hc',mul_nonneg hj.apos (sq_nonneg F),mul_nonpos_of_nonpos_of_nonneg hw hj.sh.wlo]
  · let b := max u (2*unitA θ d*n*z-lin θ)
    have hb : v ≤ b*z := huv.ge.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hj.sh.zpos.le)
    have hy : 0 ≤ -R-n*z := sub_nonneg.mpr ht
    have hyf : -R-n*z ≤ |F| := (le_trans (by linarith only [hj.sh.fhi] : -R-n*z ≤ -F)
      (neg_le_abs F))
    refine ⟨b,n*z,-R-n*z,crest_tilt hj (small_tilt hj),hb,hnz,le_rfl,hy,hyf,by ring,?_⟩
    have hF := pow_le_pow_left₀ hy hyf 2
    rw [sq_abs] at hF
    have hE := (le_max_right _ _).trans hc
    have hL : 2*unitA θ d*n*z-lin θ ≤ b := le_max_right _ _
    have hW := mul_le_mul_of_nonneg_right hav hj.sh.wlo
    have hV := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hj.sh.whi)
    change unitA θ d * (n*z)^2 - lin θ*n*z - n*v ≤ roof θ d w n l h at hE
    linarith only [hE,mul_le_mul_of_nonneg_left hF hj.apos,
      mul_le_mul_of_nonneg_right hL hy,hW,hV]

theorem neg_tm (hj : Domain z n X W R F θ d cU cW w l h lim)
    (hv : min w (l/3) ≤ η*z) :
    (tmp θ z X-9/40-η*z)*X ≤ max 0 (tmp θ h 1-9/40-min w (l/3)) := by
  have ht := hj.monoT.1.trans hj.monoT.2
  have ht' : tmp θ z X-9/40-η*z ≤ max 0 (tmp θ h 1-9/40-min w (l/3)) :=
    le_trans (by linarith only [ht,hv] : tmp θ z X-9/40-η*z ≤ tmp θ h 1-9/40-min w (l/3))
      (le_max_right _ _)
  simpa only [mul_one] using mul_le_mul ht' hj.sh.xhi hj.sh.xlo (le_max_left _ _)

theorem neg_pen
    (hη : Tilt θ z n η) :
    -beta z*(|R-z*E+z*(W-X)|+z*|E|) ≤ η*(R-z*E+z*(W-X))-beta z*z*|E| := by
  have hm := mul_le_mul_of_nonneg_left (neg_le_abs (R-z*E+z*(W-X))) hη.pos
  linarith only [hm,mul_le_mul_of_nonneg_right hη.cap (abs_nonneg (R-z*E+z*(W-X)))]

theorem neg_cross (hj : Domain z n X W R F θ d cU cW w l h lim)
    (hη : Tilt θ z n η) (ht : 0 ≤ t) (ht' : t ≤ n*z)
    (hy : 0 ≤ y) (hy' : y ≤ |F|) (he : R = -t-y) :
    (epsC θ z X + mcoef θ z*R + cU*θ*z*F)*E -
      (20/9*Fund.K z-2/5*d-cU*θ/2)*F^2 - e2 θ cU z*E^2 - 49/200*max E 0 -
      beta z*(|R-z*E+z*(W-X)|+z*|E|) ≤
    η*(R+z*(W-X)) - unitA θ d*F^2 := by
  have heq : mcoef θ z*R*E = mcoef θ z*(-t-y)*E := by rw [he]
  linarith only [heq,cross_paid (E:=E) hj hy hy',eps_paid (E:=E) hj hη ht ht',
    neg_pen (E:=E) (R:=R) (W:=W) (X:=X) hη,hj.monoK F,hj.monoE E]

theorem re_neg (hj : Domain z n X W R F θ d cU cW w l h lim) (hR : R ≤ 0) :
    realV z θ d cU cW X W R F E ≤ lim := by
  obtain ⟨η,t,y,hη,hv,ht,ht',hy,hy',he,hr⟩ := dual_exists hj hR
  refine (real_le_raw hj).trans (le_trans ?_ hj.good.neg_le)
  have hw := neg_cross (E:=E) hj hη ht ht' hy hy' he
  have hN := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hj.monoM.1 hj.sh.xlo) hR
  unfold raw neg
  unfold roof at hr
  linarith only [hr,hw,hN,neg_tm hj hv]

theorem re_bound (hj : Domain z n X W R F θ d cU cW w l h lim) :
    realV z θ d cU cW X W R F E ≤ lim := by
  rcases le_total 0 R with h|h
  · exact re_pos hj h
  · exact re_neg hj h

end Arbor.HighRow.Re
end
end

section
noncomputable section
namespace Arbor.HighRow.Imag

open RatIntervalCert

def liftP (P : Parabola ℚ) : Parabola ℝ := ⟨P.a,P.b,P.c⟩
def liftD (D : Pack ℚ) : Pack ℝ := ⟨liftP D.p,D.slope,D.start,D.delta⟩

theorem cast_val (P : Parabola ℚ) (t : ℚ) : ((val P t : ℚ) : ℝ) = val (liftP P) (t:ℝ) := by
  unfold val
  simp only [liftP]
  push_cast
  rfl

theorem cast_vertex (P : Parabola ℚ) : ((vertex P : ℚ) : ℝ) = vertex (liftP P) := by
  unfold vertex
  simp only [liftP]
  push_cast
  rfl

theorem cast_dual (D : Pack ℚ) (u v : ℚ) :
    liftP (dual D u v) = dual (liftD D) (u:ℝ) (v:ℝ) := by
  simp only [dual,liftD,liftP]
  push_cast
  rfl

theorem cast_pack (P : Parabola ℚ) (θ χ s K r h₀ h₁ h₂ : ℚ) :
    liftD (pack P θ χ s K r h₀ h₁ h₂) =
      pack (liftP P) θ χ s K r h₀ h₁ h₂ := by
  simp only [pack,liftD,liftP]
  push_cast
  rfl

theorem cast_nq (p a a₀ : ℚ) (fix : Bool) :
    liftP (nq p a a₀ fix) = nq (p:ℝ) a a₀ fix := by
  cases fix <;> simp only [nq, jy, liftP, Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> rfl

theorem cast_rq (r : ℚ) (fix : Bool) : ((rq r fix : ℚ) : ℝ) = rq (r:ℝ) fix := by
  cases fix <;> simp only [rq, Bool.false_eq_true, ↓reduceIte]
  push_cast
  rfl

theorem cast_mu (z : ℚ) : ((mu z : ℚ) : ℝ) = mu (z : ℝ) := by
  unfold mu
  have h : (z:ℝ) < 1/10 ↔ z < 1/10 := by rw [← Rat.cast_lt (K:=ℝ)]; push_cast; rfl
  have k : (z:ℝ) < 1/5 ↔ z < 1/5 := by rw [← Rat.cast_lt (K:=ℝ)]; push_cast; rfl
  simp only [h,k]
  split_ifs <;> norm_num

theorem cast_rho (z : ℚ) : ((rho z : ℚ) : ℝ) = rho (z : ℝ) := by
  unfold rho
  push_cast
  rfl

theorem cast_kbound (l h : ℚ) : ((kbound l h : ℚ) : ℝ) = kbound (l:ℝ) h := by
  unfold kbound
  push_cast
  rfl

theorem cast_acut (l : ℚ) : ((acut l : ℚ) : ℝ) = acut (l:ℝ) := by
  unfold acut
  push_cast
  rw [cast_mu,cast_rho]

theorem cast_dcut (d h : ℚ) : ((dcut d h : ℚ) : ℝ) = dcut (d:ℝ) h := by
  unfold dcut
  push_cast
  rw [cast_rho]

theorem cast_block (θ d χ s a₀ cU a l h : ℚ) (fixed : Bool) :
    liftD (block θ d χ s a₀ cU a l h fixed) =
      block (θ:ℝ) d χ s a₀ cU a l h fixed := by
  unfold block
  rw [cast_pack,cast_nq,cast_kbound,cast_rq,cast_acut,cast_dcut]
  push_cast
  rfl

theorem cast_rat (x : QPt) : (rat x : ℝ) = x.toReal := by
  unfold rat QPt.toReal
  push_cast
  rfl

theorem cast_twice (x : QPt) : (twice x).toReal = 2*x.toReal := by
  unfold twice QPt.toReal
  push_cast
  ring

end Arbor.HighRow.Imag
end
end

section
noncomputable section
namespace Arbor.HighRow.Imag

theorem parabola_cut {P : Parabola ℝ} {l h y t : ℝ}
    (hl : l ≤ y) (hh : y ≤ h) (hf : val P l ≤ t) (hg : val P h ≤ t)
    (ha : 0 ≤ P.a ∨ vertex P ≤ l ∨ h ≤ vertex P ∨ val P (vertex P) ≤ t) :
    val P y ≤ t := by
  have left : P.a*(y+l)+P.b ≤ 0 → val P y ≤ t := by
    intro hk
    unfold val at hf ⊢
    linarith only [hf,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) hk]
  have right : 0 ≤ P.a*(h+y)+P.b → val P y ≤ t := by
    intro hk
    unfold val at hg ⊢
    linarith only [hg,mul_nonneg (sub_nonneg.mpr hh) hk]
  by_cases hc : 0 ≤ P.a
  · rcases le_total (P.a*(y+l)+P.b) 0 with hy|hy
    · exact left hy
    · apply right
      linarith only [hy,mul_nonneg hc (sub_nonneg.mpr (hl.trans hh))]
  have hn : 2*P.a < 0 := by linarith only [hc]
  rcases ha.resolve_left hc with h₁ | h₂ | h₃
  · apply left
    have h₄ := (div_le_iff_of_neg hn).1 h₁
    linarith only [h₄,mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) (sub_nonneg.mpr hl)]
  · apply right
    have h₄ := (le_div_iff_of_neg hn).1 h₂
    linarith only [h₄,mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) (sub_nonneg.mpr hh)]
  · have eq : 2*P.a*vertex P = -P.b := by
      unfold vertex
      exact mul_div_cancel₀ _ hn.ne
    have he := congrArg (fun z => z*(y-vertex P)) eq
    unfold val at h₃ ⊢
    linarith only [h₃,he,mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) (sq_nonneg (y-vertex P))]

theorem checkQ_sound {P : Parabola ℚ} {l h t : ℚ} (hc : checkQ P l h t = true)
    {y : ℝ} (hl : (l:ℝ) ≤ y) (hh : y ≤ (h:ℝ)) :
    val (liftP P) y ≤ (t:ℝ) := by
  simp only [checkQ, Bool.and_eq_true, Bool.or_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hf,hg⟩,ha⟩ := hc
  refine parabola_cut hl hh ?_ ?_ ?_
  · rw [← cast_val]
    exact Rat.cast_le.mpr hf
  · rw [← cast_val]
    exact Rat.cast_le.mpr hg
  · rcases ha with ((hc|hc)|hc)|hc
    · exact Or.inl (Rat.cast_nonneg.mpr hc)
    · exact Or.inr (Or.inl (by rw [← cast_vertex]; exact Rat.cast_le.mpr hc))
    · exact Or.inr (Or.inr (Or.inl (by rw [← cast_vertex]; exact Rat.cast_le.mpr hc)))
    · exact Or.inr (Or.inr (Or.inr (by rw [← cast_vertex, ← cast_val]; exact Rat.cast_le.mpr hc)))

end Arbor.HighRow.Imag
end
end

section
noncomputable section
namespace Arbor.HighRow.Imag

theorem eliminate_N {p a a₀ N : ℝ} (b : ℝ) {fixed : Bool}
    (hj : 0 < jy p a) (hn : fixed = true → N = 0) :
    p*(7/10*b+3/10*(a₀+N))^2 - a*(b-1-N)^2 - 9/20*N^2 ≤ val (nq p a a₀ fixed) b := by
  cases fixed
  · let k := 21/100*p+a
    let m := 9/100*p*a₀-a
    have hs := sq_nonneg (jy p a*N - (k*b+m))
    rw [← mul_le_mul_iff_of_pos_left hj]
    unfold val nq
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h0 := ne_of_gt hj
    field_simp
    unfold jy at hs ⊢
    unfold k m at hs
    linarith only [hs]
  · rw [hn rfl]
    simp only [val,nq,↓reduceIte]
    exact le_of_eq (by ring)

theorem eliminate_f {r f : ℝ} (e : ℝ) {fixed : Bool}
    (hr : r < 2/5) (hf : fixed = true → f = 0) :
    r*(e+f)^2-2/5*f^2 ≤ rq r fixed*e^2 := by
  cases fixed
  · have hp : 0 < 2/5-r := sub_pos.mpr hr
    simp only [rq,Bool.false_eq_true,↓reduceIte]
    rw [div_mul_eq_mul_div _ (2/5-r)]
    apply (le_div_iff₀ hp).2
    linarith only [sq_nonneg ((2/5-r)*f-r*e)]
  · simp only [hf rfl,rq,↓reduceIte]
    exact le_of_eq (by ring)

theorem weak_linear {u v d x e : ℝ} (hul : -(1/2) ≤ u) (huh : u ≤ 1/2-49/200*d)
    (hvl : 0 ≤ v) (hvh : v ≤ 3/2) :
    49/200*d*max e 0-1/2*|e|-3/2*max 0 (-(7/25)*x-e) ≤ (-u+v)*e+7/25*v*x := by
  have hneg := le_max_left (0:ℝ) (-(7/25)*x-e)
  have hx := le_max_right (0:ℝ) (-(7/25)*x-e)
  have hy := (mul_le_mul_of_nonneg_left hx hvl).trans (mul_le_mul_of_nonneg_right hvh hneg)
  rcases le_total e 0 with h|h
  · rw [max_eq_right h,abs_of_nonpos h]
    linarith only [hy,mul_le_mul_of_nonpos_right hul h]
  · rw [max_eq_left h,abs_of_nonneg h]
    linarith only [hy,mul_le_mul_of_nonneg_right huh h]

def formula (D : Pack ℝ) (y d e : ℝ) : ℝ :=
  val D.p y + (D.start - 2*D.slope*y)*e - D.delta*e^2 +
    (49/200*d*max e 0-1/2*|e|-3/2*max 0 (-(7/25)*(1-y)-e))

theorem dual_gain {D : Pack ℝ} {u v d : ℝ} (y e : ℝ) (hD : 0 < D.delta)
    (hul : -(1/2) ≤ u) (huh : u ≤ 1/2-49/200*d) (hvl : 0 ≤ v) (hvh : v ≤ 3/2) :
    formula D y d e ≤ val (dual D u v) y := by
  apply le_trans (add_le_add_right (weak_linear (x:=1-y) (e:=e) hul huh hvl hvh)
    (val D.p y + (D.start-2*D.slope*y)*e - D.delta*e^2))
  set L := D.start-u+v
  have hs : (L-2*D.slope*y)*e - D.delta*e^2 ≤ (L-2*D.slope*y)^2/(4*D.delta) := by
    apply (le_div_iff₀ (by positivity)).2
    linarith only [sq_nonneg (2 * D.delta * e - (L-2*D.slope*y))]
  calc
    _ = val D.p y + 7/25*v*(1-y) + ((L-2*D.slope*y)*e - D.delta*e^2) := by
      unfold L
      ring
    _ ≤ val D.p y + 7/25*v*(1-y) + (L-2*D.slope*y)^2/(4*D.delta) := by gcongr
    _ = _ := by
      simp only [val, dual, L]
      field_simp
      ring

end Arbor.HighRow.Imag
end
end

section
noncomputable section
namespace Arbor.HighRow.Imag

open BridgeLemmas Fund

theorem rho_anti {u v : ℝ} (h : u ≤ v) : rho v ≤ rho u := by
  unfold rho
  exact min_le_min le_rfl (min_le_min (by linarith) (by linarith))

theorem mu_incr {u v : ℝ} (h : u ≤ v) : mu u ≤ mu v := by
  unfold mu
  split_ifs <;> linarith

theorem acut_le {l z : ℝ} (hl0 : 0 ≤ l) (hl : l ≤ z) : acut l ≤ max 0 (-aval z) := by
  unfold acut aval
  apply max_le_max le_rfl
  change _ ≤ -(2*rho z-mu z-9/20*z^2)
  linarith only [pow_le_pow_left₀ hl0 hl 2,rho_anti hl,mu_incr hl]

theorem dcut_le {d h z δ : ℝ} (hz : 0 < z) (hh : z ≤ h) (hd : d ≤ 1) (hδ : 0 ≤ δ) :
    dcut d h * (z*δ) ≤ (1-d) * bval z * δ := by
  have hm : rho h-9/10*h^2 ≤ rho z-9/10*z^2 := by
    linarith only [pow_le_pow_left₀ hz.le hh 2,rho_anti hh]
  unfold dcut bval
  have hn := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hd))
    (mul_nonneg hz.le hδ)
  change _ ≤ (1-d)*(z * (rho z-9/10*z^2))*δ
  linarith only [hn]

theorem rebate {z l h δ s d x : ℝ} (e : ℝ) (hz : 0 < z) (hl₀ : 0 ≤ l)
    (hl : l ≤ z) (hh : z ≤ h) (hd : d ≤ 1) (hs : 0 ≤ s) (hδ : 0 ≤ δ) (hx : x = 1-z*δ) :
    acut l + dcut d h*(1-x) + 9/20*l^2*(1-x)^2 + 11/1000 + 211/1000*s +
    1/2*|e| + 3/2*max 0 (-(7/25)*x-e) ≤
    M z 1 x e + (1+s)*C z - d*bval z*δ := by
  rw [hx,show M z 1 (1-z*δ) e+(1+s)*C z = M z 1 (1-z*δ) e + C z + s*C z by ring,
    M_high,show (18:ℝ)/25*(1-z*δ)-(1-z*δ+e) = -(7/25)*(1-z*δ)-e by ring]
  have h₁ := acut_le hl₀ hl
  have h₂ := dcut_le hz hh hd hδ
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl₀ hl 2) (sq_nonneg (z*δ))
  have h₄ := mul_le_mul_of_nonneg_left (C_lower hz.le) hs
  linarith only [h₁,h₂,h₃,h₄]

def raw (P : Parabola ℝ) (θ d χ s k r h₀ h₁ h₂ x e : ℝ) : ℝ :=
  θ/5 + val P (x+e) + r*e^2-θ*(x+e)+3/10*θ*x + 49/200*d*max e 0 -
    (χ*k-7/25)*e^2 -
    (h₀+h₁*(1-x)+h₂*(1-x)^2+11/1000+211/1000*s+1/2*|e|+3/2*max 0 (-(7/25)*x-e))

theorem raw_eq (P : Parabola ℝ) (θ d χ s k r h₀ h₁ h₂ x e : ℝ) :
    raw P θ d χ s k r h₀ h₁ h₂ x e =
    formula (pack P θ χ s k r h₀ h₁ h₂) (1-x) d e := by
  unfold raw formula
  rw [show 1-(1-x) = x by ring]
  simp only [pack,val]
  ring

theorem reduce {z θ d χ s δ x e N f a₀ cU a l h : ℝ} {fixed : Bool}
    (hz : 0 < z) (hl : l ≤ z) (hh : z ≤ h)
    (hδ : 0 ≤ δ) (hx : x = 1-z*δ) (hf : fixed = true → N = 0 ∧ f = 0)
    (hθ : 0 ≤ θ) (hd : d ≤ 1) (hχ : 0 ≤ χ) (hs : 0 ≤ s) (hc : 0 ≤ cU)
    (hl₀ : 0 ≤ l) (hj : 0 < jy (5/4*θ*h) a) (hr : cU*θ*h/2 < 2/5) :
    imagV z θ d χ s δ x e N f a₀ cU a ≤
    formula (block θ d χ s a₀ cU a l h fixed) (1-x) d e := by
  have h₀ : kbound l h ≤ K z := (K_fork_ge_grid_lb hl₀ hz hl hh).trans (K_bridge hz)
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ hχ) (sq_nonneg e)
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 5/4*θ by positivity))
    (sq_nonneg (7/10*(x+e)+3/10*(a₀+N)))
  have h₃ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (mul_nonneg hc hθ)) (sq_nonneg (e+f))
  have h₄ := rebate e hz hl₀ hl hh hd hs hδ hx
  have h₅ := eliminate_N (a₀:=a₀) (fixed:=fixed) (x+e) hj (fun h => (hf h).1)
  have h₆ := eliminate_f (fixed:=fixed) e hr (fun h => (hf h).2)
  rw [block,← raw_eq]
  unfold imagV raw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

end Arbor.HighRow.Imag
end
end

section
noncomputable section
namespace Arbor.HighRow
open RatIntervalCert

namespace Imag

theorem checkPair_sound {D : Pack ℚ} {d lim : ℚ} {a b : QPt} {w : QPt × QPt}
    {y : ℝ} (e : ℝ) (hD : 0 < D.delta) (hc : checkPair D d lim a b w = true)
    (hl : a.toReal ≤ y) (hh : y ≤ b.toReal) :
    formula (liftD D) y (d:ℝ) e ≤ -(lim:ℝ) := by
  simp only [checkPair,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hul,huh⟩,hvl⟩,hvh⟩,hcheck⟩ := hc
  rw [← cast_rat] at hl hh
  have hb := checkQ_sound hcheck hl hh
  rw [cast_dual,Rat.cast_neg] at hb
  apply le_trans _ hb
  apply dual_gain _ _ (Rat.cast_pos.mpr hD)
  · have h := Rat.cast_le (K:=ℝ) |>.mpr hul
    push_cast at h
    exact h
  · have h := Rat.cast_le (K:=ℝ) |>.mpr huh
    push_cast at h
    exact h
  · exact Rat.cast_nonneg.mpr hvl
  · have h := Rat.cast_le (K:=ℝ) |>.mpr hvh
    push_cast at h
    exact h

theorem checkPieces {D : Pack ℚ} {d lim : ℚ} {h : QPt}
    {pieces : List (QPt × QPt × QPt × QPt)} (e : ℝ) (hD : 0 < D.delta)
    (hc : checkCoverW ⟨0,1⟩ (twice h) (checkPair D d lim) pieces = true)
    {y : ℝ} (hl : 0 ≤ y) (hh : y ≤ 2*h.toReal) :
    formula (liftD D) y (d:ℝ) e ≤ -(lim:ℝ) := by
  apply checkCoverW_sound (PropP:=fun x => formula (liftD D) x (d:ℝ) e ≤ -(lim:ℝ)) hc _ y
  · simpa only [QPt.toReal, Int.cast_zero, Int.cast_one, zero_div] using hl
  · rwa [cast_twice]
  · intro a b w _ _ _ hcheck x h₁ h₂
    exact checkPair_sound e hD hcheck h₁ h₂

theorem checks_sound {θ d χ s cU a l h : ℚ} {D : Pack ℚ}
    (hc : checks θ d χ s cU a l h D = true) :
    0 ≤ (θ:ℝ) ∧ (d:ℝ) ≤ 1 ∧ 0 ≤ (χ:ℝ) ∧ 0 ≤ (s:ℝ) ∧ 0 ≤ (cU:ℝ) ∧
      0 ≤ (l:ℝ) ∧ 0 < jy (5/4*(θ:ℝ)*h) a ∧ (cU:ℝ)*θ*h/2 < 2/5 ∧ 0 < D.delta := by
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp,hd⟩,hχ⟩,hs⟩,hu⟩,hl⟩,hj⟩,hr⟩,hδ⟩ := hc
  refine ⟨Rat.cast_nonneg.mpr hp,?_, Rat.cast_nonneg.mpr hχ,Rat.cast_nonneg.mpr hs,
    Rat.cast_nonneg.mpr hu,Rat.cast_nonneg.mpr hl,?_,?_,hδ⟩
  · exact_mod_cast hd
  · have ht := Rat.cast_pos (K:=ℝ) |>.mpr hj
    unfold jy at ht
    push_cast at ht
    exact ht
  · have ht := Rat.cast_lt (K:=ℝ) |>.mpr hr
    push_cast at ht
    exact ht

end Imag

open Imag
theorem imag_bound {θ d χ s a₀ cU a lo hi lim : QPt} {fixed : Bool}
    {pieces : List (QPt × QPt × QPt × QPt)} {z δ x e N f : ℝ}
    (hcheck : checkImag θ d χ s a₀ cU a lo hi lim fixed pieces = true)
    (hz : 0 < z) (hu : z ≤ Fund.q) (hd : 0 ≤ δ) (hd' : δ ≤ 2)
    (hx : x = 1-z*δ) (hl : lo.toReal ≤ z) (hh : z ≤ hi.toReal)
    (hf : fixed = true → N = 0 ∧ f = 0) :
    imagV z θ.toReal d.toReal χ.toReal s.toReal δ x e N f a₀.toReal cU.toReal a.toReal ≤
      -lim.toReal := by
  simp only [checkImag,Bool.and_eq_true] at hcheck
  obtain ⟨hc,hb⟩ := hcheck
  obtain ⟨hθ,hdr,hχ,hs,hcU,hlo,hj,hr,hDelta⟩ := checks_sound hc
  have hy₀ := sub_nonneg.mpr (x_in hz.le hu hd hd' hx).2
  have hy₁ : 1-x ≤ 2*hi.toReal := by
    linarith only [hx,hh,mul_le_mul_of_nonneg_left hd' hz.le]
  have htop := checkPieces e hDelta hb hy₀ hy₁
  rw [cast_block] at htop
  simp only [cast_rat] at htop hθ hdr hχ hs hcU hlo hj hr
  exact (Imag.reduce hz hl hh hd hx hf hθ hdr hχ hs hcU hlo hj hr).trans htop

end Arbor.HighRow
end
end

section
noncomputable section

namespace Arbor.HighRow

open RatIntervalCert

def Branch (θ d n χ s a₀ cU a : ℝ) (cW : ℝ → ℝ) (fixed : Bool) : Prop :=
  ∀ {z X W R F E δ x e N f : ℝ}, Shape z n X W R F →
    0 ≤ δ → δ ≤ 2 → x = 1-z*δ → (fixed = true → N = 0 ∧ f = 0) →
    VGoal z θ d χ s δ x e R F X W E N f a₀ cU (cW z) a

def Works (n χ s a₀ cU a : ℝ) (cW : ℝ → ℝ) (fixed : Bool) : Prop :=
  ∀ {θ d t : ℝ}, Tier θ d t → Branch θ d n χ s a₀ cU a cW fixed

theorem fee_mono {z l : ℝ} (hl : 0 ≤ l) (hz : l ≤ z) (b : Bool) (w : ℝ) :
    Re.fee b w l ≤ Re.fee b w z := by
  cases b
  · exact le_rfl
  · simp only [Re.fee,↓reduceIte]
    exact max_le_max le_rfl (by linarith only [pow_le_pow_left₀ hl hz 2])

theorem part_real {r : Factors} {lo hi : QPt} {part : Part} {z X W R F E : ℝ}
    (hp : checkPart r lo hi part = true) (ht : ∃ t : ℝ, Tier r.θ.toReal r.d.toReal t)
    (hs : Shape z r.n.toReal X W R F) (hl : lo.toReal ≤ z) (hu : z ≤ hi.toReal) :
    realV z r.θ.toReal r.d.toReal r.cU.toReal (Re.fee r.low r.cW.toReal z) X W R F E ≤
      part.1.toReal := by
  rw [checkPart,Bool.and_eq_true] at hp
  have hg := Re.check_sound hp.1
  simp only [Re.cast_fee,Imag.cast_rat] at hg
  exact Re.re_bound ⟨hs,hg,hl,hu,fee_mono hg.lpos hl _ _,ht⟩

theorem table_sound {r : Factors} {ps : Table} (hc : checkV r ps = true)
    (ht : ∃ t : ℝ, Tier r.θ.toReal r.d.toReal t) :
    Branch r.θ.toReal r.d.toReal r.n.toReal r.χ.toReal r.s.toReal
      r.a₀.toReal r.cU.toReal r.a.toReal (Re.fee r.low r.cW.toReal) r.fixed := by
  intro z X W R F E δ x e N f hs hd hd' hx hf
  let Goal := fun z : ℝ => Shape z r.n.toReal X W R F → x = 1-z*δ →
    VGoal z r.θ.toReal r.d.toReal r.χ.toReal r.s.toReal δ x e R F X W E N f
      r.a₀.toReal r.cU.toReal (Re.fee r.low r.cW.toReal z) r.a.toReal
  have h : Goal z := by
    unfold checkV at hc
    refine checkCoverW_sound (PropP:=Goal) hc ?_ z ?_ ?_
    · intro lo hi part _ _ _ hp ζ hl hu hζ hx'
      have h1 := part_real (E:=E) hp ht hζ hl hu
      rw [checkPart,Bool.and_eq_true] at hp
      exact zipV h1 (imag_bound hp.2 hζ.zpos hζ.zle hd hd' hx' hl hu hf)
    · simpa [QPt.toReal] using hs.zpos.le
    · simpa [QPt.toReal,Fund.q] using hs.zle
  exact h hs hx

theorem interp {z θ χ s δ x e R F X W E N f a₀ cU cW a : ℝ}
    (h1 : VGoal z (1/2) 1 χ s δ x e R F X W E N f a₀ cU cW a)
    (h2 : VGoal z 1 1 χ s δ x e R F X W E N f a₀ cU cW a)
    (hθ : 1/2 ≤ θ) (hθ' : θ ≤ 1) :
    VGoal z θ 1 χ s δ x e R F X W E N f a₀ cU cW a := by
  unfold VGoal vCost spent at h1 h2 ⊢
  have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hθ')
  have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hθ)
  linarith only [h3,h4]

theorem three {n χ s a₀ cU a : ℝ} {cW : ℝ → ℝ} {fixed : Bool}
    (h1 : Branch (1/2) 1 n χ s a₀ cU a cW fixed)
    (h2 : Branch 1 1 n χ s a₀ cU a cW fixed)
    (h3 : Branch (33/20) 0 n χ s a₀ cU a cW fixed) :
    Works n χ s a₀ cU a cW fixed := by
  intro θ d t ht
  rcases ht with ⟨hθ,hθ',rfl,_⟩ | ⟨rfl,rfl,_⟩
  · intro z X W R F E δ x e N f hs hd hd' hx hf
    exact interp (h1 hs hd hd' hx hf) (h2 hs hd hd' hx hf) hθ hθ'
  · exact h3

end Arbor.HighRow
end
end

section
noncomputable section
namespace Arbor.HighRow

open Mesh RatIntervalCert

private theorem baseHalf : ∃ t, Tier (1/2) 1 t :=
  ⟨3/4,Or.inl (by norm_num)⟩
private theorem baseOne : ∃ t, Tier 1 1 t :=
  ⟨3/4,Or.inl (by norm_num)⟩
private theorem baseTop : ∃ t, Tier (33/20) 0 t :=
  ⟨1,Or.inr (by norm_num)⟩

theorem proveOne : Works 2 (67/50) 0 1 (11/20) (11/60) BridgeLemmas.cWLeafE false := by
  apply three
  · have hx := @table_sound _ _ okOneHalf
      (by norm_num [parOneHalf,QPt.toReal]; exact baseHalf)
    norm_num [parOneHalf,QPt.toReal,Re.fee] at hx
    exact @hx
  · have hx := @table_sound _ _ okOneOne
      (by norm_num [parOneOne,QPt.toReal]; exact baseOne)
    norm_num [parOneOne,QPt.toReal,Re.fee] at hx
    exact @hx
  · have hx := @table_sound _ _ okOneTop
      (by norm_num [parOneTop,QPt.toReal]; exact baseTop)
    norm_num [parOneTop,QPt.toReal,Re.fee] at hx
    exact @hx

theorem proveMatch : Works 2 (67/50) 0 0 (11/20) 0 BridgeLemmas.cWLeafE false := by
  apply three
  · have hx := @table_sound _ _ okMatchHalf
      (by norm_num [parMatchHalf,QPt.toReal]; exact baseHalf)
    norm_num [parMatchHalf,QPt.toReal,Re.fee] at hx
    exact @hx
  · have hx := @table_sound _ _ okMatchOne
      (by norm_num [parMatchOne,QPt.toReal]; exact baseOne)
    norm_num [parMatchOne,QPt.toReal,Re.fee] at hx
    exact @hx
  · have hx := @table_sound _ _ okMatchTop
      (by norm_num [parMatchTop,QPt.toReal]; exact baseTop)
    norm_num [parMatchTop,QPt.toReal,Re.fee] at hx
    exact @hx

theorem proveTriple : Works 2 1 1 1 (11/20) 0 (fun _ => 1/20) false := by
  apply three
  · have hx := @table_sound _ _ okTripleHalf
      (by norm_num [parTripleHalf,QPt.toReal]; exact baseHalf)
    norm_num [parTripleHalf,QPt.toReal,Re.fee] at hx
    exact @hx
  · have hx := @table_sound _ _ okTripleOne
      (by norm_num [parTripleOne,QPt.toReal]; exact baseOne)
    norm_num [parTripleOne,QPt.toReal,Re.fee] at hx
    exact @hx
  · have hx := @table_sound _ _ okTripleTop
      (by norm_num [parTripleTop,QPt.toReal]; exact baseTop)
    norm_num [parTripleTop,QPt.toReal,Re.fee] at hx
    exact @hx

theorem proveAll : Works 2 1 1 (-1) (11/20) 0 (fun _ => 1/20) false := by
  apply three
  · have hx := @table_sound _ _ okAllHalf
      (by norm_num [parAllHalf,QPt.toReal]; exact baseHalf)
    norm_num [parAllHalf,QPt.toReal,Re.fee] at hx
    exact @hx
  · have hx := @table_sound _ _ okAllOne
      (by norm_num [parAllOne,QPt.toReal]; exact baseOne)
    norm_num [parAllOne,QPt.toReal,Re.fee] at hx
    exact @hx
  · have hx := @table_sound _ _ okAllTop
      (by norm_num [parAllTop,QPt.toReal]; exact baseTop)
    norm_num [parAllTop,QPt.toReal,Re.fee] at hx
    exact @hx

theorem proveFixed : Works 2 1 0 (-1) (1/2) 0 (fun _ => 1/20) true := by
  apply three
  · have hx := @table_sound _ _ okFixedHalf
      (by norm_num [parFixedHalf,QPt.toReal]; exact baseHalf)
    norm_num [parFixedHalf,QPt.toReal,Re.fee] at hx
    exact @hx
  · have hx := @table_sound _ _ okFixedOne
      (by norm_num [parFixedOne,QPt.toReal]; exact baseOne)
    norm_num [parFixedOne,QPt.toReal,Re.fee] at hx
    exact @hx
  · have hx := @table_sound _ _ okFixedTop
      (by norm_num [parFixedTop,QPt.toReal]; exact baseTop)
    norm_num [parFixedTop,QPt.toReal,Re.fee] at hx
    exact @hx

theorem proveCross : Works 1 1 0 1 (13/20) (63/400) (fun _ => 3/20) false := by
  apply three
  · have hx := @table_sound _ _ okCrossHalf
      (by norm_num [parCrossHalf,QPt.toReal]; exact baseHalf)
    norm_num [parCrossHalf,QPt.toReal,Re.fee] at hx
    exact @hx
  · have hx := @table_sound _ _ okCrossOne
      (by norm_num [parCrossOne,QPt.toReal]; exact baseOne)
    norm_num [parCrossOne,QPt.toReal,Re.fee] at hx
    exact @hx
  · have hx := @table_sound _ _ okCrossTop
      (by norm_num [parCrossTop,QPt.toReal]; exact baseTop)
    norm_num [parCrossTop,QPt.toReal,Re.fee] at hx
    exact @hx

theorem row_v {z n X W R F E δ x e N f θ d t χ s a₀ cU cW a : ℝ}
    (hs : Shape z n X W R F) (ht : Tier θ d t) (hd : 0 ≤ δ) (hd' : δ ≤ 2)
    (hx : x = 1-z*δ) (hk : Kind z n a₀ χ s cU cW a X E N f) :
    VGoal z θ d χ s δ x e R F X W E N f a₀ cU cW a := by
  rcases hk with H|H|H|H
  · rcases H with ⟨rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact proveOne ht hs hd hd' hx (by simp)
    · exact proveMatch ht hs hd hd' hx (by simp)
  · rcases H with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl|rfl⟩
    · exact proveTriple ht hs hd hd' hx (by simp)
    · exact proveAll ht hs hd hd' hx (by simp)
  · rcases H with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact proveFixed ht hs hd hd' hx (by simp)
  · rcases H with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact proveCross ht hs hd hd' hx (by simp)

end Arbor.HighRow
end
end

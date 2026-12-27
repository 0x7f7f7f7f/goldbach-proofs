import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Mixed
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Tripod
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Book
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Negative

section
namespace Arbor.LowMixed

open RatIntervalCert
open HighRow.Imag (kbound rat)

namespace Co

section
variable {α : Type} [Field α]

def m (v : Bool) : α := if v then 297/1600 else 0
def tc (v : Bool) : α := if v then 0 else 23/20
def gam (v : Bool) : α := if v then 77/750 else 0
def nu (v : Bool) : α := if v then 0 else 13/40
def tax (v : Bool) : α := if v then 33/20 else 0
def py (v : Bool) : α := if v then 9/40 else 17/100
def offset (v : Bool) : α :=
  if v then 297/1600 else 23/20-3*(13/10-2*(77/750)-(33/20)^2/(4*(23/20)))
def lin (v : Bool) : α := 21/5*m v+2*tc v
def a (v : Bool) (z : α) := 1/24+(441/100*m v+tc v)*z
def b (v : Bool) (z : α) := 1/12+231/50*m v*z
def c (v : Bool) (z : α) := 1/6+121/25*m v*z
def j (v : Bool) (z : α) := 11/5*m v*z
def H (v : Bool) (z : α) := z/24+121/100*m v*z^2
def base (z : α) := 1/3+8/3*z
def chance (l : α) := 1-l/(49/120)

def topB (v : Bool) (h : α) := H v h+j v h+7/5*gam v-3/10-py v
def gA (v : Bool) (l h : α) := h*(lin v+b v h)-l*base l-nu v
def gB (v : Bool) (l h : α) := nu v-l*(lin v-4*(a v h+gam v)+base l)
def gE (v : Bool) (l h X : α) :=
  h*(lin v+b v h*X)+2*H v h*X+j v h+2*gam v-l*base l-49/200
def gapCost (v : Bool) (h X gap : α) := (py v+3/5*gam v+h*(lin v+b v h*X))*gap

def den (v : Bool) (h : α) := 9/5-c v h
def P (v : Bool) (h : α) := a v h+gam v+(b v h)^2/den v h
def slope (v : Bool) (h ε u : α) :=
  9/5*b v h*ε/den v h-tax v-21/5*(297/1600)*u-b v h*(22/5*(297/1600)*u)/den v h
def cap (v : Bool) (h ε u : α) :=
  (9/20*c v h-9/10*ε*(22/5*(297/1600)*u)+(22/5*(297/1600)*u)^2/4)/den v h

variable [LinearOrder α]

def leaf (l : α) := max (211/1000) (if 1/5 ≤ l then 905/2000-(1-l)/3 else 0)
def ep (z : α) := max 0 z
def kid (v : Bool) (l h : α) :=
  (2*ep (gA v l h)^2+ep (gB v l h)^2)/(28/25)
def re (v : Bool) (l h X gap : α) :=
  topB v h*X + gapCost v h X gap + ep (gE v l h X)^2/(3/5) + kid v l h
def rmax (v : Bool) (l h : α) :=
  max (re v l h 0 0)
    (max (re v l h 1 (chance l)) (re v l h (1-2*h) (chance l)))
def delta (v : Bool) (l h : α) := kbound l h-7/25-P v h
def margin (p L ρ h : α) := max 0 (max (p*h+L+99/200+ρ) (L/2+49/200+ρ))
def im (v : Bool) (l h ε u : α) :=
  let p := P v h
  let L := slope v h ε u
  cap v h ε u + h*margin p L (HighRow.Imag.rho l) h +
    (ep (2*p*h+L-1/2)^2+ep (-2-L)^2)/(4*delta v l h)
def imax (v : Bool) (l h : α) :=
  let w : α := if v then 0 else 1
  max (max (im v l h 1 0) (im v l h (-1) 0)) (max (im v l h 1 w) (im v l h (-1) w))
end

def verify (v : Bool) (l h : ℚ) : Bool :=
  decide (0 ≤ l) && decide (h ≤ (49/120:ℚ)) &&
  decide (2*(a v h+gam v)*h ≤ py v+l*lin v) &&
  decide (0 ≤ lin v-4*(a v h+gam v)+base l) &&
  decide (0 ≤ lin v-4*a v h-2*b v h+base l+11/5*m v) &&
  decide (0 < den v h) && decide (0 < delta v l h) &&
  decide (rmax v l h+imax v l h+offset v ≤ 2*leaf l)

def check (v : Bool) (l h : QPt) : Bool := verify v (rat l) (rat h)
end Co

end Arbor.LowMixed
end

section
namespace Arbor.LowMixed.Co

open RatIntervalCert

def gridV : List (QPt × QPt) := [
  (⟨0,1⟩, ⟨1,10⟩),
  (⟨1,10⟩, ⟨3,20⟩),
  (⟨3,20⟩, ⟨7,40⟩),
  (⟨7,40⟩, ⟨1,5⟩),
  (⟨1,5⟩, ⟨409,1920⟩),
  (⟨409,1920⟩, ⟨217,960⟩),
  (⟨217,960⟩, ⟨153,640⟩),
  (⟨153,640⟩, ⟨121,480⟩),
  (⟨121,480⟩, ⟨509,1920⟩),
  (⟨509,1920⟩, ⟨1043,3840⟩),
  (⟨1043,3840⟩, ⟨89,320⟩),
  (⟨89,320⟩, ⟨1093,3840⟩),
  (⟨1093,3840⟩, ⟨559,1920⟩),
  (⟨559,1920⟩, ⟨73,240⟩),
  (⟨73,240⟩, ⟨203,640⟩),
  (⟨203,640⟩, ⟨317,960⟩),
  (⟨317,960⟩, ⟨659,1920⟩),
  (⟨659,1920⟩, ⟨57,160⟩),
  (⟨57,160⟩, ⟨367,960⟩),
  (⟨367,960⟩, ⟨49,120⟩)]

theorem verifiedV : checkCover ⟨0,1⟩ ⟨49,120⟩ (check true) gridV = true := by decide +kernel

def gridU : List (QPt × QPt) := [
  (⟨0,1⟩, ⟨1,10⟩),
  (⟨1,10⟩, ⟨3,20⟩),
  (⟨3,20⟩, ⟨1,5⟩),
  (⟨1,5⟩, ⟨217,960⟩),
  (⟨217,960⟩, ⟨121,480⟩),
  (⟨121,480⟩, ⟨89,320⟩),
  (⟨89,320⟩, ⟨73,240⟩),
  (⟨73,240⟩, ⟨317,960⟩),
  (⟨317,960⟩, ⟨57,160⟩),
  (⟨57,160⟩, ⟨49,120⟩)]

theorem verifiedU : checkCover ⟨0,1⟩ ⟨49,120⟩ (check false) gridU = true := by decide +kernel

end Arbor.LowMixed.Co
end

section
namespace Arbor.LowMixed.Co

open RatIntervalCert HighRow.Imag

theorem cast_m (v : Bool) : ((m v : ℚ) : ℝ) = m v := by
  cases v <;> simp [m]

theorem cast_tc (v : Bool) : ((tc v : ℚ) : ℝ) = tc v := by
  cases v <;> simp [tc]

theorem cast_gam (v : Bool) : ((gam v : ℚ) : ℝ) = gam v := by
  cases v <;> simp [gam]

theorem cast_nu (v : Bool) : ((nu v : ℚ) : ℝ) = nu v := by
  cases v <;> simp [nu]

theorem cast_tax (v : Bool) : ((tax v : ℚ) : ℝ) = tax v := by
  cases v <;> simp [tax]

theorem cast_py (v : Bool) : ((py v : ℚ) : ℝ) = py v := by
  cases v <;> simp [py]

theorem cast_offset (v : Bool) : ((offset v : ℚ) : ℝ) = offset v := by
  cases v <;> simp [offset]

theorem cast_lin (v : Bool) : ((lin v : ℚ) : ℝ) = lin v := by
  simp [lin,cast_m,cast_tc]

theorem cast_a (v : Bool) (z : ℚ) : ((a v z : ℚ) : ℝ) = a v (z:ℝ) := by
  simp [a,cast_m,cast_tc]

theorem cast_b (v : Bool) (z : ℚ) : ((b v z : ℚ) : ℝ) = b v (z:ℝ) := by
  simp [b,cast_m]

theorem cast_c (v : Bool) (z : ℚ) : ((c v z : ℚ) : ℝ) = c v (z:ℝ) := by
  simp [c,cast_m]

theorem cast_j (v : Bool) (z : ℚ) : ((j v z : ℚ) : ℝ) = j v (z:ℝ) := by
  simp [j,cast_m]

theorem cast_H (v : Bool) (z : ℚ) : ((H v z : ℚ) : ℝ) = H v (z:ℝ) := by
  simp [H,cast_m]

theorem cast_base (z : ℚ) : ((base z : ℚ) : ℝ) = base (z:ℝ) := by
  simp [base]

theorem cast_chance (z : ℚ) : ((chance z : ℚ) : ℝ) = chance (z:ℝ) := by
  simp [chance]

theorem cast_topB (v : Bool) (z : ℚ) : ((topB v z : ℚ) : ℝ) = topB v (z:ℝ) := by
  simp [topB,cast_H,cast_j,cast_gam,cast_py]

theorem cast_gA (v : Bool) (l h : ℚ) : ((gA v l h : ℚ) : ℝ) = gA v (l:ℝ) (h:ℝ) := by
  simp [gA,cast_lin,cast_b,cast_base,cast_nu]

theorem cast_gB (v : Bool) (l h : ℚ) : ((gB v l h : ℚ) : ℝ) = gB v (l:ℝ) (h:ℝ) := by
  simp [gB,cast_nu,cast_a,cast_gam,cast_base,cast_lin]

theorem cast_gE (v : Bool) (l h X : ℚ) : ((gE v l h X : ℚ) : ℝ) = gE v (l:ℝ) (h:ℝ) (X:ℝ) := by
  simp [gE,cast_lin,cast_b,cast_H,cast_j,cast_gam,cast_base]

theorem cast_gapCost (v : Bool) (h X gap : ℚ) : ((gapCost v h X gap : ℚ) : ℝ) = gapCost v (h:ℝ) (X:ℝ) (gap:ℝ) := by
  simp [gapCost,cast_py,cast_gam,cast_lin,cast_b]

theorem cast_den (v : Bool) (h : ℚ) : ((den v h : ℚ) : ℝ) = den v (h:ℝ) := by
  simp [den,cast_c]

theorem cast_P (v : Bool) (h : ℚ) : ((P v h : ℚ) : ℝ) = P v (h:ℝ) := by
  simp [P,cast_a,cast_gam,cast_b,cast_den]

theorem cast_slope (v : Bool) (h s u : ℚ) : ((slope v h s u : ℚ) : ℝ) = slope v (h:ℝ) (s:ℝ) (u:ℝ) := by
  simp [slope,cast_b,cast_den,cast_tax]

theorem cast_cap (v : Bool) (h s u : ℚ) : ((cap v h s u : ℚ) : ℝ) = cap v (h:ℝ) (s:ℝ) (u:ℝ) := by
  simp [cap,cast_c,cast_den]

theorem cast_ep (z : ℚ) : ((ep z : ℚ) : ℝ) = ep (z:ℝ) := by
  simp [ep]

theorem cast_kid (v : Bool) (l h : ℚ) : ((kid v l h : ℚ) : ℝ) = kid v (l:ℝ) (h:ℝ) := by
  simp [kid,cast_ep,cast_gA,cast_gB]

theorem cast_re (v : Bool) (l h X gap : ℚ) : ((re v l h X gap : ℚ) : ℝ) = re v (l:ℝ) (h:ℝ) (X:ℝ) (gap:ℝ) := by
  simp [re,cast_topB,cast_gapCost,cast_ep,cast_gE,cast_kid]

theorem cast_rmax (v : Bool) (l h : ℚ) : ((rmax v l h : ℚ) : ℝ) = rmax v (l:ℝ) (h:ℝ) := by
  simp [rmax,cast_re,cast_chance]

theorem cast_delta (v : Bool) (l h : ℚ) : ((delta v l h : ℚ) : ℝ) = delta v (l:ℝ) (h:ℝ) := by
  simp [delta,cast_kbound,cast_P]

theorem cast_margin (p L ρ h : ℚ) : ((margin p L ρ h : ℚ) : ℝ) = margin (p:ℝ) (L:ℝ) (ρ:ℝ) (h:ℝ) := by
  simp [margin]

theorem cast_im (v : Bool) (l h s u : ℚ) : ((im v l h s u : ℚ) : ℝ) = im v (l:ℝ) (h:ℝ) (s:ℝ) (u:ℝ) := by
  simp [im,cast_P,cast_slope,cast_cap,cast_margin,cast_rho,cast_ep,cast_delta]

theorem cast_imax (v : Bool) (l h : ℚ) : ((imax v l h : ℚ) : ℝ) = imax v (l:ℝ) (h:ℝ) := by
  cases v <;> simp [imax,cast_im]

end Arbor.LowMixed.Co
end

section
noncomputable section
namespace Arbor.LowMixed

open RatIntervalCert

namespace Co

structure Good (v : Bool) (l h : ℝ) : Prop where
  l0 : 0 ≤ l
  hq : h ≤ Fund.q
  temp : 2*(a v h+gam v)*h ≤ py v+l*lin v
  elog : 0 ≤ lin v-4*(a v h+gam v)+base l
  nlog : 0 ≤ lin v-4*a v h-2*b v h+base l+11/5*m v
  dpos : 0 < den v h
  ppos : 0 < delta v l h
  verified : rmax v l h+imax v l h+offset v ≤ 2*leaf l

theorem cast_leaf (l : ℚ) : ((leaf l : ℚ) : ℝ) = leaf (l:ℝ) := by
  have hh : (1:ℝ)/5 ≤ l ↔ (1:ℚ)/5 ≤ l := by
    rw [← Rat.cast_le (K:=ℝ)]
    push_cast
    rfl
  simp only [leaf,hh]
  split_ifs <;> norm_num

theorem verify_sound {v : Bool} {l h : ℚ} (hv : verify v l h = true) :
    Good v l h := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨A,B⟩,C⟩,D⟩,E⟩,F⟩,G⟩,H⟩ := hv
  refine ⟨Rat.cast_nonneg.mpr A,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [Fund.q] using (Rat.cast_le (K:=ℝ)).mpr B
  · simpa [cast_a,cast_gam,cast_py,cast_lin] using (Rat.cast_le (K:=ℝ)).mpr C
  · simpa [cast_lin,cast_a,cast_gam,cast_base] using (Rat.cast_le (K:=ℝ)).mpr D
  · simpa [cast_lin,cast_a,cast_b,cast_base,cast_m] using (Rat.cast_le (K:=ℝ)).mpr E
  · simpa only [cast_den] using (Rat.cast_pos (K:=ℝ)).mpr F
  · simpa only [cast_delta] using (Rat.cast_pos (K:=ℝ)).mpr G
  · simpa [cast_rmax,cast_imax,cast_offset,cast_leaf] using (Rat.cast_le (K:=ℝ)).mpr H

end Co

open Co

structure Box (v : Bool) (l h z γ : ℝ) : Prop where
  hz : 0 < z
  lo : l ≤ z
  hi : z ≤ h
  good : Co.Good v l h
  g0 : 0 ≤ γ
  gg : γ ≤ gam v

theorem boxes {v : Bool} {z γ : ℝ} (hz : 0 < z) (hu : z ≤ Fund.q)
    (h0 : 0 ≤ γ) (hg : γ ≤ gam v) :
    ∃ l h, Box v l h z γ := by
  have h : ∃ tbl, checkCover ⟨0,1⟩ ⟨49,120⟩ (check v) tbl = true := by
    cases v
    · exact ⟨gridU,verifiedU⟩
    · exact ⟨gridV,verifiedV⟩
  obtain ⟨tbl,hv⟩ := h
  refine checkCover_sound (PropP:=fun t => 0 < t → ∃ l h, Box v l h t γ)
    hv ?_ z ?_ ?_ hz
  · intro a b _ _ _ hv' t ha hb ht
    have hs := verify_sound (show verify v (HighRow.Imag.rat a) (HighRow.Imag.rat b) = true from hv')
    rw [HighRow.Imag.cast_rat,HighRow.Imag.cast_rat] at hs
    exact ⟨_,_,ht,ha,hb,hs,h0,hg⟩
  · simpa [QPt.toReal] using hz.le
  · simpa [QPt.toReal,Fund.q] using hu

namespace Box
variable {v : Bool} {l h z γ : ℝ} (w : Box v l h z γ)
include w

theorem hzq : z ≤ Fund.q := w.hi.trans w.good.hq

theorem h0 : 0 ≤ h := w.hz.le.trans w.hi

theorem kl : HighRow.Imag.kbound l h ≤ Fund.K z :=
  (BridgeLemmas.K_fork_ge_grid_lb w.good.l0 w.hz w.lo w.hi).trans (Fund.K_bridge w.hz)

theorem cl : leaf l ≤ Fund.C z := by
  unfold leaf
  apply max_le (Fund.C_lower w.hz.le)
  split_ifs with hv
  · have h1 : BridgeLemmas.rho0 z ≤ (1-z)/3 := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : BridgeLemmas.muStar z = 447/1000 := by
      unfold BridgeLemmas.muStar
      split_ifs with h1 h2
      · linarith only [w.lo,hv,h1]
      · linarith only [w.lo,hv,h2]
      · rfl
    unfold Fund.C BridgeLemmas.SLeaf
    linarith only [h1,h2,Fund.T_lower z,w.lo]
  · linarith only [Fund.C_lower w.hz.le]

theorem rho_hi : BridgeLemmas.rho0 z ≤ HighRow.Imag.rho l := by
  unfold BridgeLemmas.rho0 HighRow.Imag.rho
  exact min_le_min le_rfl (min_le_min (by linarith only [w.lo]) (by linarith only [w.lo]))

end Box

end Arbor.LowMixed
end
end

section
noncomputable section
namespace Arbor.LowMixed

open Co

def rcost (v : Bool) (z γ R F X W E ei el : ℝ) : ℝ :=
  (a v z+γ)/z*R^2 + b v z*R*(X+E) + lin v*R + H v z*(X+E)^2 +
    (j v z+2*γ)*(X+E) - (py v+3/5*γ)*W - 3/10*X + nu v*(ei+el) -
    20/9*Fund.K z*F^2 - base z*z*(|ei|+|el|+|E|) - 7/25*(ei^2+el^2+E^2) -
    49/200*max 0 E - 13/40*max 0 el

def icost (v : Bool) (z γ x B N ε u : ℝ) : ℝ :=
  (B/2+N+ε/2)^2/6 + m v*z*(21/10*B+11/5*(N+ε/2))^2 +
    (γ+tc v*z)*B^2 - tax v*B - 2*(297/1600)*u*(21/10*B+11/5*(N+ε/2)) +
    99/200*x - 9/5*N^2 - Fund.M z 0 x (B-x) - (Fund.K z-7/25)*(B-x)^2

structure Row (z D X W : ℝ) : Prop where
  d0 : 0 ≤ D
  d2 : D ≤ 2
  x0 : 0 ≤ X
  x1 : X ≤ 1
  w2 : W ≤ 2
  gap : W < X → 1-2*z ≤ X ∧ X-W ≤ 1-z/Fund.q

theorem sqbound {A b : ℝ} (hA : 0 < A) (e : ℝ) :
    b*e ≤ A*e^2+b^2/(4*A) := by
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (2*A*e-b)]

theorem pbound {A b y : ℝ} (hA : 0 < A) (hy : 0 ≤ y) :
    b*y-A*y^2 ≤ ep b^2/(4*A) := by
  linarith only [sqbound (b:=ep b) hA y,
    mul_le_mul_of_nonneg_right (show b ≤ ep b from le_max_right _ _) hy]

theorem quad_ends {a b c l h x M : ℝ} (ha : 0 ≤ a) (hl : l ≤ x) (hh : x ≤ h)
    (hu : a*l^2+b*l+c ≤ M) (hv : a*h^2+b*h+c ≤ M) : a*x^2+b*x+c ≤ M := by
  rcases hl.eq_or_lt with rfl|hlt
  · exact hu
  have ht : 0 < h-l := by linarith
  have h1 := sub_nonneg.mpr hl
  have h2 := sub_nonneg.mpr hh
  have h3 : 0 ≤ a*(h-l)*(x-l)*(h-x) := by positivity
  apply le_of_mul_le_mul_left _ ht
  linarith only [mul_le_mul_of_nonneg_left hu h2, mul_le_mul_of_nonneg_left hv h1,h3]

theorem m0 (v : Bool) : 0 ≤ (m v : ℝ) := by cases v <;> norm_num [m]
theorem tc0 (v : Bool) : 0 ≤ (tc v : ℝ) := by cases v <;> norm_num [tc]
theorem py0 (v : Bool) : 0 ≤ (py v : ℝ) := by cases v <;> norm_num [py]
theorem lin0 (v : Bool) : 0 ≤ (lin v : ℝ) := by
  unfold lin
  have hm := m0 v
  have ht := tc0 v
  positivity
theorem base0 {z : ℝ} (hz : 0 ≤ z) : 0 ≤ base z := by unfold base; positivity
theorem a0 (v : Bool) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ a v z := by
  unfold a
  have hm := m0 v
  have ht := tc0 v
  positivity
theorem b0 (v : Bool) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ b v z := by
  unfold b
  have hm := m0 v
  positivity
theorem H0 (v : Bool) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ H v z := by
  unfold H
  have hm := m0 v
  positivity

namespace Box
variable {v : Bool} {l h z γ : ℝ} (w : Box v l h z γ)
include w

theorem gcap : 0 ≤ (gam v : ℝ) := w.g0.trans w.gg
theorem baselo : base l ≤ base z := by unfold base; linarith only [w.lo]
theorem zbase : l*base l ≤ z*base z :=
  mul_le_mul w.lo w.baselo (base0 w.good.l0) w.hz.le
theorem gap0 : 0 ≤ chance l :=
  sub_nonneg.mpr ((div_le_one Fund.q_pos).mpr (w.lo.trans w.hzq))

theorem a_hi : a v z ≤ a v h := by
  unfold a
  linarith only [mul_le_mul_of_nonneg_left w.hi (m0 v),mul_le_mul_of_nonneg_left w.hi (tc0 v)]
theorem b_hi : b v z ≤ b v h := by
  unfold b
  linarith only [mul_le_mul_of_nonneg_left w.hi (m0 v)]
theorem j_hi : j v z ≤ j v h := by
  unfold j
  linarith only [mul_le_mul_of_nonneg_left w.hi (m0 v)]
theorem H_hi : H v z ≤ H v h := by
  unfold H
  linarith only [w.hi,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w.hz.le w.hi 2) (m0 v)]

end Box

end Arbor.LowMixed
end
end

section
noncomputable section
namespace Arbor.LowMixed

open Co

variable {v : Bool} {l h z γ D X W E ei el R F : ℝ}

def lgt (v : Bool) (z γ D X : ℝ) :=
  z*(lin v + b v z*X - 2*(a v z+γ)*D)

def ncoef (v : Bool) (z γ D X : ℝ) :=
  lgt v z γ D X + 2*H v z*X + j v z+2*γ-b v z*z*D

def temp (v : Bool) (z γ D X W : ℝ) :=
  (H v z*X+j v z+2*γ-3/10)*X-(py v+3/5*γ)*W-
    z*(lin v+b v z*X)*(W-X)+(a v z+γ)*z*(2*D*(W-X)-D^2)

def posErr (v : Bool) (z γ D X ei el : ℝ) :=
  (nu v-lgt v z γ D X)*(ei+el)-z*base z*(|ei|+|el|)-7/25*(ei^2+el^2)-13/40*max 0 el

def negErr (v : Bool) (z γ D X E : ℝ) :=
  ncoef v z γ D X*E-z*base z*|E|-3/20*E^2-49/200*max 0 E

theorem r_exact (v : Bool) (γ : ℝ) (hz : 0 < z) (hr : R = z*(X+E-(W+ei+el)))
    (hf : F = R+z*D) :
    rcost v z γ R F X W E ei el =
      temp v z γ D X W + posErr v z γ D X ei el + negErr v z γ D X E +
      ((a v z+γ)/z-20/9*Fund.K z)*F^2 + b v z*F*E + (H v z-13/100)*E^2 := by
  unfold rcost temp posErr negErr ncoef lgt
  rw [hf,hr]
  field_simp
  ring

theorem r_head (w : Box v l h z γ) :
    67/100 + (a v z+γ)/z ≤ 20/9*Fund.K z := by
  have hz := w.hz
  have h1 : z*(1/(12*z))=1/12 := by field_simp
  have h2 := mul_le_mul_of_nonneg_left (Fund.K_left z) hz.le
  have hk := mul_le_mul_of_nonneg_right w.gg (show 0 ≤ (1:ℝ) by norm_num)
  have hq : z ≤ 49/120 := w.hzq
  rw [← le_sub_iff_add_le',div_le_iff₀ hz]
  cases v <;> norm_num [a,m,tc,gam] at hk ⊢ <;> linarith only [h1,h2,hk,hq,hz]

theorem r_cross (w : Box v l h z γ) (F E : ℝ) :
    ((a v z+γ)/z-20/9*Fund.K z)*F^2 + b v z*F*E + (H v z-13/100)*E^2 ≤ 0 := by
  have hz := w.hz.le
  have hu : z ≤ 49/120 := w.hzq
  have hb : b v z ≤ 217/500 := by
    cases v <;> norm_num [b,m]; linarith only [hu]
  have hH : H v z ≤ 11/200 := by
    cases v <;> norm_num [H,m] <;> linarith only [hu,pow_le_pow_left₀ hz hu 2]
  have hc : b v z*F*E ≤ 217/500*|F*E| := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (le_abs_self (F*E)) (b0 v hz)).trans
      (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
  rw [abs_mul] at hc
  have hh := sq_nonneg (4*|F| - 13/10*|E|)
  have hq : 217/500*|F| *|E| ≤ (67/100)*F^2+(3/40)*E^2 := by
    have hhh : 0 ≤ 67/100*|F|^2+3/40*|E|^2-217/500*|F| *|E| := by
      linarith only [hh,sq_nonneg |F|,sq_nonneg |E|]
    rw [sq_abs,sq_abs] at hhh
    exact sub_nonneg.mp hhh
  linarith only [hc,hq,mul_le_mul_of_nonneg_right (r_head w) (sq_nonneg F),
    mul_le_mul_of_nonneg_right hH (sq_nonneg E)]

theorem r_drop (w : Box v l h z γ) (hr : R = z*(X+E-(W+ei+el)))
    (hf : F = R+z*D) :
    rcost v z γ R F X W E ei el ≤ temp v z γ D X W + posErr v z γ D X ei el +
      negErr v z γ D X E := by
  rw [r_exact v γ w.hz hr hf]
  linarith only [r_cross w F E]

end Arbor.LowMixed
end
end

section
noncomputable section
namespace Arbor.LowMixed
open Co

variable {v : Bool} {l h z γ D X W E ei el R F : ℝ}

theorem lo_lgt (w : Box v l h z γ) (r : Row z D X W) :
    z*(lin v-4*(a v h+γ)) ≤ lgt v z γ D X := by
  unfold lgt
  apply mul_le_mul_of_nonneg_left _ w.hz.le
  linarith only [w.a_hi, mul_nonneg (b0 v w.hz.le) r.x0,
    mul_le_mul_of_nonneg_left r.d2 (add_nonneg (a0 v w.hz.le) w.g0)]

theorem hi_lgt (w : Box v l h z γ) (r : Row z D X W) :
    lgt v z γ D X ≤ h*(lin v + b v h*X) := by
  have h1 : 0 ≤ lin v+b v h*X := add_nonneg (lin0 v) (mul_nonneg (b0 v w.h0) r.x0)
  unfold lgt
  refine le_trans (mul_le_mul_of_nonneg_left ?_ w.hz.le) (mul_le_mul_of_nonneg_right w.hi h1)
  linarith only [mul_le_mul_of_nonneg_right w.b_hi r.x0,
    mul_nonneg (add_nonneg (a0 v w.hz.le) w.g0) r.d0]

theorem first_lgt (w : Box v l h z γ) (r : Row z D X W) :
    lgt v z γ D X - nu v - z*base z ≤ gA v l h := by
  unfold gA
  linarith only [hi_lgt w r,w.zbase,
    mul_le_mul_of_nonneg_left r.x1 (mul_nonneg w.h0 (b0 v w.h0))]

theorem second_lgt (w : Box v l h z γ) (r : Row z D X W) :
    nu v - lgt v z γ D X - z*base z ≤ gB v l h := by
  unfold gB
  linarith only [lo_lgt w r,mul_le_mul_of_nonneg_left w.gg w.hz.le,
    mul_le_mul_of_nonneg_left w.baselo w.hz.le,mul_le_mul_of_nonneg_right w.lo w.good.elog]

theorem gB_cap (w : Box v l h z γ) : gB v l h ≤ 13/40 := by
  have h : nu v ≤ (13/40:ℝ) := by cases v <;> norm_num [nu]
  unfold gB
  linarith only [h,mul_nonneg w.good.l0 w.good.elog]

theorem lo_ncoef (w : Box v l h z γ) (r : Row z D X W) :
    -(z*base z) ≤ ncoef v z γ D X := by
  have h1 := mul_le_mul_of_nonneg_right w.b_hi w.hz.le
  have h2 := mul_le_mul_of_nonneg_left r.d2 (mul_nonneg (b0 v w.hz.le) w.hz.le)
  have h3 : 0 ≤ γ*(2-4*z) :=
    mul_nonneg w.g0 (by linarith only [show z ≤ 49/120 from w.hzq])
  unfold ncoef j
  linarith only [lo_lgt w r,h1,h2,h3,mul_nonneg w.hz.le w.good.nlog,
    mul_le_mul_of_nonneg_left w.baselo w.hz.le,mul_nonneg (H0 v w.hz.le) r.x0]

theorem hi_ncoef (w : Box v l h z γ) (r : Row z D X W) :
    ncoef v z γ D X - z*base z - 49/200 ≤ gE v l h X := by
  unfold ncoef gE
  linarith only [hi_lgt w r,mul_le_mul_of_nonneg_right w.H_hi r.x0,w.j_hi,w.gg,w.zbase,
    mul_nonneg (mul_nonneg (b0 v w.hz.le) w.hz.le) r.d0]

theorem single_cost {ei A B K L t : ℝ} (hA : -L-t ≤ A) (hB : L-t ≤ B) :
    L*ei - t*|ei| - 7/25*ei^2 - K*max 0 ei ≤ (ep A^2 + ep (B-K)^2)/(28/25) := by
  rcases le_total ei 0 with h|h
  · rw [max_eq_left h,abs_of_nonpos h]
    have hb := pbound (b:=A) (show (0:ℝ)<7/25 by norm_num) (neg_nonneg.mpr h)
    rw [show (4:ℝ)*(7/25)=28/25 by norm_num,div_div_eq_mul_div] at hb
    rw [div_div_eq_mul_div]
    linarith only [hb,mul_le_mul_of_nonneg_right hA (neg_nonneg.mpr h),sq_nonneg (ep (B-K))]
  · rw [max_eq_right h,abs_of_nonneg h]
    have hb := pbound (b:=B-K) (show (0:ℝ)<7/25 by norm_num) h
    rw [show (4:ℝ)*(7/25)=28/25 by norm_num,div_div_eq_mul_div] at hb
    rw [div_div_eq_mul_div]
    linarith only [hb,mul_le_mul_of_nonneg_right hB h,sq_nonneg (ep A)]

theorem pos_paid (w : Box v l h z γ) (r : Row z D X W) (ei el : ℝ) :
    posErr v z γ D X ei el ≤ kid v l h := by
  have h1 : -(nu v-lgt v z γ D X)-z*base z ≤ gA v l h := by linarith only [first_lgt w r]
  have hi := single_cost (ei:=ei) (K:=0) h1 (second_lgt w r)
  have hl := single_cost (ei:=el) (K:=13/40) h1 (second_lgt w r)
  have hb : ep (gB v l h-13/40) = 0 := max_eq_left (sub_nonpos.mpr (gB_cap w))
  rw [hb] at hl
  rw [sub_zero] at hi
  unfold posErr kid
  linarith only [hi,hl]

theorem neg_paid (w : Box v l h z γ) (r : Row z D X W) (E : ℝ) :
    negErr v z γ D X E ≤ gE v l h X*max 0 E - 3/20*(max 0 E)^2 := by
  unfold negErr
  rcases le_total E 0 with h|h
  · rw [max_eq_left h,abs_of_nonpos h]
    linarith only [mul_le_mul_of_nonpos_right (lo_ncoef w r) h,sq_nonneg E]
  · rw [max_eq_right h,abs_of_nonneg h]
    linarith only [mul_le_mul_of_nonneg_right (hi_ncoef w r) h]

end Arbor.LowMixed
end
end

section
noncomputable section
namespace Arbor.LowMixed
open Co

variable {v : Bool} {l h z γ D X W E ei el R F : ℝ}

theorem short_cost (w : Box v l h z γ) (r : Row z D X W) :
    (H v z*X+j v z+2*γ-3/10-(py v+3/5*γ))*X ≤ topB v h*X := by
  apply mul_le_mul_of_nonneg_right _ r.x0
  unfold topB
  linarith only [w.H_hi,w.j_hi,w.gg,mul_le_mul_of_nonneg_left r.x1 (H0 v w.hz.le)]

theorem main_temp (w : Box v l h z γ) (r : Row z D X W) (hx : X ≤ W) :
    temp v z γ D X W ≤ topB v h*X := by
  have h0 := sub_nonneg.mpr hx
  have h1 : W-X ≤ 2 := by linarith only [r.w2,r.x0]
  have h2 : 2*D*(W-X)-D^2 ≤ 2*(W-X) := by
    linarith only [sq_nonneg (D-(W-X)),mul_le_mul_of_nonneg_right h1 h0]
  have ht : 2*(a v z+γ)*z ≤ py v+z*lin v := by
    have hp := mul_le_mul (add_le_add w.a_hi w.gg) w.hi w.hz.le (add_nonneg (a0 v w.h0) w.gcap)
    linarith only [w.good.temp,hp,mul_le_mul_of_nonneg_right w.lo (lin0 v)]
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (add_nonneg (a0 v w.hz.le) w.g0) w.hz.le)
  have h4 := mul_nonneg (mul_nonneg (mul_nonneg w.hz.le (b0 v w.hz.le)) r.x0) h0
  unfold temp
  linarith only [short_cost w r,h3,h4,mul_le_mul_of_nonneg_right ht h0,mul_nonneg w.g0 h0]

theorem alt_temp (w : Box v l h z γ) (r : Row z D X W) (hx : W < X) :
    temp v z γ D X W ≤ topB v h*X + gapCost v h X (chance l) := by
  have h0 := sub_nonneg.mpr hx.le
  have h1 : X-W ≤ chance l :=
    (r.gap hx).2.trans (sub_le_sub_left (div_le_div_of_nonneg_right w.lo Fund.q_pos.le) _)
  have h2 : 2*D*(W-X)-D^2 ≤ 0 := by
    linarith only [mul_nonpos_of_nonneg_of_nonpos r.d0 (sub_nonpos.mpr hx.le),sq_nonneg D]
  have h3 := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (add_nonneg (a0 v w.hz.le) w.g0) w.hz.le) h2
  have ha := add_nonneg (lin0 v) (mul_nonneg (b0 v w.h0) r.x0)
  have hb := mul_le_mul w.hi (add_le_add_right (mul_le_mul_of_nonneg_right w.b_hi r.x0) (lin v))
    (add_nonneg (lin0 v) (mul_nonneg (b0 v w.hz.le) r.x0)) w.h0
  have ht := mul_le_mul (add_le_add (add_le_add_right
    (mul_le_mul_of_nonneg_left w.gg (show (0:ℝ)≤3/5 by norm_num)) (py v)) hb)
    h1 h0 (add_nonneg (add_nonneg (py0 v) (mul_nonneg (by norm_num) w.gcap)) (mul_nonneg w.h0 ha))
  unfold temp gapCost
  linarith only [short_cost w r,h3,ht]

def line (v : Bool) (l h X gap Y : ℝ) :=
  topB v h*X + gapCost v h X gap + gE v l h X*Y - 3/20*Y^2 + kid v l h

theorem line_re (v : Bool) (l h X gap : ℝ) {Y : ℝ} (hy : 0 ≤ Y) :
    line v l h X gap Y ≤ re v l h X gap := by
  unfold line re
  have hb := pbound (b:=gE v l h X) (show (0:ℝ)<3/20 by norm_num) hy
  rw [show (4:ℝ)*(3/20)=3/5 by norm_num,div_div_eq_mul_div] at hb
  rw [div_div_eq_mul_div]
  linarith only [hb]

theorem line_mono (v : Bool) (l h Y X a b gap M : ℝ)
    (ha : a ≤ X) (hb : X ≤ b)
    (hl : line v l h a gap Y ≤ M) (hu : line v l h b gap Y ≤ M) :
    line v l h X gap Y ≤ M := by
  rcases ha.eq_or_lt with rfl|hlt
  · exact hl
  have ht : 0 < b-a := by linarith
  have hb' := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hb)
  have ha' := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ha)
  apply le_of_mul_le_mul_left _ ht
  unfold line gapCost gE at *
  linarith only [ha',hb']

theorem line_top (w : Box v l h z γ) (r : Row z D X W) {Y : ℝ} (hy : 0 ≤ Y) :
    temp v z γ D X W + kid v l h + (gE v l h X*Y-3/20*Y^2) ≤ rmax v l h := by
  have h1 := (line_re v l h 1 (chance l) hy).trans
    (show re v l h 1 (chance l) ≤ rmax v l h from (le_max_left _ _).trans (le_max_right _ _))
  rcases le_or_gt X W with hx|hx
  · have hm : line v l h 1 0 Y ≤ rmax v l h := by
      have hp := add_nonneg (add_nonneg (py0 v) (mul_nonneg (by norm_num : (0:ℝ)≤3/5) w.gcap))
        (mul_nonneg w.h0 (add_nonneg (lin0 v) (mul_nonneg (b0 v w.h0) (by norm_num : (0:ℝ)≤1))))
      unfold line gapCost at h1 ⊢
      linarith only [h1,mul_nonneg hp w.gap0]
    have h2 := (line_re v l h 0 0 hy).trans (show re v l h 0 0 ≤ rmax v l h from le_max_left _ _)
    have h3 := line_mono v l h Y X 0 1 0 _ r.x0 r.x1 h2 hm
    unfold line gapCost at h3
    linarith only [h3,main_temp w r hx]
  · have h2 := (line_re v l h (1-2*h) (chance l) hy).trans
      (show re v l h (1-2*h) (chance l) ≤ rmax v l h from (le_max_right _ _).trans (le_max_right _ _))
    have hx0 : 1-2*h ≤ X := by linarith only [(r.gap hx).1,w.hi]
    have h3 := line_mono v l h Y X (1-2*h) 1 (chance l) _ hx0 r.x1 h2 h1
    unfold line at h3
    linarith only [h3,alt_temp w r hx]

theorem real_bound (w : Box v l h z γ) (r : Row z D X W)
    (hr : R = z*(X+E-(W+ei+el))) (hf : F=R+z*D) :
    rcost v z γ R F X W E ei el ≤ rmax v l h := by
  linarith only [r_drop w hr hf,pos_paid w r ei el,neg_paid w r E,
    line_top w r (le_max_left 0 E)]

end Arbor.LowMixed
end
end

section
noncomputable section
namespace Arbor.LowMixed

open Co

variable {v : Bool} {l h z γ x B N ε u : ℝ}

def kernelI (v : Bool) (z γ B N ε u : ℝ) :=
  (B/2+N+ε/2)^2/6 + m v*z*(21/10*B+11/5*(N+ε/2))^2 +
    (γ+tc v*z)*B^2 - tax v*B - 2*(297/1600)*u*(21/10*B+11/5*(N+ε/2)) - 9/5*N^2

theorem ik_step (w : Box v l h z γ) (B N ε u : ℝ) :
    kernelI v z γ B N ε u ≤ kernelI v h (gam v) B N ε u := by
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w.hi (m0 v))
    (sq_nonneg (21/10*B+11/5*(N+ε/2)))
  have h2 := mul_le_mul_of_nonneg_right (add_le_add w.gg
    (mul_le_mul_of_nonneg_left w.hi (tc0 v))) (sq_nonneg B)
  unfold kernelI
  linarith only [h1,h2]

theorem ik_expansion {v : Bool} (he : ε^2=1) (B N u : ℝ) :
    kernelI v h (gam v) B N ε u =
    (a v h+gam v)*B^2-(tax v+21/5*(297/1600)*u)*B-9/20 +
      (2*b v h*B+9/5*ε-22/5*(297/1600)*u)*(N+ε/2) - den v h*(N+ε/2)^2 := by
  unfold kernelI a b den c
  linarith only [he]

theorem ik_collapse (hden : 0 < den v h) (he : ε^2=1) (B u : ℝ) :
    (a v h+gam v)*B^2-(tax v+21/5*(297/1600)*u)*B-9/20 +
      (2*b v h*B+9/5*ε-22/5*(297/1600)*u)^2/(4*den v h) =
      P v h*B^2 + slope v h ε u*B + cap v h ε u := by
  unfold P Co.slope cap
  field_simp
  unfold den
  linarith only [he]

theorem ik_bound (w : Box v l h z γ) (he : ε^2=1) (B N u : ℝ) :
    kernelI v z γ B N ε u ≤ P v h*B^2 + slope v h ε u*B + cap v h ε u := by
  refine (ik_step w B N ε u).trans ?_
  rw [ik_expansion he,← ik_collapse w.good.dpos he]
  have h2 := sqbound (b:=2*b v h*B+9/5*ε-22/5*(297/1600)*u)
    w.good.dpos (N+ε/2)
  linarith only [h2]

theorem ppos (w : Box v l h z γ) : 0 ≤ P v h := by
  unfold P
  exact add_nonneg (add_nonneg (a0 v w.h0) w.gcap) (div_nonneg (sq_nonneg _) w.good.dpos.le)

theorem rhoBound {l : ℝ} : HighRow.Imag.rho l ≤ 13/50 :=
  min_le_left _ _

theorem main_slope {p h ρ L x : ℝ} (hp : 0 ≤ p) (hx0 : 0 ≤ x) (hx : x ≤ h) :
    p*x^2+(L+99/200+ρ)*x ≤ h*margin p L ρ h ∧
    (L/2+49/200+ρ)*x ≤ h*margin p L ρ h := by
  have h1 : 0 ≤ margin p L ρ h := le_max_left _ _
  have h2 : p*h+L+99/200+ρ ≤ margin p L ρ h :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h3 : L/2+49/200+ρ ≤ margin p L ρ h :=
    (le_max_right _ _).trans (le_max_right _ _)
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h2 hx0,mul_le_mul_of_nonneg_right hx h1,
      mul_le_mul_of_nonneg_left hx (mul_nonneg hp hx0)]
  · linarith only [mul_le_mul_of_nonneg_right h3 hx0,mul_le_mul_of_nonneg_right hx h1]

theorem margin_nn (p L ρ h : ℝ) : 0 ≤ margin p L ρ h := le_max_left _ _

theorem fee_between {p h ρ L x B : ℝ} (hp : 0 ≤ p) (hx0 : 0 ≤ x) (hx : x ≤ h)
    (hr : ρ ≤ 13/50) (hb : 0 ≤ B) (hb' : B ≤ x) :
    p*B^2 + L*B + (99/200+ρ)*x - p*(B-x)^2 -
      1/2*|B-x| - 3/2*max 0 (x/2-B) ≤ h*margin p L ρ h := by
  have hm := main_slope (ρ:=ρ) (L:=L) hp hx0 hx
  rw [abs_of_nonpos (sub_nonpos.mpr hb')]
  rcases le_total (x/2) B with h1|h1
  · rw [max_eq_left (sub_nonpos.mpr h1)]
    have hb2 := quad_ends (a:=0) (b:=2*p*x+L+1/2)
      (c:=(99/200+ρ)*x-p*x^2-x/2) (M:=h*margin p L ρ h) le_rfl h1 hb'
      (by linarith only [hm.2]) (by linarith only [hm.1])
    linarith only [hb2]
  · rw [max_eq_right (sub_nonneg.mpr h1)]
    have hb2 := quad_ends (a:=0) (b:=2*p*x+L+2)
      (c:=(99/200+ρ)*x-p*x^2-5/4*x) (M:=h*margin p L ρ h) le_rfl hb h1
      (by linarith only [mul_nonneg (hx0.trans hx) (margin_nn p L ρ h),mul_nonneg hp (sq_nonneg x),
        mul_le_mul_of_nonneg_right hr hx0,hx0]) (by linarith only [hm.2])
    linarith only [hb2]

end Arbor.LowMixed
end
end

section
noncomputable section
namespace Arbor.LowMixed
open Co

variable {v : Bool} {l h z γ x B N ε u : ℝ}

theorem fee_quad {p h ρ L x B t : ℝ} (hp : 0 ≤ p) (hx0 : 0 ≤ x) (hx : x ≤ h)
    (hr : ρ ≤ 13/50) (ht : 0 < t) :
    p*B^2 + L*B + (99/200+ρ)*x - (p+t)*(B-x)^2 -
      1/2*|B-x| - 3/2*max 0 (x/2-B) ≤
    h*margin p L ρ h + (ep (2*p*h+L-1/2)^2+ep (-2-L)^2)/(4*t) := by
  have hn := mul_nonneg (hx0.trans hx) (margin_nn p L ρ h)
  have hy : 0 < 4*t := by positivity
  rw [add_div]
  rcases le_total B 0 with hB|hB
  · have hg := pbound (A:=t) (b:=-2-L) ht (neg_nonneg.mpr hB)
    have h1 : B ≤ x := hB.trans hx0
    have h2 : B ≤ x/2 := by linarith
    rw [abs_of_nonpos (sub_nonpos.mpr h1),max_eq_right (sub_nonneg.mpr h2)]
    have hs : B^2 ≤ (B-x)^2 := by linarith only [sq_nonneg x,mul_nonpos_of_nonpos_of_nonneg hB hx0]
    linarith only [hg,hn,mul_le_mul_of_nonneg_right hr hx0,hx0,
      mul_le_mul_of_nonneg_left hs (add_nonneg hp ht.le),
      div_nonneg (sq_nonneg (ep (2*p*h+L-1/2))) hy.le]
  rcases le_total B x with hrx|hrx
  · have hh := fee_between (L:=L) hp hx0 hx hr hB hrx
    linarith only [hh,mul_nonneg ht.le (sq_nonneg (B-x)),
      div_nonneg (sq_nonneg (ep (2*p*h+L-1/2))) hy.le,div_nonneg (sq_nonneg (ep (-2-L))) hy.le]
  · have hg := pbound (A:=t) (b:=2*p*h+L-1/2) ht (sub_nonneg.mpr hrx)
    have hm := (main_slope (ρ:=ρ) (L:=L) hp hx0 hx).1
    rw [abs_of_nonneg (sub_nonneg.mpr hrx)]
    linarith only [hg,hm,div_nonneg (sq_nonneg (ep (-2-L))) hy.le,
      le_max_left (0:ℝ) (x/2-B),mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hx)) (sub_nonneg.mpr hrx)]

theorem single_im (w : Box v l h z γ) (he : ε^2=1)
    (hx0 : 0 ≤ x) (hx : x ≤ z) (B N u : ℝ) :
    icost v z γ x B N ε u ≤ im v l h ε u := by
  have hc := ik_bound w he B N u
  have h1 := fee_quad (L:=Co.slope v h ε u) (B:=B) (ppos w) hx0 (hx.trans w.hi)
    (rhoBound (l:=l)) w.good.ppos
  have h2 : (P v h+delta v l h)*(B-x)^2 ≤ (Fund.K z-7/25)*(B-x)^2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold delta
    linarith only [w.kl]
  unfold icost
  rw [Fund.M_low,show x+(B-x)=B by ring]
  unfold im Fund.templ
  dsimp only
  unfold kernelI at hc
  linarith only [hc,h1,h2,mul_le_mul_of_nonneg_right w.rho_hi hx0,
    mul_nonneg (sq_nonneg z) (sq_nonneg x)]

def endpoint (v : Bool) : ℝ := if v then 0 else 1

theorem extend_im (w : Box v l h z γ) (he : ε = 1 ∨ ε = -1)
    (hx0 : 0 ≤ x) (hx : x ≤ z) (B N : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ endpoint v) :
    icost v z γ x B N ε u ≤ imax v l h := by
  have he' : ε^2=1 := by rcases he with rfl|rfl <;> norm_num
  have hc := single_im w he' hx0 hx B N
  have h1 : icost v z γ x B N ε 0 ≤ imax v l h := by
    apply (hc 0).trans
    rcases he with rfl|rfl
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
  have h2 : icost v z γ x B N ε (endpoint v) ≤ imax v l h := by
    apply (hc (endpoint v)).trans
    rcases he with rfl|rfl
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  unfold icost at h1 h2 ⊢
  have h3 := quad_ends (a:=0) (b:=-2*(297/1600)*(21/10*B+11/5*(N+ε/2)))
    (c:=icost v z γ x B N ε 0) (M:=imax v l h) le_rfl hu0 hu
    (by unfold icost; linarith only [h1])
    (by unfold icost; linarith only [h2])
  unfold icost at h3
  linarith only [h3]

end Arbor.LowMixed
end
end

section
noncomputable section
namespace Arbor.LowMixed

open Co LowRow LowKernel GlobalTree

def negBit (r : Base) := side (r.t r.j) (r.c r.j) 0

def rval (r : Base) (v : Bool) (z γ : ℝ) :=
  rcost v z γ (remA r.v z) (r.v.F z) ((r.c r.j).entry.x z) (r.posX z)
    ((r.c r.j).entry.e z) ((r.c r.i).entry.e z) ((r.c r.l).entry.e z)

def ival (r : Base) (v : Bool) (z γ u : ℝ) :=
  icost v z γ (r.v.x z) (r.v.b z) (LowDual.nj r z) (negBit r) u

def budgetRow (r : Base) (z : ℝ) :=
  r.minCharge 1 2 z + r.posA 0 (13/40) z + negFee (r.c r.j).entry z

def FullRow (r : Base) (gift : Spec) : Prop :=
  ∀ z, 0 < z → z ≤ Fund.q → r.minCharge 1 2 z ≤ r.p.charge r.χ r.ω z + gift z

variable {r : Base} {z γ u : ℝ} {v : Bool}

theorem negBit_ok (h : (r.c r.j).entry.a 0=1) :
    negBit r = 1 ∨ negBit r = -1 := by
  unfold negBit side Entry.second
  cases e : r.t r.j <;> norm_num [bandSign,h]

theorem core_neg_eq (r : Base) (z : ℝ) :
    side (r.t r.j) (r.c r.j) z = 2*LowDual.nj r z+negBit r := by
  unfold LowDual.nj LowDual.jzero negBit
  ring

theorem pnt (r : Base) (hz : 0 < z) (hu : z ≤ Fund.q) :
    Row z r.D ((r.c r.j).entry.x z) (r.posX z) := by
  have hx := r.xk r.j hz hu
  refine ⟨r.D_bound.1,r.D_bound.2,hx.1,hx.2,?_,LowDual.gap r hz hu⟩
  unfold Base.posX
  linarith only [(r.xk r.i hz hu).2,(r.xk r.l hz hu).2]

theorem rem_real (r : Base) (z : ℝ) :
    remA r.v z = z*((r.c r.j).entry.x z+(r.c r.j).entry.e z-
      (r.posX z+(r.c r.i).entry.e z+(r.c r.l).entry.e z)) := by
  rw [r.rem_eq]
  unfold Base.posX Entry.e
  ring

theorem rv_iv (hz : 0 < z) (hu : z ≤ Fund.q) (ha : (r.c r.j).entry.a 0=1)
    (hg : 0 ≤ γ) (hg' : γ ≤ gam v) (hw : 0 ≤ u) (hw' : u ≤ endpoint v) :
    rval r v z γ + ival r v z γ u + offset v ≤ 2*Fund.C z := by
  obtain ⟨l,h,bx⟩ := boxes hz hu hg hg'
  have hr := real_bound bx (pnt r hz hu) (rem_real r z) (r.F_eq z)
  have hix := r.x_bound hz hu
  have hi := extend_im bx (negBit_ok ha) hix.1 hix.2 (r.v.b z) (LowDual.nj r z) hw hw'
  unfold rval ival
  linarith only [hr,hi,bx.good.verified,bx.cl]

theorem min_bound {gift : Spec} (h : FullRow r gift) (hz : 0 < z) (hu : z ≤ Fund.q) :
    budgetRow r z ≤ purse r 0 (13/40) (negFee (r.c r.j).entry) gift z := by
  unfold budgetRow purse
  linarith only [h z hz hu]

theorem core_v {R X : ℝ} (hz : 0 < z) (γ : ℝ) :
    ((R+z*X)/2)^2/z/6 + 297/1600*(1+R+(16/5-1)*((R+z*X)/2))^2 +
      γ*(R^2/z+2*X) =
    (a true z+γ)/z*R^2 + b true z*R*X + lin true*R + H true z*X^2 +
      (j true z+2*γ)*X + offset true := by
  norm_num [a,b,lin,H,j,offset,m,tc]
  field_simp
  ring

theorem core_u {R X : ℝ} (hz : 0 < z) :
    ((R+z*X)/2)^2/z/6 + 23/20*(1+R)^2 - dc =
    (a false z+0)/z*R^2 + b false z*R*X + lin false*R + H false z*X^2 +
      (j false z+2*0)*X + offset false := by
  norm_num [a,b,lin,H,j,offset,m,tc,dc]
  field_simp
  ring

theorem eval_v (r : Base) (hz : 0 < z) (γ : ℝ) :
    costV r full γ z - budgetRow r z =
    rval r true z γ + ival r true z γ 0 + offset true - 2*Fund.C z := by
  have hv := core_v (R:=remA r.v z) (X:=(r.c r.j).entry.b z) hz γ
  have hn := LowDual.nj_eq r z
  unfold costV budgetRow rval ival rcost icost clipTerm totY yr yi qq realQ imagQ qr qi
  unfold rates Base.minCharge Entry.M Base.posA negFee Base.posV Base.posX
  simp only [full,qual]
  rw [r.low]
  simp only [yr,yi,core_neg_eq r z,Entry.e,base,Fund.c]
  simp only [py,nu,tax,m,tc,↓reduceIte,zero_mul,add_zero,sub_zero,mul_zero, add_sub_cancel]
  norm_num at hn
  norm_num
  linarith only [hv,hn]

theorem eval_u (r : Base) (hz : 0 < z) (u : ℝ) :
    costU r full u z - budgetRow r z =
    rval r false z 0 + ival r false z 0 u + offset false - 2*Fund.C z := by
  have hv := core_u (R:=remA r.v z) (X:=(r.c r.j).entry.b z) hz
  simp only [mul_zero,add_zero] at hv
  have hn := LowDual.nj_eq r z
  unfold costU budgetRow rval ival rcost icost energy totY yr yi imagQ qi
  unfold rates Base.minCharge Entry.M Base.posA negFee Base.posU Base.posX
  simp only [full,qual]
  rw [r.low]
  simp only [yi,core_neg_eq r z,Entry.e,base,Fund.c]
  simp only [py,nu,tax,m,tc,↓reduceIte,Bool.false_eq_true,zero_mul,zero_add,add_zero,sub_zero,mul_zero, add_sub_cancel]
  norm_num at hn
  norm_num
  linarith only [hv,hn]

end Arbor.LowMixed
end
end

section
noncomputable section
namespace Arbor.LowMixed

open Co LowRow LowKernel

variable {W : Type*} [Fintype W] {A : W → W → Prop}
  {sp : SpeSplit A (bias A)} {r : Base} {cap : Fin 3 → ℝ}

theorem full_v (r : Base) (ha : (r.c r.j).entry.a 0 = 1)
    (γ : ℝ) (h0 : 0 ≤ γ) (hg : γ ≤ 77/750)
    (z : ℝ) (hz : 0 < z) (hu : z ≤ Fund.q) :
    costV r full γ z ≤ budgetRow r z := by
  have h := rv_iv (v:=true) (u:=0) hz hu ha h0 hg le_rfl le_rfl
  linarith only [h,eval_v r hz γ]

theorem full_u (r : Base) (ha : (r.c r.j).entry.a 0 = 1)
    (u : ℝ) (h0 : 0 ≤ u) (hw : u ≤ 1)
    (z : ℝ) (hz : 0 < z) (hu : z ≤ Fund.q) :
    costU r full u z ≤ budgetRow r z := by
  have h := rv_iv (v:=false) (γ:=0) hz hu ha le_rfl le_rfl h0 hw
  linarith only [h,eval_u r hz u]

theorem full_lift [Nonempty W] (x : Book sp r cap) {gift : Spec}
    (ha : (r.c r.j).entry.a 0 = 1) (hn : x.neg r.j)
    (hp : Interpolated x 0 (13/40) gift) (hc : FullRow r gift) :
    x.highPay (x.symL full) := by
  refine top_pay x (Or.inl rfl) hp hn ?_ ?_
  · exact fun γ h0 hg z hz hu => (full_v r ha γ h0 hg z hz hu).trans (min_bound hc hz hu)
  · exact fun u h0 hw z hz hu => (full_u r ha u h0 hw z hz hu).trans (min_bound hc hz hu)

theorem full_ok [Nonempty W] : FullOK sp r cap := by
  intro x hi hl hn ha h
  rcases h with h|h
  · refine full_lift x ha hn (plain hi hl) ?_
    intro z hz hu
    rw [add_zero]
    exact r.charge_bound r.ch (by linarith only [h]) hz hu
  · refine full_lift x ha hn (boost hi h) ?_
    intro z hz hu
    have hm := r.charge_one hz hu
    unfold Base.minCharge at hm ⊢
    linarith only [hm]

end Arbor.LowMixed
end
end

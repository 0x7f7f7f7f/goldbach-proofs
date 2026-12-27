import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Broad
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.RatIntervalCert

section
noncomputable section
namespace Arbor.Wide.Param
open BridgeLemmas

variable (p : Param)

def zA := p.l^2/6 + (p.mulA + p.J)*p.z
def zD :=
  max (5/27+p.z*(40/27-(p.mulA+17/20*p.δ)))
    (p.z*(20/9*Fund.kr p.z-(p.mulA+17/20*p.δ))) - p.l^2/6

def zL :=
  max (1/12+p.z*(2/3-7/25-p.quad.P))
    (p.z*(Fund.kr p.z-7/25-p.quad.P))

def tauHat :=
  p.w*p.ν*p.z*(p.mulC+p.mulB^2/p.zD)

def highHat (x : ℝ) :=
  p.quad.P*x^2+(2*p.quad.Q+3/10*p.θ-p.h)*x +
  p.z*(max 0 (2*p.quad.P*x+2*p.quad.Q-p.h-(1/2-49/200*p.δ)))^2/(4*p.zL)

def lowHat (x : ℝ) :=
  (3/10*p.θ-1/2-3/2*p.rho)*x +
  p.z*(max 0 (p.θ+2*p.quad.Q-2-2*(649/1000)*x))^2/(4*p.zL)

def imHat (x : ℝ) :=
  p.quad.T+max (max (p.highHat x) (p.imag.mid x)) (p.lowHat x)

def capHat :=
  max (p.imHat p.lo - p.bonus p.lo) (p.imHat p.hi-p.bonus p.hi)

def totalHat := p.real.cap+p.w*(p.capHat-p.ret)-p.leaves*Fund.C p.z

theorem zA_eq (hz : 0 < p.z) : p.zA = p.z*p.real.a := by
  simp only [zA,real]
  field_simp
  ring

theorem zK_eq (hz : 0 < p.z) :
    p.z*Fund.K p.z = max (2/3*p.z + 1/12) (p.z*Fund.kr p.z) := by
  unfold Fund.K
  rw [mul_max_of_nonneg _ _ hz.le]
  congr 1
  field_simp

theorem zD_eq (hz : 0 < p.z) : p.zD = p.z*p.real.delta := by
  have he : p.z*p.real.delta =
      20/9*(p.z*Fund.K p.z) - p.z*(p.mulA+17/20*p.δ) - p.l^2/6 := by
    unfold RealRow.delta
    simp only [real,J]
    field_simp
    ring
  rw [he,p.zK_eq hz, mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 20/9),
    ← max_sub_sub_right]
  unfold zD
  congr 2 <;> ring

theorem zL_eq (hz : 0 < p.z) : p.zL = p.z*(Fund.K p.z-7/25-p.quad.P) := by
  rw [show p.z*(Fund.K p.z-7/25-p.quad.P)=p.z*Fund.K p.z-p.z*(7/25+p.quad.P) by ring]
  rw [p.zK_eq hz,← max_sub_sub_right]
  unfold zL
  congr 1 <;> ring

theorem tauHat_eq (hz : 0 < p.z) : p.tauHat = p.real.tau := by
  rw [tauHat,p.zD_eq hz,RealRow.tau]
  change _=p.w*p.ν*(p.z*p.mulC+p.mulB^2/p.real.delta)
  rw [show p.mulB^2/(p.z*p.real.delta)=p.mulB^2/p.real.delta/p.z by ring]
  field_simp

theorem highHat_eq (hz : 0 < p.z) (x : ℝ) : p.highHat x = p.imag.pos x := by
  rw [highHat,p.zL_eq hz]
  simp only [imag,Quad.imag,Imag.pos]
  congr 1
  rw [show 4*(p.z*(Fund.K p.z-7/25-p.quad.P))=p.z*(4*(Fund.K p.z-7/25-p.quad.P)) by ring,
    mul_div_mul_left _ _ hz.ne']

theorem lowHat_ge (hz : 0 < p.z) (hp : p.quad.P < Fund.K p.z-7/25) {x : ℝ} (hx : 0 ≤ x) :
    p.imag.neg x ≤ p.lowHat x := by
  have hm : 649/1000 ≤ Fund.K p.z-7/25 := by
    linarith only [Fund.K_lower hz]
  rw [lowHat,p.zL_eq hz]
  simp only [imag,Quad.imag,Imag.neg]
  rw [show 4*(p.z*(Fund.K p.z-7/25-p.quad.P))=p.z*(4*(Fund.K p.z-7/25-p.quad.P)) by ring,
    mul_div_mul_left _ _ hz.ne']
  refine add_le_add le_rfl (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl ?_) _) (by linarith only [hp]))
  linarith only [mul_le_mul_of_nonneg_right hm hx]

theorem imHat_ge (hz : 0 < p.z) (hp : p.quad.P < Fund.K p.z-7/25) {x : ℝ} (hx : 0 ≤ x) :
    p.imag.upper x ≤ p.imHat x := by
  rw [imHat,p.highHat_eq hz x]
  exact add_le_add le_rfl (max_le_max le_rfl (p.lowHat_ge hz hp hx))

theorem totalHat_ge (hz : 0 < p.z) (hu : p.z ≤ Fund.q) (hw : 0 < p.w)
    (hp : p.quad.P < Fund.K p.z-7/25) :
    p.total ≤ p.totalHat := by
  have hl : 0 ≤ p.lo := by unfold lo; split <;> unfold Fund.q at hu <;> linarith
  have hh : 0 ≤ p.hi := by unfold hi; split <;> linarith
  have hc : p.imCap ≤ p.capHat :=
    max_le_max (sub_le_sub (p.imHat_ge hz hp hl) le_rfl) (sub_le_sub (p.imHat_ge hz hp hh) le_rfl)
  unfold total totalHat
  linarith only [mul_le_mul_of_nonneg_left hc hw.le]

end Arbor.Wide.Param
end
end

section
noncomputable section
namespace Arbor.Wide
open GlobalTree

structure Basic (p : Param) : Prop where
  z0 : 0 < p.z
  z1 : p.z ≤ Fund.q
  w0 : 0 < p.w
  w1 : p.w ≤ 1/3
  pp : 0 ≤ p.π
  pn : 0 < p.ν
  pj : 0 ≤ p.j
  t0 : 0 ≤ p.θ
  t1 : p.θ ≤ 2
  d0 : 0 ≤ p.δ
  k1 : 1 ≤ p.k

theorem family_basic {w : ℝ} {g : Family} (h : g.domain w) :
    0 < w ∧ w ≤ 1/3 ∧ 0 ≤ g.pos w ∧ 0 < g.neg w ∧ 0 ≤ g.bound w := by
  cases g with
  | many =>
    simp only [Family.domain] at h
    simp only [Family.pos, Family.neg, Family.bound]
    constructor
    · exact h.1
    exact ⟨by linarith [h.2],by norm_num,by linarith [h.2],by linarith [h.2]⟩
  | _ =>
    simp only [Family.domain] at h
    norm_num [h,Family.pos,Family.neg,Family.bound]

theorem make_basic {w z : ℝ} {g : Family} (h : g.domain w) (s : Level)
    (hi aux : Bool) (hz : 0 < z) (hu : z ≤ Fund.q) : Basic (make g s hi aux w z) := by
  obtain ⟨hw,hw1,hp,hn,hj⟩ := family_basic h
  refine ⟨hz,hu,hw,hw1,hp,hn,hj,?_,?_,?_,?_⟩
  · change 0 ≤ s.theta
    cases s <;> norm_num [Level.theta]
  · change s.theta ≤ 2
    cases s <;> norm_num [Level.theta]
  · change 0 ≤ s.tag
    cases s <;> norm_num [Level.tag]
  · change 1 ≤ g.atK s hi w
    have hb : 1 ≤ baseK w := by
      unfold baseK
      linarith only [div_nonneg hw.le (show 0 ≤ 1-w by linarith)]
    rcases choice g s hi w with ht|ht <;> rw [ht]
    · exact hb
    cases g <;> first | exact hb | norm_num [Family.alt]

namespace Basic
variable {p : Param}

theorem part (h : Basic p) : 0 ≤ p.part := by
  have hk : 1 ≤ p.baseK := by
    unfold Param.baseK
    split
    · norm_num
    exact h.k1
  exact div_nonneg h.t0 (by linarith)

theorem liftK (h : Basic p) : 0 ≤ p.liftK := by
  unfold Param.liftK
  split
  · exact le_rfl
  exact sub_nonneg.mpr h.k1

theorem l (h : Basic p) : 0 ≤ p.l := by unfold Param.l; linarith only [h.w1]

theorem arrow (h : Basic p) : 0 ≤ p.arrow := add_nonneg zero_le_one (mul_nonneg h.l h.liftK)

theorem mulA (h : Basic p) : 0 ≤ p.mulA :=
  mul_nonneg h.part (sq_nonneg _)

theorem mulB (h : Basic p) : 0 ≤ p.mulB := add_nonneg (div_nonneg h.l (by norm_num))
    (mul_nonneg (mul_nonneg (mul_nonneg h.part h.z0.le) h.arrow) h.liftK)

theorem mulC (h : Basic p) : 0 ≤ p.mulC := add_nonneg (by norm_num) (mul_nonneg (mul_nonneg h.part h.z0.le) (sq_nonneg _))

theorem J (h : Basic p) : 0 ≤ p.J := mul_nonneg (by norm_num) h.d0

theorem quad (h : Basic p) (hd : 0 < p.quad.det) : p.quad.Ok :=
  ⟨add_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (mul_nonneg h.z0.le h.mulA),
    h.mulB,h.mulC,div_pos (mul_pos h.w0 h.pn) (by norm_num),h.pj,hd⟩

theorem row (h : Basic p) (hd : 0 < p.zD) (he : 0 < p.real.eta) : p.real.Ok := by
  rw [p.zD_eq h.z0] at hd
  have hv : 0 < p.real.delta := pos_of_mul_pos_right hd h.z0.le
  exact ⟨h.z0,h.z1,h.w0,h.w1,h.pp,h.pn.le,add_nonneg (add_nonneg
    (div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) h.z0.le)) h.mulA) h.J,
    h.mulB,h.mulC,mul_nonneg h.part h.arrow,hv,he⟩

theorem result (h : Basic p) (hD : 0 < p.zD) (he : 0 < p.real.eta)
    (hd : 0 < p.quad.det) (hL : 0 < p.zL) (hv : p.totalHat ≤ 0) : p.Cert := by
  have hp : p.quad.P < Fund.K p.z-7/25 := by
    rw [p.zL_eq h.z0] at hL
    exact sub_pos.mp (pos_of_mul_pos_right hL h.z0.le)
  exact ⟨h.row hD he,h.quad hd,hp,h.t1,(p.totalHat_ge h.z0 h.z1 h.w0 hp).trans hv⟩

end Basic
end Arbor.Wide
end
end

section
namespace Arbor.Wide.Box

open RatIntervalCert BridgeLemmas

def Has (i : IIV) (x : ℝ) : Prop := i.mem SCALE x

variable {a b : IIV} {x y : ℝ}

theorem Has.plus (ha : Has a x) (hb : Has b y) : Has (IIV.add a b) (x+y) :=
  IIV.mem_add ha hb
theorem Has.minus (ha : Has a x) (hb : Has b y) : Has (IIV.sub a b) (x-y) :=
  IIV.mem_sub ha hb
theorem Has.times (ha : Has a x) (hb : Has b y) : Has (IIV.mul SCALE a b) (x*y) :=
  IIV.mem_mul SCALE_pos ha hb
theorem Has.sq (ha : Has a x) : Has (IIV.sq SCALE a) (x^2) :=
  IIV.mem_sq SCALE_pos ha
theorem Has.div (ha : Has a x) (hb : Has b y) (hp : 0 < b.lo) :
    Has (IIV.divPos SCALE a b) (x/y) :=
  IIV.mem_divPos SCALE_pos ha hb hp
theorem Has.upper (ha : Has a x) (hb : Has b y) : Has (IIV.max a b) (max x y) :=
  IIV.mem_max SCALE_pos ha hb
theorem Has.lower (ha : Has a x) (hb : Has b y) : Has (IIV.min a b) (min x y) :=
  IIV.mem_min SCALE_pos ha hb
theorem Has.neg (ha : Has a x) : Has (IIV.neg a) (-x) :=
  IIV.mem_neg ha
theorem Has.branch {i j : Bool} (he : i=j) (ha : Has a x) (hb : Has b y) :
    Has (if i then a else b) (if j then x else y) := by
  subst j
  cases i
  · exact hb
  exact ha
theorem Has.pos (ha : Has a x) (hp : 0 < a.lo) : 0 < x :=
  IIV.pos_of_lo_pos SCALE_pos ha hp
theorem Has.nonpos (ha : Has a x) (hp : a.hi ≤ 0) : x ≤ 0 :=
  IIV.le_zero_of_hi_le SCALE_pos ha hp

def jump := IIV.ofRatRange SCALE 0 1 1 25

theorem jump_mem (z : ℝ) : Has jump (if 37/100 < z then 1/25 else 0) := by
  unfold Has jump
  refine IIV.mem_ofRatRange SCALE_pos (by decide) (by decide) ?_ ?_
  all_goals split <;> norm_num

theorem c_identity (z : ℝ) :
    Fund.C z = max (muStar z-rho0 z) (muStar z / 2-9/40*z^2)+11/2000 := by
  unfold Fund.C SLeaf Fund.T Fund.aval
  rcases le_total (2*rho0 z-muStar z-9/20*z^2) 0 with h|h
  · rw [max_eq_left h,max_eq_left (by linarith only [h] :
        muStar z/2-9/40*z^2 ≤ muStar z-rho0 z)]
    ring
  · rw [max_eq_right h,max_eq_right (by linarith only [h] :
        muStar z-rho0 z ≤ muStar z/2-9/40*z^2)]
    ring

structure Input where
  z : IIV
  w : IIV
  nu : IIV
  pi : IIV
  leaves : IIV
  j : IIV
  k : IIV
  theta : IIV
  tag : IIV
  mu : IIV
  high : Bool
  aux : Bool

structure Link (u : Input) (p : Param) : Prop where
  basic : Basic p
  z : Has u.z p.z
  w : Has u.w p.w
  nu : Has u.nu p.ν
  pi : Has u.pi p.π
  leaves : Has u.leaves p.leaves
  j : Has u.j p.j
  k : Has u.k p.k
  theta : Has u.theta p.θ
  tag : Has u.tag p.δ
  mu : Has u.mu (muStar p.z)
  high : u.high=p.high
  aux : u.aux=p.aux

end Arbor.Wide.Box
end

section
namespace Arbor.Wide.Box

open RatIntervalCert BridgeLemmas

def c0_1 := IIV.ofRat SCALE 0 1
theorem mem0_1 : Has c0_1 (0) := by
  simpa [Has,c0_1] using
    (IIV.mem_ofRat (p:=0) (q:=1) (S:=SCALE) (by decide))

def c1_1 := IIV.ofRat SCALE 1 1
theorem mem1_1 : Has c1_1 (1) := by
  simpa [Has,c1_1] using
    (IIV.mem_ofRat (p:=1) (q:=1) (S:=SCALE) (by decide))

def c1_2 := IIV.ofRat SCALE 1 2
theorem mem1_2 : Has c1_2 (1/2) := by
  simpa [Has,c1_2] using
    (IIV.mem_ofRat (p:=1) (q:=2) (S:=SCALE) (by decide))

def c1_6 := IIV.ofRat SCALE 1 6
theorem mem1_6 : Has c1_6 (1/6) := by
  simpa [Has,c1_6] using
    (IIV.mem_ofRat (p:=1) (q:=6) (S:=SCALE) (by decide))

def c1_12 := IIV.ofRat SCALE 1 12
theorem mem1_12 : Has c1_12 (1/12) := by
  simpa [Has,c1_12] using
    (IIV.mem_ofRat (p:=1) (q:=12) (S:=SCALE) (by decide))

def c2_1 := IIV.ofRat SCALE 2 1
theorem mem2_1 : Has c2_1 (2) := by
  simpa [Has,c2_1] using
    (IIV.mem_ofRat (p:=2) (q:=1) (S:=SCALE) (by decide))

def c2_3 := IIV.ofRat SCALE 2 3
theorem mem2_3 : Has c2_3 (2/3) := by
  simpa [Has,c2_3] using
    (IIV.mem_ofRat (p:=2) (q:=3) (S:=SCALE) (by decide))

def c3_1 := IIV.ofRat SCALE 3 1
theorem mem3_1 : Has c3_1 (3) := by
  simpa [Has,c3_1] using
    (IIV.mem_ofRat (p:=3) (q:=1) (S:=SCALE) (by decide))

def c3_2 := IIV.ofRat SCALE 3 2
theorem mem3_2 : Has c3_2 (3/2) := by
  simpa [Has,c3_2] using
    (IIV.mem_ofRat (p:=3) (q:=2) (S:=SCALE) (by decide))

def c3_10 := IIV.ofRat SCALE 3 10
theorem mem3_10 : Has c3_10 (3/10) := by
  simpa [Has,c3_10] using
    (IIV.mem_ofRat (p:=3) (q:=10) (S:=SCALE) (by decide))

def c4_1 := IIV.ofRat SCALE 4 1
theorem mem4_1 : Has c4_1 (4) := by
  simpa [Has,c4_1] using
    (IIV.mem_ofRat (p:=4) (q:=1) (S:=SCALE) (by decide))

def c5_1 := IIV.ofRat SCALE 5 1
theorem mem5_1 : Has c5_1 (5) := by
  simpa [Has,c5_1] using
    (IIV.mem_ofRat (p:=5) (q:=1) (S:=SCALE) (by decide))

def c5_6 := IIV.ofRat SCALE 5 6
theorem mem5_6 : Has c5_6 (5/6) := by
  simpa [Has,c5_6] using
    (IIV.mem_ofRat (p:=5) (q:=6) (S:=SCALE) (by decide))

def c5_27 := IIV.ofRat SCALE 5 27
theorem mem5_27 : Has c5_27 (5/27) := by
  simpa [Has,c5_27] using
    (IIV.mem_ofRat (p:=5) (q:=27) (S:=SCALE) (by decide))

def c6_1 := IIV.ofRat SCALE 6 1
theorem mem6_1 : Has c6_1 (6) := by
  simpa [Has,c6_1] using
    (IIV.mem_ofRat (p:=6) (q:=1) (S:=SCALE) (by decide))

def c7_25 := IIV.ofRat SCALE 7 25
theorem mem7_25 : Has c7_25 (7/25) := by
  simpa [Has,c7_25] using
    (IIV.mem_ofRat (p:=7) (q:=25) (S:=SCALE) (by decide))

def c9_10 := IIV.ofRat SCALE 9 10
theorem mem9_10 : Has c9_10 (9/10) := by
  simpa [Has,c9_10] using
    (IIV.mem_ofRat (p:=9) (q:=10) (S:=SCALE) (by decide))

def c9_20 := IIV.ofRat SCALE 9 20
theorem mem9_20 : Has c9_20 (9/20) := by
  simpa [Has,c9_20] using
    (IIV.mem_ofRat (p:=9) (q:=20) (S:=SCALE) (by decide))

def c9_40 := IIV.ofRat SCALE 9 40
theorem mem9_40 : Has c9_40 (9/40) := by
  simpa [Has,c9_40] using
    (IIV.mem_ofRat (p:=9) (q:=40) (S:=SCALE) (by decide))

def c11_1000 := IIV.ofRat SCALE 11 1000
theorem mem11_1000 : Has c11_1000 (11/1000) := by
  simpa [Has,c11_1000] using
    (IIV.mem_ofRat (p:=11) (q:=1000) (S:=SCALE) (by decide))

def c11_2000 := IIV.ofRat SCALE 11 2000
theorem mem11_2000 : Has c11_2000 (11/2000) := by
  simpa [Has,c11_2000] using
    (IIV.mem_ofRat (p:=11) (q:=2000) (S:=SCALE) (by decide))

def c13_50 := IIV.ofRat SCALE 13 50
theorem mem13_50 : Has c13_50 (13/50) := by
  simpa [Has,c13_50] using
    (IIV.mem_ofRat (p:=13) (q:=50) (S:=SCALE) (by decide))

def c17_20 := IIV.ofRat SCALE 17 20
theorem mem17_20 : Has c17_20 (17/20) := by
  simpa [Has,c17_20] using
    (IIV.mem_ofRat (p:=17) (q:=20) (S:=SCALE) (by decide))

def c18_25 := IIV.ofRat SCALE 18 25
theorem mem18_25 : Has c18_25 (18/25) := by
  simpa [Has,c18_25] using
    (IIV.mem_ofRat (p:=18) (q:=25) (S:=SCALE) (by decide))

def c20_9 := IIV.ofRat SCALE 20 9
theorem mem20_9 : Has c20_9 (20/9) := by
  simpa [Has,c20_9] using
    (IIV.mem_ofRat (p:=20) (q:=9) (S:=SCALE) (by decide))

def c21_40 := IIV.ofRat SCALE 21 40
theorem mem21_40 : Has c21_40 (21/40) := by
  simpa [Has,c21_40] using
    (IIV.mem_ofRat (p:=21) (q:=40) (S:=SCALE) (by decide))

def c39_20 := IIV.ofRat SCALE 39 20
theorem mem39_20 : Has c39_20 (39/20) := by
  simpa [Has,c39_20] using
    (IIV.mem_ofRat (p:=39) (q:=20) (S:=SCALE) (by decide))

def c40_27 := IIV.ofRat SCALE 40 27
theorem mem40_27 : Has c40_27 (40/27) := by
  simpa [Has,c40_27] using
    (IIV.mem_ofRat (p:=40) (q:=27) (S:=SCALE) (by decide))

def c49_120 := IIV.ofRat SCALE 49 120
theorem mem49_120 : Has c49_120 (49/120) := by
  simpa [Has,c49_120] using
    (IIV.mem_ofRat (p:=49) (q:=120) (S:=SCALE) (by decide))

def c49_200 := IIV.ofRat SCALE 49 200
theorem mem49_200 : Has c49_200 (49/200) := by
  simpa [Has,c49_200] using
    (IIV.mem_ofRat (p:=49) (q:=200) (S:=SCALE) (by decide))

def c49_400 := IIV.ofRat SCALE 49 400
theorem mem49_400 : Has c49_400 (49/400) := by
  simpa [Has,c49_400] using
    (IIV.mem_ofRat (p:=49) (q:=400) (S:=SCALE) (by decide))

def c61_100 := IIV.ofRat SCALE 61 100
theorem mem61_100 : Has c61_100 (61/100) := by
  simpa [Has,c61_100] using
    (IIV.mem_ofRat (p:=61) (q:=100) (S:=SCALE) (by decide))

def c625_126 := IIV.ofRat SCALE 625 126
theorem mem625_126 : Has c625_126 (625/126) := by
  simpa [Has,c625_126] using
    (IIV.mem_ofRat (p:=625) (q:=126) (S:=SCALE) (by decide))

def c649_1000 := IIV.ofRat SCALE 649 1000
theorem mem649_1000 : Has c649_1000 (649/1000) := by
  simpa [Has,c649_1000] using
    (IIV.mem_ofRat (p:=649) (q:=1000) (S:=SCALE) (by decide))

def iFrac (u : Input) : IIV :=
  (IIV.sub c1_1 u.w)

def iRho (u : Input) : IIV :=
  (if u.high then c18_25 else c1_2)

def iLo (u : Input) : IIV :=
  (if u.high then (IIV.sub c1_1 (IIV.mul SCALE c2_1 u.z)) else c0_1)

def iHi (u : Input) : IIV :=
  (if u.high then c1_1 else u.z)

def iBase (u : Input) : IIV :=
  (if u.aux then c1_1 else u.k)

def iLift (u : Input) : IIV :=
  (if u.aux then c0_1 else (IIV.sub u.k c1_1))

def iArrow (u : Input) : IIV :=
  (IIV.add c1_1 (IIV.mul SCALE (iFrac u) (iLift u)))

def iTwice (u : Input) : IIV :=
  (IIV.mul SCALE c2_1 (iBase u))

def iPart (u : Input) : IIV :=
  (IIV.divPos SCALE u.theta (iTwice u))

def iJ (u : Input) : IIV :=
  (IIV.mul SCALE c9_20 u.tag)

def iWeight (u : Input) : IIV :=
  (IIV.divPos SCALE (IIV.mul SCALE u.w u.nu) c9_20)

def iA (u : Input) : IIV :=
  (IIV.mul SCALE (iPart u) (IIV.sq SCALE (iArrow u)))

def iB (u : Input) : IIV :=
  (IIV.add (IIV.divPos SCALE (iFrac u) c6_1) (IIV.mul SCALE (IIV.mul SCALE (IIV.mul SCALE (iPart u) u.z)
  (iArrow u)) (iLift u)))

def iC (u : Input) : IIV :=
  (IIV.add c1_6 (IIV.mul SCALE (IIV.mul SCALE (iPart u) u.z) (IIV.sq SCALE (iLift u))))

def iZc (u : Input) : IIV :=
  (IIV.add c1_6 (IIV.divPos SCALE (IIV.mul SCALE c4_1 u.z) c3_1))

def iS (u : Input) : IIV :=
  (IIV.mul SCALE (iPart u) (iArrow u))

def iPr (u : Input) : IIV :=
  (IIV.mul SCALE (iPart u) (iLift u))

def iH (u : Input) : IIV :=
  (if u.aux then c0_1 else u.theta)

def iRet (u : Input) : IIV :=
  (if u.aux then (IIV.sub (IIV.mul SCALE c3_1 (IIV.sub c39_20 (IIV.mul SCALE c61_100 u.theta)))
  (IIV.divPos SCALE u.theta c3_1)) else c0_1)

def iRate (u : Input) : IIV :=
  (if u.aux then (IIV.mul SCALE c3_10 u.theta) else c0_1)

def iKr (u : Input) : IIV :=
  (IIV.add (IIV.add (IIV.add c1_6 (IIV.mul SCALE c5_6 u.z)) (IIV.mul SCALE c625_126 (IIV.sq SCALE u.z)))
  jump)

def iR0 (u : Input) : IIV :=
  (IIV.min c13_50 (IIV.min (IIV.sub c3_10 (IIV.divPos SCALE u.z c5_1)) (IIV.divPos SCALE (IIV.sub c1_1
  u.z) c3_1)))

def iT (u : Input) : IIV :=
  (IIV.add (IIV.max (IIV.sub u.mu (iR0 u)) (IIV.sub (IIV.divPos SCALE u.mu c2_1) (IIV.mul SCALE c9_40
  (IIV.sq SCALE u.z)))) c11_2000)

def iAstar (u : Input) : IIV :=
  (IIV.sub (IIV.sub (IIV.mul SCALE c2_1 (iR0 u)) u.mu) (IIV.mul SCALE c9_20 (IIV.sq SCALE u.z)))

def iAz (u : Input) : IIV :=
  (IIV.add (IIV.divPos SCALE (IIV.sq SCALE (iFrac u)) c6_1) (IIV.mul SCALE (IIV.add (iA u) (iJ u)) u.z))

def iDz (u : Input) : IIV :=
  (IIV.sub (IIV.max (IIV.add c5_27 (IIV.mul SCALE u.z (IIV.sub c40_27 (IIV.add (iA u) (IIV.mul SCALE
  c17_20 u.tag))))) (IIV.mul SCALE u.z (IIV.sub (IIV.mul SCALE c20_9 (iKr u)) (IIV.add (iA u) (IIV.mul
  SCALE c17_20 u.tag))))) (IIV.divPos SCALE (IIV.sq SCALE (iFrac u)) c6_1))

def iTau (u : Input) : IIV :=
  (IIV.mul SCALE (IIV.mul SCALE (IIV.mul SCALE u.w u.nu) u.z) (IIV.add (iC u) (IIV.divPos SCALE (IIV.sq
  SCALE (iB u)) (iDz u))))

def iEta (u : Input) : IIV :=
  (IIV.sub c7_25 (iTau u))

def iA1 (u : Input) : IIV :=
  (IIV.sub (IIV.mul SCALE c2_1 (iAz u)) (iS u))

def iM1 (u : Input) : IIV :=
  (IIV.sub (IIV.mul SCALE c2_1 (IIV.add (iAz u) (IIV.mul SCALE u.w (iB u)))) (IIV.add (iS u) (IIV.mul
  SCALE u.w (iPr u))))

def iPA (u : Input) (X : IIV) : IIV :=
  (IIV.divPos SCALE (IIV.sq SCALE (IIV.max c0_1 (IIV.max (IIV.mul SCALE u.z (IIV.sub (IIV.add (iS u)
  (IIV.mul SCALE (iB u) X)) (iZc u))) (IIV.mul SCALE u.z (IIV.sub (iA1 u) (iZc u)))))) c7_25)

def iMA (u : Input) (X : IIV) : IIV :=
  (IIV.divPos SCALE (IIV.sq SCALE (IIV.max c0_1 (IIV.max (IIV.sub (IIV.mul SCALE u.z (IIV.sub (IIV.add
  (IIV.add (iS u) (IIV.mul SCALE u.w (iPr u))) (IIV.mul SCALE (IIV.add (iB u) (IIV.mul SCALE u.w (iC
  u))) X)) (iZc u))) c49_400) (IIV.mul SCALE u.z (IIV.sub (iM1 u) (iZc u)))))) (iEta u))

def iBar (u : Input) : IIV :=
  (IIV.sub c1_1 (IIV.mul SCALE (IIV.sub c1_1 (IIV.mul SCALE c2_1 u.w)) (IIV.divPos SCALE u.z c49_120)))

def iDr (u : Input) : IIV :=
  (IIV.max c0_1 (IIV.sub (IIV.mul SCALE (IIV.mul SCALE (IIV.mul SCALE c4_1 u.z) (iAz u)) (IIV.sub (iBar
  u) u.w)) (IIV.mul SCALE (IIV.add c9_40 (IIV.mul SCALE (IIV.mul SCALE c2_1 u.z) (iS u))) (iBar u))))

def iLimit (u : Input) (X : IIV) (Y : IIV) : IIV :=
  (IIV.add (IIV.add (IIV.add (IIV.sub (IIV.mul SCALE u.w (IIV.add (IIV.add (iPart u) (IIV.mul SCALE
  (IIV.mul SCALE c2_1 (IIV.mul SCALE u.z (iPr u))) X)) (IIV.mul SCALE (IIV.mul SCALE u.z (iC u)) (IIV.sq
  SCALE X)))) (IIV.mul SCALE c21_40 X)) (IIV.max (iDr u) (IIV.mul SCALE (IIV.mul SCALE (IIV.add c9_40
  (IIV.mul SCALE (IIV.mul SCALE c2_1 u.z) (IIV.add (iS u) (IIV.mul SCALE (iB u) X)))) (IIV.sub c1_1
  (IIV.divPos SCALE u.z c49_120))) Y))) (IIV.mul SCALE u.pi (iPA u X))) (IIV.mul SCALE u.nu (iMA u X)))

def iCap (u : Input) : IIV :=
  (IIV.max (IIV.max (iLimit u c0_1 c0_1) (iLimit u (IIV.mul SCALE (IIV.sub c1_1 (IIV.mul SCALE c2_1
  u.z)) u.nu) u.nu)) (iLimit u u.nu u.nu))

def iRes (u : Input) : IIV :=
  (IIV.sub c1_1 (IIV.mul SCALE (iRate u) (iWeight u)))

def iDet (u : Input) : IIV :=
  (IIV.sub (iRes u) (IIV.mul SCALE (iC u) (iWeight u)))

def iP (u : Input) : IIV :=
  (IIV.add (IIV.add (IIV.divPos SCALE (IIV.sq SCALE (iFrac u)) c6_1) (IIV.mul SCALE u.z (iA u)))
  (IIV.divPos SCALE (IIV.mul SCALE (IIV.sq SCALE (iB u)) (iWeight u)) (iDet u)))

def iQ (u : Input) : IIV :=
  (IIV.divPos SCALE (IIV.mul SCALE (IIV.mul SCALE (iRes u) (iB u)) u.j) (iDet u))

def iTj (u : Input) : IIV :=
  (IIV.divPos SCALE (IIV.mul SCALE (IIV.mul SCALE (iRes u) (iC u)) (IIV.sq SCALE u.j)) (iDet u))

def iL (u : Input) : IIV :=
  (IIV.max (IIV.add c1_12 (IIV.mul SCALE u.z (IIV.sub (IIV.sub c2_3 c7_25) (iP u)))) (IIV.mul SCALE u.z
  (IIV.sub (IIV.sub (iKr u) c7_25) (iP u))))

def iL4 (u : Input) : IIV :=
  (IIV.mul SCALE c4_1 (iL u))

def iPos (u : Input) (X : IIV) : IIV :=
  (IIV.add (IIV.add (IIV.mul SCALE (iP u) (IIV.sq SCALE X)) (IIV.mul SCALE (IIV.sub (IIV.add (IIV.mul
  SCALE c2_1 (iQ u)) (IIV.mul SCALE c3_10 u.theta)) (iH u)) X)) (IIV.divPos SCALE (IIV.mul SCALE u.z
  (IIV.sq SCALE (IIV.max c0_1 (IIV.sub (IIV.sub (IIV.add (IIV.mul SCALE (IIV.mul SCALE c2_1 (iP u)) X)
  (IIV.mul SCALE c2_1 (iQ u))) (iH u)) (IIV.sub c1_2 (IIV.mul SCALE c49_200 u.tag)))))) (iL4 u)))

def iMid (u : Input) (X : IIV) : IIV :=
  (IIV.add (IIV.mul SCALE (IIV.mul SCALE (IIV.sub (IIV.mul SCALE c2_1 (iRho u)) c1_1) (iP u)) (IIV.sq
  SCALE X)) (IIV.mul SCALE (IIV.sub (IIV.sub (IIV.add (IIV.mul SCALE (IIV.mul SCALE c2_1 (iRho u)) (iQ
  u)) (IIV.mul SCALE c3_10 u.theta)) (IIV.mul SCALE (iRho u) (iH u))) (IIV.divPos SCALE (IIV.sub c1_1
  (iRho u)) c2_1)) X))

def iNeg (u : Input) (X : IIV) : IIV :=
  (IIV.add (IIV.mul SCALE (IIV.sub (IIV.sub (IIV.mul SCALE c3_10 u.theta) c1_2) (IIV.mul SCALE c3_2
  (iRho u))) X) (IIV.divPos SCALE (IIV.mul SCALE u.z (IIV.sq SCALE (IIV.max c0_1 (IIV.sub (IIV.sub
  (IIV.add u.theta (IIV.mul SCALE c2_1 (iQ u))) c2_1) (IIV.mul SCALE (IIV.mul SCALE c2_1 c649_1000)
  X))))) (iL4 u)))

def iBonus (u : Input) (X : IIV) : IIV :=
  (if u.high then (IIV.add (IIV.add (IIV.max c0_1 (IIV.neg (iAstar u))) c11_1000) (IIV.mul SCALE
  (IIV.mul SCALE (IIV.sub c1_1 u.tag) (IIV.sub (iR0 u) (IIV.mul SCALE c9_10 (IIV.sq SCALE u.z))))
  (IIV.sub c1_1 X))) else (IIV.sub (iT u) (IIV.mul SCALE (iR0 u) X)))

def iIm (u : Input) (X : IIV) : IIV :=
  (IIV.sub (IIV.add (iTj u) (IIV.max (IIV.max (iPos u X) (iMid u X)) (iNeg u X))) (iBonus u X))

def iICap (u : Input) : IIV :=
  (IIV.max (iIm u (iLo u)) (iIm u (iHi u)))

def iTotal (u : Input) : IIV :=
  (IIV.sub (IIV.add (iCap u) (IIV.mul SCALE u.w (IIV.sub (iICap u) (iRet u)))) (IIV.mul SCALE u.leaves
  (iT u)))

structure Safe (u : Input) : Prop where
  two : 0 < (iTwice u).lo
  dz : 0 < (iDz u).lo
  eta : 0 < (iEta u).lo
  det : 0 < (iDet u).lo
  four : 0 < (iL4 u).lo
  tot : (iTotal u).hi ≤ 0
  zl : 0 < (iL u).lo

def check (u : Input) : Bool :=
  decide (0 < (iTwice u).lo) &&
  decide (0 < (iDz u).lo) &&
  decide (0 < (iEta u).lo) &&
  decide (0 < (iDet u).lo) &&
  decide (0 < (iL4 u).lo) &&
  decide ((iTotal u).hi ≤ 0) &&
  decide (0 < (iL u).lo)

theorem test {u : Input} (h : check u = true) : Safe u := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩ := h
  exact ⟨h1,h2,h3,h4,h5,h6,h7⟩

end Arbor.Wide.Box
end

section
namespace Arbor.Wide.Box

open RatIntervalCert BridgeLemmas

variable {u : Input} {p : Param}

theorem mFrac (h : Link u p) :
    Has (iFrac u) (p.l) := by
  exact (Has.minus mem1_1 h.w)

theorem mRho (h : Link u p) :
    Has (iRho u) (p.rho) := by
  exact (Has.branch h.high mem18_25 mem1_2)

theorem mLo (h : Link u p) :
    Has (iLo u) (p.lo) := by
  exact (Has.branch h.high (Has.minus mem1_1 (Has.times mem2_1 h.z)) mem0_1)

theorem mHi (h : Link u p) :
    Has (iHi u) (p.hi) := by
  exact (Has.branch h.high mem1_1 h.z)

theorem mBase (h : Link u p) :
    Has (iBase u) (p.baseK) := by
  exact (Has.branch h.aux mem1_1 h.k)

theorem mLift (h : Link u p) :
    Has (iLift u) (p.liftK) := by
  exact (Has.branch h.aux mem0_1 (Has.minus h.k mem1_1))

theorem mArrow (h : Link u p) :
    Has (iArrow u) (p.arrow) := by
  exact (Has.plus mem1_1 (Has.times (mFrac h) (mLift h)))

theorem mTwice (h : Link u p) :
    Has (iTwice u) (2*p.baseK) := by
  exact (Has.times mem2_1 (mBase h))

theorem mPart (h : Link u p) (g : Safe u) :
    Has (iPart u) (p.part) := by
  exact (Has.div h.theta (mTwice h) g.two)

theorem mJ (h : Link u p) :
    Has (iJ u) (p.J) := by
  exact (Has.times mem9_20 h.tag)

theorem mWeight (h : Link u p) :
    Has (iWeight u) (p.weight) := by
  exact (Has.div (Has.times h.w h.nu) mem9_20 (by decide))

theorem mA (h : Link u p) (g : Safe u) :
    Has (iA u) (p.mulA) := by
  exact (Has.times (mPart h g) (Has.sq (mArrow h)))

theorem mB (h : Link u p) (g : Safe u) :
    Has (iB u) (p.mulB) := by
  exact (Has.plus (Has.div (mFrac h) mem6_1 (by decide)) (Has.times (Has.times (Has.times (mPart h g)
  h.z) (mArrow h)) (mLift h)))

theorem mC (h : Link u p) (g : Safe u) :
    Has (iC u) (p.mulC) := by
  exact (Has.plus mem1_6 (Has.times (Has.times (mPart h g) h.z) (Has.sq (mLift h))))

theorem mZc (h : Link u p) :
    Has (iZc u) (Fund.c p.z) := by
  exact (Has.plus mem1_6 (Has.div (Has.times mem4_1 h.z) mem3_1 (by decide)))

theorem mS (h : Link u p) (g : Safe u) :
    Has (iS u) (p.real.e) := by
  exact (Has.times (mPart h g) (mArrow h))

theorem mPr (h : Link u p) (g : Safe u) :
    Has (iPr u) (p.real.p) := by
  exact (Has.times (mPart h g) (mLift h))

theorem mH (h : Link u p) :
    Has (iH u) (p.h) := by
  exact (Has.branch h.aux mem0_1 h.theta)

theorem mRet (h : Link u p) :
    Has (iRet u) (p.ret) := by
  exact (Has.branch h.aux (Has.minus (Has.times mem3_1 (Has.minus mem39_20 (Has.times mem61_100
  h.theta))) (Has.div h.theta mem3_1 (by decide))) mem0_1)

theorem mRate (h : Link u p) :
    Has (iRate u) (p.quad.u) := by
  exact (Has.branch h.aux (Has.times mem3_10 h.theta) mem0_1)

theorem mKr (h : Link u p) :
    Has (iKr u) (Fund.kr p.z) := by
  exact (Has.plus (Has.plus (Has.plus mem1_6 (Has.times mem5_6 h.z)) (Has.times mem625_126 (Has.sq
  h.z))) (jump_mem p.z))

theorem mR0 (h : Link u p) :
    Has (iR0 u) (rho0 p.z) := by
  exact (Has.lower mem13_50 (Has.lower (Has.minus mem3_10 (Has.div h.z mem5_1 (by decide))) (Has.div
  (Has.minus mem1_1 h.z) mem3_1 (by decide))))

theorem mT (h : Link u p) :
    Has (iT u) (Fund.C p.z) := by
  rw [c_identity]
  exact (Has.plus (Has.upper (Has.minus h.mu (mR0 h)) (Has.minus (Has.div h.mu mem2_1 (by decide))
  (Has.times mem9_40 (Has.sq h.z)))) mem11_2000)

theorem mAstar (h : Link u p) :
    Has (iAstar u) (Fund.aval p.z) := by
  exact (Has.minus (Has.minus (Has.times mem2_1 (mR0 h)) h.mu) (Has.times mem9_20 (Has.sq h.z)))

theorem mAz (h : Link u p) (g : Safe u) :
    Has (iAz u) (p.z*p.real.a) := by
  rw [← p.zA_eq h.basic.z0]
  exact (Has.plus (Has.div (Has.sq (mFrac h)) mem6_1 (by decide)) (Has.times (Has.plus (mA h g) (mJ h))
  h.z))

theorem mDz (h : Link u p) (g : Safe u) :
    Has (iDz u) (p.zD) := by
  exact (Has.minus (Has.upper (Has.plus mem5_27 (Has.times h.z (Has.minus mem40_27 (Has.plus (mA h g)
  (Has.times mem17_20 h.tag))))) (Has.times h.z (Has.minus (Has.times mem20_9 (mKr h)) (Has.plus (mA h
  g) (Has.times mem17_20 h.tag))))) (Has.div (Has.sq (mFrac h)) mem6_1 (by decide)))

theorem mTau (h : Link u p) (g : Safe u) :
    Has (iTau u) (p.real.tau) := by
  rw [← p.tauHat_eq h.basic.z0]
  exact (Has.times (Has.times (Has.times h.w h.nu) h.z) (Has.plus (mC h g) (Has.div (Has.sq (mB h g))
  (mDz h g) g.dz)))

theorem mEta (h : Link u p) (g : Safe u) :
    Has (iEta u) (p.real.eta) := by
  exact (Has.minus mem7_25 (mTau h g))

theorem mA1 (h : Link u p) (g : Safe u) :
    Has (iA1 u) (p.real.L1) := by
  exact (Has.minus (Has.times mem2_1 (mAz h g)) (mS h g))

theorem mM1 (h : Link u p) (g : Safe u) :
    Has (iM1 u) (p.real.M1) := by
  exact (Has.minus (Has.times mem2_1 (Has.plus (mAz h g) (Has.times h.w (mB h g)))) (Has.plus (mS h g)
  (Has.times h.w (mPr h g))))

theorem mPA (h : Link u p) (g : Safe u) {X : IIV} {xX : ℝ} (hX : Has X xX) :
    Has (iPA u X) (p.real.above xX) := by
  exact (Has.div (Has.sq (Has.upper mem0_1 (Has.upper (Has.times h.z (Has.minus (Has.plus (mS h g)
  (Has.times (mB h g) hX)) (mZc h))) (Has.times h.z (Has.minus (mA1 h g) (mZc h)))))) mem7_25 (by
  decide))

theorem mMA (h : Link u p) (g : Safe u) {X : IIV} {xX : ℝ} (hX : Has X xX) :
    Has (iMA u X) (p.real.below xX) := by
  exact (Has.div (Has.sq (Has.upper mem0_1 (Has.upper (Has.minus (Has.times h.z (Has.minus (Has.plus
  (Has.plus (mS h g) (Has.times h.w (mPr h g))) (Has.times (Has.plus (mB h g) (Has.times h.w (mC h g)))
  hX)) (mZc h))) mem49_400) (Has.times h.z (Has.minus (mM1 h g) (mZc h)))))) (mEta h g) g.eta)

theorem mBar (h : Link u p) :
    Has (iBar u) (p.real.bar) := by
  exact (Has.minus mem1_1 (Has.times (Has.minus mem1_1 (Has.times mem2_1 h.w)) (Has.div h.z mem49_120
  (by decide))))

theorem mDr (h : Link u p) (g : Safe u) :
    Has (iDr u) (p.real.high) := by
  exact (Has.upper mem0_1 (Has.minus (Has.times (Has.times (Has.times mem4_1 h.z) (mAz h g)) (Has.minus
  (mBar h) h.w)) (Has.times (Has.plus mem9_40 (Has.times (Has.times mem2_1 h.z) (mS h g))) (mBar h))))

theorem mLimit (h : Link u p) (g : Safe u) {X : IIV} {xX : ℝ} (hX : Has X xX) {Y : IIV} {xY : ℝ} (hY : Has Y xY) :
    Has (iLimit u X Y) (p.real.limit xX xY) := by
  exact (Has.plus (Has.plus (Has.plus (Has.minus (Has.times h.w (Has.plus (Has.plus (mPart h g)
  (Has.times (Has.times mem2_1 (Has.times h.z (mPr h g))) hX)) (Has.times (Has.times h.z (mC h g))
  (Has.sq hX)))) (Has.times mem21_40 hX)) (Has.upper (mDr h g) (Has.times (Has.times (Has.plus mem9_40
  (Has.times (Has.times mem2_1 h.z) (Has.plus (mS h g) (Has.times (mB h g) hX)))) (Has.minus mem1_1
  (Has.div h.z mem49_120 (by decide)))) hY))) (Has.times h.pi (mPA h g hX))) (Has.times h.nu (mMA h g
  hX)))

theorem mCap (h : Link u p) (g : Safe u) :
    Has (iCap u) (p.real.cap) := by
  exact (Has.upper (Has.upper (mLimit h g mem0_1 mem0_1) (mLimit h g (Has.times (Has.minus mem1_1
  (Has.times mem2_1 h.z)) h.nu) h.nu)) (mLimit h g h.nu h.nu))

theorem mRes (h : Link u p) :
    Has (iRes u) (p.quad.residue) := by
  exact (Has.minus mem1_1 (Has.times (mRate h) (mWeight h)))

theorem mDet (h : Link u p) (g : Safe u) :
    Has (iDet u) (p.quad.det) := by
  exact (Has.minus (mRes h) (Has.times (mC h g) (mWeight h)))

theorem mP (h : Link u p) (g : Safe u) :
    Has (iP u) (p.quad.P) := by
  exact (Has.plus (Has.plus (Has.div (Has.sq (mFrac h)) mem6_1 (by decide)) (Has.times h.z (mA h g)))
  (Has.div (Has.times (Has.sq (mB h g)) (mWeight h)) (mDet h g) g.det))

theorem mQ (h : Link u p) (g : Safe u) :
    Has (iQ u) (p.quad.Q) := by
  exact (Has.div (Has.times (Has.times (mRes h) (mB h g)) h.j) (mDet h g) g.det)

theorem mTj (h : Link u p) (g : Safe u) :
    Has (iTj u) (p.quad.T) := by
  exact (Has.div (Has.times (Has.times (mRes h) (mC h g)) (Has.sq h.j)) (mDet h g) g.det)

theorem mL (h : Link u p) (g : Safe u) :
    Has (iL u) (p.zL) := by
  exact (Has.upper (Has.plus mem1_12 (Has.times h.z (Has.minus (Has.minus mem2_3 mem7_25) (mP h g))))
  (Has.times h.z (Has.minus (Has.minus (mKr h) mem7_25) (mP h g))))

theorem mL4 (h : Link u p) (g : Safe u) :
    Has (iL4 u) (4*p.zL) := by
  exact (Has.times mem4_1 (mL h g))

theorem mPos (h : Link u p) (g : Safe u) {X : IIV} {xX : ℝ} (hX : Has X xX) :
    Has (iPos u X) (p.highHat xX) := by
  exact (Has.plus (Has.plus (Has.times (mP h g) (Has.sq hX)) (Has.times (Has.minus (Has.plus (Has.times
  mem2_1 (mQ h g)) (Has.times mem3_10 h.theta)) (mH h)) hX)) (Has.div (Has.times h.z (Has.sq (Has.upper
  mem0_1 (Has.minus (Has.minus (Has.plus (Has.times (Has.times mem2_1 (mP h g)) hX) (Has.times mem2_1
  (mQ h g))) (mH h)) (Has.minus mem1_2 (Has.times mem49_200 h.tag)))))) (mL4 h g) g.four))

theorem mMid (h : Link u p) (g : Safe u) {X : IIV} {xX : ℝ} (hX : Has X xX) :
    Has (iMid u X) (p.imag.mid xX) := by
  exact (Has.plus (Has.times (Has.times (Has.minus (Has.times mem2_1 (mRho h)) mem1_1) (mP h g)) (Has.sq
  hX)) (Has.times (Has.minus (Has.minus (Has.plus (Has.times (Has.times mem2_1 (mRho h)) (mQ h g))
  (Has.times mem3_10 h.theta)) (Has.times (mRho h) (mH h))) (Has.div (Has.minus mem1_1 (mRho h)) mem2_1
  (by decide))) hX))

theorem mNeg (h : Link u p) (g : Safe u) {X : IIV} {xX : ℝ} (hX : Has X xX) :
    Has (iNeg u X) (p.lowHat xX) := by
  exact (Has.plus (Has.times (Has.minus (Has.minus (Has.times mem3_10 h.theta) mem1_2) (Has.times mem3_2
  (mRho h))) hX) (Has.div (Has.times h.z (Has.sq (Has.upper mem0_1 (Has.minus (Has.minus (Has.plus
  h.theta (Has.times mem2_1 (mQ h g))) mem2_1) (Has.times (Has.times mem2_1 mem649_1000) hX))))) (mL4 h
  g) g.four))

theorem mBonus (h : Link u p) {X : IIV} {xX : ℝ} (hX : Has X xX) :
    Has (iBonus u X) (p.bonus xX) := by
  exact (Has.branch h.high (Has.plus (Has.plus (Has.upper mem0_1 (Has.neg (mAstar h))) mem11_1000)
  (Has.times (Has.times (Has.minus mem1_1 h.tag) (Has.minus (mR0 h) (Has.times mem9_10 (Has.sq h.z))))
  (Has.minus mem1_1 hX))) (Has.minus (mT h) (Has.times (mR0 h) hX)))

theorem mIm (h : Link u p) (g : Safe u) {X : IIV} {xX : ℝ} (hX : Has X xX) :
    Has (iIm u X) (p.imHat xX-p.bonus xX) := by
  exact (Has.minus (Has.plus (mTj h g) (Has.upper (Has.upper (mPos h g hX) (mMid h g hX)) (mNeg h g
  hX))) (mBonus h hX))

theorem mICap (h : Link u p) (g : Safe u) :
    Has (iICap u) (p.capHat) := by
  exact (Has.upper (mIm h g (mLo h)) (mIm h g (mHi h)))

theorem mTotal (h : Link u p) (g : Safe u) :
    Has (iTotal u) (p.totalHat) := by
  exact (Has.minus (Has.plus (mCap h g) (Has.times h.w (Has.minus (mICap h g) (mRet h)))) (Has.times
  h.leaves (mT h)))

theorem sound (h : Link u p) (hc : check u = true) : p.Cert := by
  have g := test hc
  exact h.basic.result ((mDz h g).pos g.dz) ((mEta h g).pos g.eta)
    ((mDet h g).pos g.det) ((mL h g).pos g.zl) ((mTotal h g).nonpos g.tot)

end Arbor.Wide.Box
end

section
namespace Arbor.Wide.Box

open RatIntervalCert BridgeLemmas

def c1_3 := IIV.ofRat SCALE 1 3
def c3_4 := IIV.ofRat SCALE 3 4
def c33_20 := IIV.ofRat SCALE 33 20
def c8_3 := IIV.ofRat SCALE 8 3
def c4_3 := IIV.ofRat SCALE 4 3

theorem mem1_3 : Has c1_3 (1/3) := by
  simpa [Has,c1_3] using (IIV.mem_ofRat (p:=1) (q:=3) (S:=SCALE) (by decide))

theorem mem3_4 : Has c3_4 (3/4) := by
  simpa [Has,c3_4] using (IIV.mem_ofRat (p:=3) (q:=4) (S:=SCALE) (by decide))

theorem mem33_20 : Has c33_20 (33/20) := by
  simpa [Has,c33_20] using (IIV.mem_ofRat (p:=33) (q:=20) (S:=SCALE) (by decide))

theorem mem8_3 : Has c8_3 (8/3) := by
  simpa [Has,c8_3] using (IIV.mem_ofRat (p:=8) (q:=3) (S:=SCALE) (by decide))

theorem mem4_3 : Has c4_3 (4/3) := by
  simpa [Has,c4_3] using (IIV.mem_ofRat (p:=4) (q:=3) (S:=SCALE) (by decide))

def lev : Level → IIV
  | .half => c1_2
  | .quarter => c3_4
  | .single => c1_1
  | .top => c33_20

def tag : Level → IIV
  | .half | .top => c0_1
  | .quarter | .single => c1_1

def ip (W : IIV) : Family → IIV
  | .tri | .dual => IIV.mul SCALE c2_1 W
  | .lone | .full => IIV.mul SCALE c3_1 W
  | .many => c1_1

def im (W : IIV) : Family → IIV
  | .tri | .lone => W
  | .dual | .full => IIV.mul SCALE c2_1 W
  | .many => IIV.sub c1_1 W

def ij (W : IIV) : Family → IIV
  | .tri => c1_3
  | .many => IIV.sub c1_1 W
  | _ => c2_3

def ic (W : IIV) : Family → IIV
  | .tri => W
  | .lone | .dual => IIV.mul SCALE c2_1 W
  | .full => IIV.mul SCALE c3_1 W
  | .many => IIV.sub c2_1 (IIV.mul SCALE c5_1 W)

def gap (W : IIV) := IIV.sub c1_1 W
def iBaseK (W : IIV) := IIV.add c4_3 (IIV.divPos SCALE W (gap W))
def iAlt (W : IIV) : Family → IIV
  | .tri => c8_3
  | .many => iBaseK W
  | _ => c2_1

def ik (W : IIV) (g : Family) (high : Bool) : Level → IIV
  | .top => if high then iBaseK W else iAlt W g
  | _ => iBaseK W

def build (g : Family) (s : Level) (hi aux : Bool) (W Z μ : IIV) : Input :=
  ⟨Z,W,im W g,ip W g,ic W g,ij W g,ik W g hi s,lev s,tag s,μ,hi,aux⟩

theorem make_link {g : Family} {s : Level} {hi aux : Bool} {w z : ℝ}
    {W Z μ : IIV} (hd : g.domain w) (hz : 0 < z) (hu : z ≤ Fund.q)
    (hw : Has W w) (hZ : Has Z z) (hm : Has μ (muStar z)) (he : 0 < (gap W).lo) :
    Link (build g s hi aux W Z μ) (make g s hi aux w z) := by
  have h1 := mem1_1.minus hw
  have h2 := mem2_1.times hw
  have h3 := mem3_1.times hw
  have h4 : Has (iBaseK W) (baseK w) := mem4_3.plus (hw.div h1 he)
  have ha : Has (iAlt W g) (g.alt w) := by
    cases g
    · exact mem8_3
    · exact mem2_1
    · exact mem2_1
    · exact mem2_1
    · exact h4
  refine ⟨make_basic hd s hi aux hz hu,hZ,hw,?_,?_,?_,?_,?_,?_,?_,hm,rfl,rfl⟩
  · cases g
    · exact hw
    · exact hw
    · exact h2
    · exact h2
    · exact h1
  · cases g
    · exact h2
    · exact h3
    · exact h2
    · exact h3
    · exact mem1_1
  · cases g
    · exact hw
    · exact h2
    · exact h2
    · exact h3
    · exact mem2_1.minus (mem5_1.times hw)
  · cases g
    · exact mem1_3
    · exact mem2_3
    · exact mem2_3
    · exact mem2_3
    · exact h1
  · cases s
    · exact h4
    · exact h4
    · exact h4
    · exact Has.branch (i:=hi) rfl h4 ha
  · cases s
    · exact mem1_2
    · exact mem3_4
    · exact mem1_1
    · exact mem33_20
  · cases s
    · exact mem0_1
    · exact mem1_1
    · exact mem1_1
    · exact mem0_1

def muBox (a : QPt) : IIV :=
  if QPt.le ⟨1,5⟩ a then IIV.ofRat SCALE 447 1000
  else if QPt.le ⟨1,10⟩ a then IIV.ofRatRange SCALE 4409 10000 447 1000
  else IIV.ofRatRange SCALE 43 100 447 1000

theorem mu_link {a : QPt} (ha : 0 < a.den) {z : ℝ} (hlo : a.toReal ≤ z) :
    Has (muBox a) (muStar z) := by
  unfold Has muBox
  split
  next h =>
    have hh := (QPt.le_sound (a:=⟨1,5⟩) (by decide) ha h).trans hlo
    norm_num [QPt.toReal] at hh
    rw [muStar,ite_eq_right (by linarith : ¬ z < 1/10),ite_eq_right (not_lt.mpr hh)]
    simpa using (IIV.mem_ofRat (p:=447) (q:=1000) (S:=SCALE) (by decide))
  split
  next h =>
    have hh := (QPt.le_sound (a:=⟨1,10⟩) (by decide) ha h).trans hlo
    norm_num [QPt.toReal] at hh
    rw [muStar,ite_eq_right (not_lt.mpr hh)]
    refine IIV.mem_ofRatRange SCALE_pos (by decide) (by decide) ?_ ?_
    all_goals split <;> norm_num
  refine IIV.mem_ofRatRange SCALE_pos (by decide) (by decide) ?_ ?_
  all_goals unfold muStar; split_ifs <;> norm_num

end Arbor.Wide.Box
end

section
namespace Arbor.Wide.Box

open RatIntervalCert

def interval (a b : QPt) : IIV := IIV.ofQPtRange SCALE a b

def leaf (g : Family) (s : Level) (hi aux : Bool) (z0 z1 w0 w1 : QPt) (_ : Unit) : Bool :=
  decide (0 < (gap (interval w0 w1)).lo) &&
    check (build g s hi aux (interval w0 w1) (interval z0 z1) (muBox z0))

def left : Family → QPt
  | .many => ⟨0,1⟩
  | _ => ⟨1,3⟩

def right : Family → QPt
  | .many => ⟨1,4⟩
  | _ => ⟨1,3⟩

def testGrid (g : Family) (s : Level) (hi aux : Bool) (tree : BoxTree Unit) : Bool :=
  checkBoxTree (leaf g s hi aux) ⟨0,1⟩ ⟨49,120⟩ (left g) (right g) tree

def Solved (g : Family) (s : Level) (hi aux : Bool) : Prop :=
  ∀ (w z : ℝ), g.domain w → 0 < z → z ≤ Fund.q → (make g s hi aux w z).Cert

theorem leaf_valid {g : Family} {s : Level} {hi aux : Bool} (a b c d : QPt) (u : Unit)
    (ha : 0 < a.den) (hb : 0 < b.den) (hc : 0 < c.den) (hd : 0 < d.den)
    (h : leaf g s hi aux a b c d u = true) :
    ∀ z w : ℝ, a.toReal ≤ z → z ≤ b.toReal → c.toReal ≤ w → w ≤ d.toReal →
    g.domain w → 0 < z → z ≤ Fund.q → (make g s hi aux w z).Cert := by
  intro z w h1 h2 h3 h4 hg hz hu
  simp only [leaf,Bool.and_eq_true,decide_eq_true_eq] at h
  have hw : Has (interval c d) w := IIV.mem_ofQPtRange SCALE_pos hc hd h3 h4
  have ht : Has (interval a b) z := IIV.mem_ofQPtRange SCALE_pos ha hb h1 h2
  exact sound (make_link hg hz hu hw ht (mu_link ha h1) h.1) h.2

theorem domain_bounds {g : Family} {w : ℝ} (h : g.domain w) :
    (left g).toReal ≤ w ∧ w ≤ (right g).toReal := by
  cases g with
  | many =>
    have hv := h.1
    have hu := h.2
    norm_num [left,right,QPt.toReal]
    exact ⟨hv.le,hu⟩
  | _ =>
    simp only [Family.domain] at h
    norm_num [h,left,right,QPt.toReal]

theorem solved {g : Family} {s : Level} {hi aux : Bool} {tree : BoxTree Unit}
    (h : testGrid g s hi aux tree = true) : Solved g s hi aux := by
  intro w z hw hz hu
  have h1 : 0 < (left g).den := by cases g <;> decide
  have h2 : 0 < (right g).den := by cases g <;> decide
  have h3 : QPt.toReal ⟨0,1⟩ ≤ z := by simpa [QPt.toReal] using hz.le
  have h4 : z ≤ QPt.toReal ⟨49,120⟩ := by simpa [QPt.toReal,Fund.q] using hu
  obtain ⟨h5,h6⟩ := domain_bounds hw
  unfold testGrid at h
  exact checkBoxTree_sound (PropP:=fun a b => g.domain b → 0 < a → a ≤ Fund.q →
      (make g s hi aux b a).Cert) (by decide) (by decide) h1 h2 h leaf_valid
      z w h3 h4 h5 h6 hw hz hu

end Arbor.Wide.Box
end

section
namespace Arbor.Wide.Box

open RatIntervalCert

def tip : BoxTree Unit := .leaf ()

def zs (a : ℤ) := @BoxTree.splitX Unit ⟨a,3840000⟩

def ws (a : ℤ) := @BoxTree.splitY Unit ⟨a,3840000⟩

def br0 := (zs 384000 tip tip)

def br1 := (zs 1217664 tip tip)

def br2 := (zs 960000 tip br1)

def br3 := (zs 768000 br0 br2)

def br4 := (zs 672000 tip tip)

def br5 := (zs 912000 tip tip)

def br6 := (zs 1056624 tip tip)

def br7 := (zs 1153248 tip tip)

def br8 := (zs 1305248 tip tip)

def br9 := (zs 1392832 br8 tip)

def br10 := (zs 1392832 tip tip)

def br11 := (zs 1217664 tip br10)

def br12 := (zs 960000 tip br11)

def br13 := (zs 768000 br0 br12)

def br14 := (zs 576000 tip tip)

def br15 := (zs 384000 tip br14)

def br16 := (zs 864000 tip tip)

def br17 := (zs 1024416 tip tip)

def br18 := (zs 1088832 br17 br7)

def br19 := (zs 1480416 tip tip)

def br20 := (zs 1088832 tip tip)

def br21 := (zs 960000 tip (zs 1217664 br20 br9))

def br22 := (zs 960000 tip (zs 1217664 br20 br10))

def br23 := (ws 480000 tip tip)

def br24 := (zs 1392832 br23 br23)

def br25 := (zs 1217664 br23 br24)

def br26 := (zs 768000 br0 (zs 960000 tip br25))

def br27 := (zs 192000 tip br23)

def br28 := (zs 576000 br23 br23)

def br29 := (zs 384000 br27 br28)

def br30 := (ws 720000 tip tip)

def br31 := (zs 1088832 br30 br30)

def br32 := (ws 240000 tip tip)

def br33 := (zs 1305248 br30 br30)

def br34 := (zs 1480416 br32 br32)

def br35 := (zs 1524208 tip tip)

def br36 := (zs 768000 br15 (zs 960000 br23 br25))

def br37 := (ws 480000 (zs 288000 tip br32) tip)

def br38 := (ws 480000 (zs 480000 br32 br32) tip)

def br39 := (ws 120000 tip tip)

def br40 := (ws 240000 (zs 624000 tip br39) tip)

def br41 := (ws 240000 (zs 720000 br39 br39) tip)

def br42 := (ws 240000 (zs 816000 br39 br39) tip)

def br43 := (ws 240000 (zs 912000 br39 br39) tip)

def br44 := (zs 864000 br30 br30)

def br45 := (ws 480000 (zs 864000 br42 br43) br44)

def br46 := (ws 60000 tip tip)

def br47 := (ws 120000 (zs 992208 br46 br46) tip)

def br48 := (ws 120000 (zs 1056624 br46 br46) tip)

def br49 := (ws 360000 tip tip)

def br50 := (ws 240000 (zs 1024416 br47 br48) (zs 1024416 tip br49))

def br51 := (ws 120000 (zs 1121040 br46 br46) tip)

def br52 := (ws 120000 (zs 1185456 br46 br46) tip)

def br53 := (ws 240000 (zs 1153248 br51 br52) (zs 1153248 br49 br49))

def br54 := (ws 120000 (zs 1239560 br46 tip) tip)

def br55 := (ws 240000 (zs 1261456 br54 tip) (zs 1261456 br49 tip))

def br56 := (zs 1436624 tip tip)

def br57 := (ws 840000 tip tip)

def br58 := (zs 1524208 br57 br57)

def br59 := (zs 384000 (zs 192000 tip tip) br28)

def br60 := (ws 480000 br8 tip)

def br61 := (zs 1392832 br60 (ws 480000 br19 tip))

def br62 := (zs 960000 br23 (zs 1217664 br23 br61))

def br63 := (ws 900000 tip tip)

def br64 := (ws 600000 tip tip)

def br65 := (ws 930000 tip tip)

def br66 := (ws 840000 tip (zs 1185456 br63 br63))

def br67 := (zs 1305248 br32 br32)

def br68 := (ws 840000 tip (zs 1239560 br63 tip))

def br69 := (zs 1349040 br57 br57)

def br70 := (ws 720000 tip br69)

def br71 := (zs 1436624 br57 br57)

end Arbor.Wide.Box
end

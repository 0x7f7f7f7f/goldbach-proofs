import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Book
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Kernel

section
noncomputable section
namespace Arbor.EvenZero
open Fund

structure Window (z D X P : ℝ) : Prop where
  hz : 0 < z
  hq : z ≤ q
  d0 : 0 ≤ D
  d2 : D ≤ 2
  x0 : 0 ≤ X
  x1 : X ≤ 1
  p2 : P ≤ 2
  either : X ≤ P ∨ (1-2*z ≤ X ∧ X-P ≤ 1-z/q)

def temp (z D X P a L b H J r : ℝ) :=
  (J-0.434)*X + H*X^2 - r*P - z*(L+b*X)*(P-X) + a*z*(2*D*(P-X)-D^2)

def corner (z L b H J r : ℝ) :=
  (J-0.434+H-r+z*b*(1-z/q))*(1-2*z) + (r+z*L)*(1-z/q)

variable {z D X P a L b H J r : ℝ}

theorem template_bound (h : Window z D X P)
    (ha : 0 ≤ a) (hl : 0 ≤ L) (hb : 0 ≤ b) (hh : 0 ≤ H) (hr : 0 ≤ r)
    (hbase : 2*a*z ≤ r+z*L)
    (hslope : J-0.434+H-r+z*b*(1-z/q) ≤ 0)
    (hcorner : corner z L b H J r ≤ 0.022) :
    temp z D X P a L b H J r ≤ 0.022 := by
  have hz := h.hz
  have hx := h.x0
  have hsq : H*X^2 ≤ H*X := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hx h.x1) hh
  have ht : 0 ≤ 1-z/q := sub_nonneg.mpr ((div_le_one q_pos).mpr h.hq)
  unfold temp
  rcases h.either with hq|⟨hx1,hq⟩
  · have h0 : 0 ≤ P-X := sub_nonneg.mpr hq
    have h1 : P-X ≤ 2 := by linarith only [h.p2,hx]
    have hD : 2*D*(P-X)-D^2 ≤ 2*(P-X) := by
      linarith only [sq_nonneg (D-(P-X)),mul_le_mul_of_nonneg_right h1 h0]
    have h2 : J-0.434+H-r ≤ 0 := by
      linarith only [hslope,mul_nonneg (mul_nonneg hz.le hb) ht]
    linarith only [hsq,mul_le_mul_of_nonneg_right hbase h0,
      mul_le_mul_of_nonneg_right h2 hx, mul_le_mul_of_nonneg_left hD (mul_nonneg ha hz.le),
      mul_nonneg (mul_nonneg (mul_nonneg hz.le hb) hx) h0]
  · by_cases hp : 0 ≤ P-X
    · have h1 : P-X ≤ 2 := by linarith only [h.p2,hx]
      have hD : 2*D*(P-X)-D^2 ≤ 2*(P-X) := by
        linarith only [sq_nonneg (D-(P-X)),mul_le_mul_of_nonneg_right h1 hp]
      have h2 : J-0.434+H-r ≤ 0 := by
        linarith only [hslope,mul_nonneg (mul_nonneg hz.le hb) ht]
      linarith only [hsq,mul_le_mul_of_nonneg_right hbase hp,
        mul_le_mul_of_nonneg_right h2 hx, mul_le_mul_of_nonneg_left hD (mul_nonneg ha hz.le),
        mul_nonneg (mul_nonneg (mul_nonneg hz.le hb) hx) hp]
    have hD : 2*D*(P-X)-D^2 ≤ 0 := by
      linarith only [mul_nonpos_of_nonneg_of_nonpos h.d0 (not_le.mp hp).le, sq_nonneg D]
    have h1 : 0 ≤ r + z*(L+b*X) := by positivity
    unfold corner at hcorner
    linarith only [hsq,mul_le_mul_of_nonpos_left hx1 hslope,hcorner,
      mul_le_mul_of_nonneg_left hq h1, mul_le_mul_of_nonneg_left hD (mul_nonneg ha hz.le)]

theorem vCorner (h0 : 0 < z) (hu : z ≤ q) :
    corner z 0.759 (1/12+0.9867*z) (z/24+0.27885*z^2) (0.206+0.429*z) 0.225 ≤ 0.022 := by
  unfold corner q
  have hq : z ≤ 49/120 := hu
  have h₁ : z-0.27 ≤ 0.14 := by linarith
  have h₂ : (z-0.27)^2 ≤ 0.08 := by linarith only [h0,mul_le_mul_of_nonneg_right hq h0.le]
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (z-0.27)),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg (z-0.27)),
    sq_nonneg (z-0.27),sq_nonneg (z-0.275)]

theorem uCorner (hu : z ≤ q) :
    corner z 2.3 (1/12) (z/24) 0 0.17 ≤ 0.022 := by
  unfold corner q
  have hq : z ≤ 49/120 := hu
  have h₁ : z-0.27 ≤ 0.14 := by linarith
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (z-0.27)),
    sq_nonneg (z-0.27),sq_nonneg (z-0.272)]

theorem vTemp (h : Window z D X P) {γ : ℝ} (hg : 0 ≤ γ) (hg' : γ ≤ 0.103) :
    temp z D X P (1/24+γ+0.87285*z) 0.759 (1/12+0.9867*z) (z/24+0.27885*z^2)
      (2*γ+0.429*z) 0.225 ≤ 0.022 := by
  have hz := h.hz
  have hq : z ≤ 49/120 := h.hq
  have h1 : 0 ≤ 1-z/q := sub_nonneg.mpr ((div_le_one q_pos).mpr h.hq)
  have h2 : z*(1-z/q) ≤ 0.103 := by
    unfold q
    linarith only [sq_nonneg (z - 49/240)]
  apply template_bound h <;> try positivity
  · linarith only [mul_le_mul_of_nonneg_right hg' hz.le,hq,mul_le_mul_of_nonneg_right hq hz.le]
  · have hb : 1/12+0.9867*z ≤ 0.5 := by linarith
    linarith only [hg',hq,mul_le_mul_of_nonneg_right hq hz.le,h2,
      mul_le_mul_of_nonneg_right hb (mul_nonneg hz.le h1)]
  · refine le_trans ?_ (vCorner hz h.hq)
    unfold corner
    linarith only [mul_le_mul_of_nonneg_right hg' (show 0 ≤ 1-2*z by linarith)]

theorem uTemp (h : Window z D X P) :
    temp z D X P (1/24+1.15*z) 2.3 (1/12) (z/24) 0 0.17 ≤ 0.022 := by
  have hz := h.hz
  have hq : z ≤ 49/120 := h.hq
  apply template_bound h <;> try positivity
  · linarith only [hz,mul_le_mul_of_nonneg_right hq hz.le]
  · unfold q; linarith only [hq,sq_nonneg z]
  · exact uCorner h.hq

end Arbor.EvenZero
end
end

section
noncomputable section
namespace Arbor.EvenZero
open Fund

def fL (a b L D X : ℝ) : ℝ := L + b*X - 2*a*D

def kPos (z a b L D X h : ℝ) : ℝ := h - z * fL a b L D X

def kNeg (z a b L D X H J : ℝ) : ℝ :=
  z * fL a b L D X + 2*H*X + J - b*z*D

structure RealOK (z D X P a L b H J r h δ : ℝ) : Prop where
  win : Window z D X P
  tmp : temp z D X P a L b H J r ≤ 0.022
  aok : a + 1/2*z ≤ 20/9*K z*z
  bok : 0 ≤ b ∧ b ≤ 1/2
  hok : H ≤ 1/10
  pos : |kPos z a b L D X h| ≤ 2*c z*z+δ
  neg : -2*c z*z ≤ kNeg z a b L D X H J ∧ kNeg z a b L D X H J ≤ 2*c z*z+1/2

variable {z D X P γ : ℝ}

theorem k_lower_A (hz : 0 < z) : 20/9*(1/12+2/3*z) ≤ 20/9*K z*z := by
  have h : 1/12+2/3*z ≤ K z*z := by
    have k := K_c hz
    rw [div_le_iff₀ (by positivity)] at k
    unfold c at k
    linarith only [k]
  linarith only [h]

theorem vCoeff (w : Window z D X P) (hg : 0 ≤ γ) (hg' : γ ≤ 0.103) :
    RealOK z D X P (1/24+γ+0.87285*z) 0.759 (1/12+0.9867*z) (z/24+0.27885*z^2)
      (2*γ+0.429*z) 0.225 0 0.06 := by
  have hz := w.hz
  have hq : z ≤ 49/120 := w.hq
  have hx := w.x0
  have hd := w.d0
  let a := 1/24+γ+0.87285*z
  let b := 1/12+0.9867*z
  let H := z/24+0.27885*z^2
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hh : 0 ≤ H := by unfold H; positivity
  have hD := mul_le_mul_of_nonneg_left w.d2 (mul_nonneg ha hz.le)
  have hD' := mul_le_mul_of_nonneg_left w.d2 (mul_nonneg hb hz.le)
  have hX := mul_le_mul_of_nonneg_left w.x1 (mul_nonneg hb hz.le)
  have hX' := mul_le_mul_of_nonneg_left w.x1 hh
  have hX0 := mul_nonneg (mul_nonneg hb hz.le) hx
  have hX0' := mul_nonneg hh hx
  have hD0 := mul_nonneg (mul_nonneg ha hz.le) hd
  have hD0' := mul_nonneg (mul_nonneg hb hz.le) hd
  unfold a at hD hD0
  unfold b at hD' hX hX0 hD0'
  unfold H at hX' hX0'
  have h2 := mul_le_mul_of_nonneg_right hq hz.le
  refine ⟨w,vTemp w hg hg',?_,⟨hb,?_⟩,?_,?_,?_⟩
  · linarith only [hg',k_lower_A hz,hz]
  · linarith only [hq]
  · linarith only [hq,h2]
  · rw [abs_le]
    unfold kPos fL c
    constructor
    · linarith only [hX,hD0,sq_nonneg (z-0.15),hq]
    · linarith only [hD,hX0,mul_le_mul_of_nonneg_right hg' hz.le,h2,hz]
  · unfold kNeg fL c
    constructor
    · linarith only [hD,hX0,hD',hX0',h2,hz,mul_nonneg hg (show 0 ≤ 2-4*z by linarith)]
    · linarith only [hD0,hX,hD0',hX',hg',sq_nonneg (z-0.455),hq]

theorem uCoeff (w : Window z D X P) :
    RealOK z D X P (1/24+1.15*z) 2.3 (1/12) (z/24) 0 0.17 0.325 (0.325-0.60*z) := by
  have hz := w.hz
  have hq : z ≤ 49/120 := w.hq
  have hD := mul_le_mul_of_nonneg_left w.d2
    (show 0 ≤ (1/24+1.15*z)*z by positivity)
  have hD' := mul_le_mul_of_nonneg_left w.d2 hz.le
  have hX := mul_le_mul_of_nonneg_left w.x1 hz.le
  have hX0 := mul_nonneg hz.le w.x0
  have hD0 := mul_nonneg (show 0 ≤ (1/24+1.15*z)*z by positivity) w.d0
  have hD0' := mul_nonneg hz.le w.d0
  have h2 := mul_le_mul_of_nonneg_right hq hz.le
  refine ⟨w,uTemp w,?_,by norm_num,?_,?_,?_⟩
  · linarith only [k_lower_A hz,hq]
  · linarith only [hq]
  · rw [abs_le]
    unfold kPos fL c
    constructor
    · linarith only [hX,hD0,sq_nonneg (z-49/120),hq]
    · linarith only [hD,hX0,h2,hz]
  · unfold kNeg fL c
    constructor
    · linarith only [hD,hX0,hD',h2,hz]
    · linarith only [hD0,hX,hD0',sq_nonneg (z-0.4)]

end Arbor.EvenZero
end
end

section
noncomputable section
namespace Arbor.EvenZero
open Fund

variable {z D X P a L b H J r h δ : ℝ}

def realCore (z X P a L b H J r h R E u v : ℝ) : ℝ :=
  a * R^2 / z + L*R + b*R*(X+E) + H*(X+E)^2 + J*(X+E)
    - 0.434*X - r*P + h*(u+v)

def realBank (z F E u v : ℝ) : ℝ :=
  20/9*K z*F^2 + 2*c z*z*(|E|+|u|+|v|) + 7/25*(E^2+u^2+v^2) + 1/2*max 0 E

theorem RealOK.square (hh : RealOK z D X P a L b H J r h δ) (F E : ℝ) :
    a * F^2 / z + b * F * E + H * E^2 ≤ 20/9*K z*F^2 + 7/25*E^2 := by
  have hz := hh.win.hz
  have hq : a * F^2 / z + 1/2*F^2 ≤ 20/9*K z*F^2 := by
    apply le_sub_iff_add_le.mp
    rw [div_le_iff₀ hz]
    linarith only [mul_le_mul_of_nonneg_right hh.aok (sq_nonneg F)]
  have hfe : b * F * E ≤ 1/2 * |F| * |E| := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hh.bok.1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh.bok.2 (abs_nonneg _))
      (abs_nonneg _)
  have hs : 1/2 * |F| * |E| ≤ 1/2*F^2 + 1/8*E^2 := by
    linarith only [sq_nonneg (|F|-|E|/2),sq_abs F,sq_abs E]
  linarith only [hq,hfe,hs,mul_le_mul_of_nonneg_right hh.hok (sq_nonneg E),sq_nonneg E]

theorem RealOK.payPositive (hh : RealOK z D X P a L b H J r h δ) (u : ℝ) :
    kPos z a b L D X h * u ≤ 2*c z*z*|u| + 7/25*u^2 + 25/28*δ^2 := by
  refine le_trans (le_abs_self _) ?_
  rw [abs_mul]
  refine le_trans (mul_le_mul_of_nonneg_right hh.pos (abs_nonneg u)) ?_
  linarith only [sq_nonneg (14*|u|-25*δ),sq_abs u]

theorem RealOK.payNegative (hh : RealOK z D X P a L b H J r h δ) (E : ℝ) :
    kNeg z a b L D X H J * E ≤ 2*c z*z*|E| + 1/2*max 0 E := by
  rcases le_total 0 E with h0|h0
  · rw [abs_of_nonneg h0,max_eq_right h0]
    linarith only [mul_le_mul_of_nonneg_right hh.neg.2 h0]
  · rw [abs_of_nonpos h0,max_eq_left h0]
    linarith only [mul_le_mul_of_nonpos_right hh.neg.1 h0]

theorem RealOK.identity (hh : RealOK z D X P a L b H J r h δ) (R F E u v : ℝ)
    (hr : R = z*(X+E-(P+(u+v)))) (hf : F = R+z*D) :
    realCore z X P a L b H J r h R E u v =
      a * F^2 / z + b * F * E + H * E^2 + temp z D X P a L b H J r +
      kPos z a b L D X h * u + kPos z a b L D X h * v + kNeg z a b L D X H J * E := by
  have hz := hh.win.hz
  unfold realCore temp kPos kNeg fL
  rw [hf,hr]
  field_simp
  ring

theorem RealOK.pay (hh : RealOK z D X P a L b H J r h δ) (R F E u v : ℝ)
    (hr : R = z*(X+E-(P+(u+v)))) (hf : F = R+z*D) :
    realCore z X P a L b H J r h R E u v ≤ realBank z F E u v + 0.022 + 25/14*δ^2 := by
  rw [hh.identity R F E u v hr hf]
  unfold realBank
  linarith only [hh.square F E,hh.tmp,hh.payPositive u,hh.payPositive v,hh.payNegative E]

theorem realV (hw : Window z D X P) {γ : ℝ} (hg : 0 ≤ γ) (hg' : γ ≤ 77/750)
    (R F E u v : ℝ) (hr : R = z*(X+E-(P+(u+v)))) (hf : F = R+z*D) :
    (R + z*(X+E))^2 / (24*z) + 0.165*(1 + 2.3*R + 1.3*z*(X+E))^2 +
      γ*(R^2/z+2*(X+E)) - (0.225+0.6*γ)*P - 0.434*X ≤
      realBank z F E u v + 0.194 := by
  have hz := hw.hz
  have he :
      (R + z*(X+E))^2 / (24*z) + 0.165*(1 + 2.3*R + 1.3*z*(X+E))^2 +
        γ*(R^2/z+2*(X+E)) - (0.225+0.6*γ)*P - 0.434*X =
      realCore z X P (1/24+γ+0.87285*z) 0.759 (1/12+0.9867*z) (z/24+0.27885*z^2)
        (2*γ+0.429*z) 0.225 0 R E u v + 0.165-0.6*γ*P := by
    unfold realCore
    field_simp
    ring
  have hP : 0 ≤ P := by
    rcases hw.either with h|h
    · exact hw.x0.trans h
    · have hq : z/q ≥ 2*z := by
        unfold q
        linarith only [hz]
      linarith only [h.1,h.2,hq]
  rw [he]
  linarith only [(vCoeff hw hg (by linarith only [hg'])).pay R F E u v hr hf, mul_nonneg hg hP]

theorem realU (hw : Window z D X P) (R F E u v : ℝ)
    (hr : R = z*(X+E-(P+(u+v)))) (hf : F = R+z*D) :
    (R + z*(X+E))^2 / (24*z) + 1.15*(1+R)^2 - 0.17*P + 0.325*(u+v) - 0.434*X ≤
      realBank z F E u v + 1.172 + 25/14*(0.325-0.60*z)^2 := by
  have hz := hw.hz
  calc
    _ = realCore z X P (1/24+1.15*z) 2.3 (1/12) (z/24) 0 0.17 0.325 R E u v + 1.15 := by
      unfold realCore
      field_simp
      ring
    _ ≤ _ := by linarith only [(uCoeff hw).pay R F E u v hr hf]

end Arbor.EvenZero
end
end

section
noncomputable section
namespace Arbor.EvenZero
open Fund EvenRow

def imagBank (z x e : ℝ) : ℝ := M z 0 x e + (K z - 0.28)*e^2

variable {z x γ w : ℝ}

theorem imagV_quad (_hz : 0 < z) (hq : z ≤ q) (hg : γ ≤ 77/750) (B N : ℝ) :
    (B/2+N)^2/6+0.165*z*(2.3*B+2.6*N)^2 + γ * B^2 - 8/3*N^2 ≤ 0.62*B^2 := by
  have hq' : z ≤ 49/120 := hq
  linarith only [mul_le_mul_of_nonneg_right hq' (sq_nonneg (2.3*B+2.6*N)),
    mul_le_mul_of_nonneg_right hg (sq_nonneg B),
    sq_nonneg (N-0.238*B),sq_nonneg N,sq_nonneg B]

theorem imagV (hz : 0 < z) (hq : z ≤ q) (hg : γ ≤ 77/750)
    (hx : 0 ≤ x) (hxz : x ≤ z) (e N : ℝ) :
    ((x+e)/2+N)^2/6+0.165*z*(2.3*(x+e)+2.6*N)^2 + γ*(x+e)^2 -
      1.65*(x+e) + 0.495*x - 8/3*N^2 ≤ imagBank z x e := by
  have hx1 := hxz.trans (hq.trans q_lt.le)
  have ht : BridgeLemmas.rho0 z + 0.495 + (0.62-9/20*z^2)*x ≤ 1.65 := by
    linarith only [rho_cap z,hx1,mul_nonneg (sq_nonneg z) hx]
  have hh := b_row (b:=0) le_rfl hx e (1.65) 0.62 0.495 0.28 0 (by norm_num)
    (by norm_num) (by linarith only [K_lower hz]) ht
    (by linarith only [rho_cap z]) (by linarith only [hx1])
  unfold imagBank
  linarith only [hh,imagV_quad hz hq hg (x+e) N]

theorem imagU_quad (hq : z ≤ q) (hw0 : 0 ≤ w) (hw : w ≤ 1) (B N : ℝ) :
    (B/2+N)^2/6 + 1.15*z*B^2 - 0.33*w*(2.3*B+2.6*N) - 8/3*N^2 ≤
    0.515*B^2 - 0.7876*w*B + 0.074 := by
  have hq' : z ≤ 49/120 := hq
  linarith only [sq_nonneg (N-B/30+0.858*w/5), sq_nonneg B,
    mul_le_mul_of_nonneg_right hq' (sq_nonneg B), mul_le_mul_of_nonneg_right hw hw0,hw]

theorem imagU_linear (hx : 0 ≤ x) (hw0 : 0 ≤ w) (hw : w ≤ 1) (e : ℝ) :
    -(w*(x+e)) ≤ max 0 (x/2-(x+e)) := by
  rcases le_total 0 (x+e) with h|h
  · exact (neg_nonpos.mpr (mul_nonneg hw0 h)).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    linarith only [hx,mul_le_mul_of_nonpos_right hw h]

theorem imagU (hz : 0 < z) (hq : z ≤ q) (hw0 : 0 ≤ w) (hw : w ≤ 1)
    (hx : 0 ≤ x) (hxz : x ≤ z) (e N : ℝ) :
    ((x+e)/2+N)^2/6 + 1.15*z*(x+e)^2 - 0.33*w*(2.3*(x+e)+2.6*N) - 8/3*N^2 +
      0.495*x ≤ imagBank z x e + 0.49 - 25/14*(0.325-0.60*z)^2 := by
  have hq' : z ≤ 49/120 := hq
  have ht : 0.515*x^2 + 0.755*x + 0.074 + 25/14*(0.325-0.60*z)^2 ≤ 0.49 := by
    linarith only [pow_le_pow_left₀ hx hxz 2, hxz, hq',mul_le_mul_of_nonneg_right hq' hz.le]
  have ha : 1.03*x*e ≤ 0.5*|e| := by
    have h1 : 1.03*x ≤ 0.5 := by linarith only [hxz,hq']
    linarith only [mul_le_mul_of_nonneg_right h1 (abs_nonneg e),
      mul_le_mul_of_nonneg_left (le_abs_self e) hx]
  unfold imagBank
  rw [M_low]
  unfold templ
  linarith only [imagU_quad hq hw0 hw (x+e) N,imagU_linear hx hw0 hw e,ha,ht,
    mul_le_mul_of_nonneg_right (K_lower hz) (sq_nonneg e),sq_nonneg e,
    le_max_left 0 (x/2-(x+e)),mul_le_mul_of_nonneg_right (rho_cap z) hx,
    mul_nonneg (sq_nonneg z) (sq_nonneg x)]

end Arbor.EvenZero
end
end

section
noncomputable section
namespace Arbor.LowMixed

open LowKernel

variable {a : ℝ}

theorem disc_pos (a : ℝ) : 0 < disc a := Real.exp_pos _

theorem disc_one (ha : 0 ≤ a) : disc a ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)

theorem disc_base (a : ℝ) : disc a*(1+a) ≤ 1 := by
  unfold disc
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one, add_comm]
  exact Real.add_one_le_exp _

theorem disc_loss (a : ℝ) : 1-disc a ≤ a := by
  unfold disc
  linarith only [Real.add_one_le_exp (-a)]

theorem disc_gain (ha : 0 ≤ a) : 2*(a - (1-disc a)) ≥ a*(1-disc a) := by
  let g := fun t : ℝ => t-2+(t+2)*Real.exp (-t)
  have hm : MonotoneOn g (Set.Ici 0) := by
    apply BernsteinCert.monotoneOn_Ici_of_hasDerivAt_nonneg
      (f' := fun t => 1-Real.exp (-t)*(1+t))
    · intro t _
      have h1 := (hasDerivAt_id' t).sub_const 2
      have h2 := ((hasDerivAt_id' t).add_const 2).fun_mul ((hasDerivAt_id' t).neg.exp)
      convert h1.fun_add h2 using 1
      simp only [Pi.neg_apply]
      ring
    · intro t _
      exact sub_nonneg.mpr (disc_base t)
  have hv := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ha) ha
  simp only [g,neg_zero,Real.exp_zero] at hv
  unfold disc
  linarith only [hv]

theorem disc_margin (ha : 0 ≤ a) : 1-disc a + (1-disc a)^2 / 2 ≤ a := by
  linarith only [disc_gain ha,mul_le_mul_of_nonneg_right (disc_loss a) (sub_nonneg.mpr (disc_one ha))]

theorem disc_square (ha : 0 ≤ a) : a^2*disc a ≤ (1-disc a)^2 := by
  have hs := Real.self_le_sinh_iff.mpr (show 0 ≤ a/2 by positivity)
  rw [Real.sinh_eq] at hs
  have he := mul_le_mul_of_nonneg_right hs (Real.exp_pos (-(a/2))).le
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,sub_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,
    ← Real.exp_add,show -(a/2)+-(a/2) = -a by ring] at he
  have h1 : a*Real.exp (-(a/2)) ≤ 1-disc a := by unfold disc; linarith only [he]
  have ht := pow_le_pow_left₀ (mul_nonneg ha (Real.exp_pos _).le) h1 2
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add,
    show -(a/2)+-(a/2) = -a by ring] at ht
  exact ht

theorem disc_blend (ha : 0 ≤ a) :
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ disc a*a = (1-disc a)*w := by
  have h1 : 0 ≤ disc a*a := mul_nonneg (disc_pos a).le ha
  have h2 : disc a*a ≤ 1-disc a := by linarith only [disc_base a]
  rcases (disc_one ha).eq_or_lt with h|h
  · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
  · have hu := sub_pos.mpr h
    exact ⟨disc a*a/(1-disc a),div_nonneg h1 hu.le,(div_le_one hu).mpr h2,
      (mul_div_cancel₀ _ hu.ne').symm⟩

end Arbor.LowMixed
end
end

section
noncomputable section
namespace Arbor.LowMixed

open LowKernel LowRow Fund

variable {W : Type*} [Fintype W] {A : W → W → Prop}
  {sp : SpeSplit A (bias A)} {r : Base} {cap : Fin 3 → ℝ}

def clipTerm (r : Base) (z : ℝ) :=
  remA r.v z ^ 2 / z + r.v.b z ^ 2 + 2*(r.c r.j).entry.b z

theorem row_eq (r : Base) (z : ℝ) :
    remA r.v z = z*((r.c r.j).entry.b z-((r.c r.i).entry.b z+(r.c r.l).entry.b z)) := by
  unfold remA
  rw [r.scene.row,Chart.row,r.scene.triple.sum]
  simp [r.scene.si,r.scene.sl,r.scene.sj,bandSign]
  ring

theorem leg_bound (x : Book sp r cap) :
    mu sp.moment (remA r.v) ≤ sp.moment (r.c r.j).entry.b - 2*ell (x.l r.i) (x.l r.l) := by
  have hf : mu sp.moment (remA r.v) = sp.moment (r.c r.j).entry.b -
      (sp.moment (r.c r.i).entry.b+sp.moment (r.c r.l).entry.b) := by
    unfold mu
    rw [← sp.moment_add,← sp.moment_sub]
    apply moment_eq_pos
    intro z hz _
    rw [row_eq,mul_div_cancel_left₀ _ hz.ne']
  unfold ell
  linarith only [hf,x.leg r.i,x.leg r.l]

theorem split_pos (z : ℝ) : z = pos z - neg z := by
  unfold LowKernel.pos LowKernel.neg
  rcases le_total z 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring

theorem a_pos (x : Book sp r cap) : 0 ≤ x.a := le_max_right _ _

theorem clip_arg (x : Book sp r cap) :
    size sp.moment (remA r.v) r.v.b-(1+x.a)^2 ≤
      sp.moment (clipTerm r) - 4*pos (ell (x.l r.i) (x.l r.l)) + (2*x.a-x.a^2) := by
  have hf : sp.moment (clipTerm r) = h1 sp.moment (remA r.v) + h2 sp.moment r.v.b +
      2*sp.moment (r.c r.j).entry.b := by
    unfold clipTerm h1 h2
    rw [sp.moment_add,sp.moment_add,sp.moment_smul]
  have he : ell (x.l r.i) (x.l r.l) = pos (ell (x.l r.i) (x.l r.l)) - x.a :=
    split_pos _
  unfold LowKernel.size
  linarith only [hf,leg_bound x,he]

theorem clip_pos_zero (x : Book sp r cap) (γ : ℝ) :
    disc x.a * γ * pos (ell (x.l r.i) (x.l r.l)) =
      γ * pos (ell (x.l r.i) (x.l r.l)) := by
  rcases le_total (ell (x.l r.i) (x.l r.l)) 0 with h|h
  · simp [LowKernel.pos,max_eq_right h]
  · have ha : x.a = 0 := max_eq_right (neg_nonpos.mpr h)
    rw [ha]
    simp [disc]

theorem clip_tail {a α : ℝ} (ha : 0 ≤ a) (hα : 0 ≤ α) :
    disc a*(α/(1+a))*(2*a-a^2) ≤ 2*α*(1-disc a)*disc a := by
  have hh : (2*a-a^2)/(1+a) ≤ 2*(1-disc a) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [disc_base a,sq_nonneg a]
  have h := mul_le_mul_of_nonneg_left hh (mul_nonneg (disc_pos a).le hα)
  convert h using 1 <;> ring

theorem clip_bound (x : Book sp r cap) {θ β : ℝ} (h : 0 ≤ θ*β) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ θ*β*2/9 ∧
    θ*β*disc x.a*symClip sp.moment (remA r.v) r.v.b x.a ≤
      disc x.a*γ*sp.moment (clipTerm r) - 4*γ*pos (ell (x.l r.i) (x.l r.l)) +
      2*(θ*β*2/9)*(1-disc x.a)*disc x.a := by
  have ha := a_pos x
  have hα : 0 ≤ θ*β*2/9 := by positivity
  have hv := (disc_pos x.a).le
  unfold symClip
  rcases le_total (size sp.moment (remA r.v) r.v.b-(1+x.a)^2) 0 with h0|h0
  · refine ⟨0,le_rfl,hα,?_⟩
    rw [max_eq_right h0]
    have hu := sub_nonneg.mpr (disc_one ha)
    simp only [mul_zero,zero_mul,sub_zero,zero_add]
    positivity
  · let γ := (θ*β*2/9)/(1+x.a)
    have hg : 0 ≤ γ := by unfold γ; positivity
    refine ⟨γ,hg,(div_le_self hα (by linarith)),?_⟩
    rw [max_eq_left h0]
    have h1 := mul_le_mul_of_nonneg_left (clip_arg x) (mul_nonneg hv hg)
    have h2 := clip_pos_zero x γ
    have h3 : disc x.a*γ*(2*x.a-x.a^2) ≤ 2*(θ*β*2/9)*(1-disc x.a)*disc x.a :=
      clip_tail ha hα
    have he : θ*β*disc x.a*(2/(9*(1+x.a))) = disc x.a*γ := by unfold γ; field_simp
    rw [← mul_assoc,he]
    linarith only [h1,h2,h3]

end Arbor.LowMixed
end
end

section
noncomputable section
namespace Arbor.LowMixed

open LowKernel LowRow GlobalTree Fund

variable {W : Type*} [Fintype W] {A : W → W → Prop}
  {sp : SpeSplit A (bias A)} {r : Base} {cap : Fin 3 → ℝ}
  {κi κl : ℝ} {fee : Spec}

def totY (r : Base) (z : ℝ) : ℝ :=
  yr (remA r.v) (r.c r.j).entry.b z ^ 2/z + yi r.v.b (side (r.t r.j) (r.c r.j)) z ^ 2

def realQ (r : Base) (cfg : Config) :=
  qr (remA r.v) (r.c r.j).entry.b (r.c r.i).entry.b (r.c r.l).entry.b cfg.k cfg.d

def imagQ (r : Base) (cfg : Config) :=
  qi r.v.b (side (r.t r.j) (r.c r.j)) (side (r.t r.i) (r.c r.i))
    (side (r.t r.l) (r.c r.l)) cfg.k cfg.d

def qq (r : Base) (cfg : Config) (z : ℝ) := realQ r cfg z ^ 2 + z*imagQ r cfg z ^ 2

def energy (r : Base) (z : ℝ) := (1+remA r.v z)^2 + z*r.v.b z^2

def qual (cfg : Config) : ℝ := 33/20*2*cfg.α

def dc : ℝ := 3*(13/10-2*(77/750)-(33/20)^2/(4*(23/20)))

def costV (r : Base) (cfg : Config) (γ z : ℝ) :=
  totY r z/6 + qual cfg*qq r cfg z + γ*clipTerm r z - 33/20*r.v.b z +
    rates r.v (33/20) 0 z - r.posV γ z

def costU (r : Base) (cfg : Config) (w z : ℝ) :=
  totY r z/6 + 23/20*energy r z - 2*qual cfg*w*imagQ r cfg z +
    rates r.v (33/20) 0 z - r.posU z - dc

def purse (r : Base) (κi κl : ℝ) (fee gift : Spec) (z : ℝ) :=
  r.p.charge r.χ r.ω z + r.posA κi κl z + fee z + gift z

def Interpolated (x : Book sp r cap) (κi κl : ℝ) (gift : Spec) : Prop :=
  ∀ γ, 0 ≤ γ → γ ≤ 77/750 →
    x.positiveCost γ + 13/10*(1-disc x.a) + sp.moment (r.posA κi κl) +
      disc x.a * sp.moment (r.posV γ) + (1-disc x.a) * sp.moment r.posU +
      sp.moment gift ≤ cap r.i + cap r.l

theorem plain {x : Book sp r cap} (hi : x.plus r.i κi) (hl : x.plus r.l κl) :
    Interpolated x κi κl (fun _ => 0) := by
  intro γ h0 h1
  have h := x.pos_split hi hl h0 (by linarith only [h1]) (disc_gain (a_pos x))
  rw [sp.moment_const,zero_mul,add_zero]
  norm_num at h
  exact h

theorem boost {x : Book sp r cap} (hi : x.plus r.i κi) (hl : x.bonus r.l) :
    Interpolated x κi (13/40) Fund.C := by
  let cap' := Function.update cap r.l (cap r.l - sp.moment Fund.C)
  let y : Book sp r cap' := ⟨x.m,x.l,x.duo,x.leg⟩
  have hi' : y.plus r.i κi := by
    intro θ hθ
    have h := hi θ hθ
    unfold Book.buys Pay at h ⊢
    simpa only [y,cap',Function.update_of_ne r.scene.triple.ij] using h
  have hl' : y.plus r.l (13/40) := by
    intro θ hθ
    have h := hl θ hθ
    unfold Book.buys Pay at h ⊢
    rw [sp.moment_add] at h
    simp only [y,cap',Function.update_self]
    linarith only [h]
  intro γ h0 h1
  have hp := y.pos_split hi' hl' h0 (by linarith only [h1]) (disc_gain (a_pos y))
  have ha : y.a = x.a := rfl
  have hc : y.positiveCost γ = x.positiveCost γ := rfl
  rw [ha,hc] at hp
  norm_num [cap',Function.update_of_ne r.scene.triple.ij] at hp
  linarith only [hp]

end Arbor.LowMixed
end
end

section
noncomputable section
namespace Arbor.LowMixed

open LowKernel LowRow GlobalTree Fund

variable {W : Type*} [Fintype W] {A : W → W → Prop}
  {sp : SpeSplit A (bias A)} {r : Base} {cap : Fin 3 → ℝ}
  {κi κl : ℝ} {fee gift : Spec} {cfg : Config}

theorem intV {γ : ℝ} (hv : ∀ z, 0 < z → z ≤ Fund.q →
        costV r cfg γ z ≤ purse r κi κl fee gift z) :
    sp.moment (totY r)/6 + qual cfg*sp.moment (qq r cfg) + γ*sp.moment (clipTerm r) -
      33/20*sp.moment r.v.b + sp.moment (rates r.v (33/20) 0) - sp.moment (r.posV γ) ≤
    sp.moment (purse r κi κl fee gift) := by
  have h := moment_mono_pos sp hv
  unfold costV at h
  simp only [sp.moment_add,sp.moment_sub,sp.moment_smul,sp.moment_div] at h
  exact h

theorem intU [Nonempty W] {w : ℝ} (hu : ∀ z, 0 < z → z ≤ Fund.q →
        costU r cfg w z ≤ purse r κi κl fee gift z) :
    sp.moment (totY r)/6 + 33/20*(root sp.moment (remA r.v) r.v.b - sp.moment r.v.b) -
      2*qual cfg*w*sp.moment (imagQ r cfg) + sp.moment (rates r.v (33/20) 0) - sp.moment r.posU +
      2*(77/750) ≤ sp.moment (purse r κi κl fee gift) + 13/10 := by
  have h := moment_mono_pos sp hu
  unfold costU at h
  simp only [sp.moment_add,sp.moment_sub,sp.moment_smul,sp.moment_div,sp.moment_const] at h
  have hm : dot (bias A) (bias A) ≤ 1/3 := by rw [dot_self]; exact skew_bias_sq_le A
  have hr : root sp.moment (remA r.v) r.v.b ≤ sp.moment r.v.b +
      1/(4*(23/33)) + 23/33*sp.moment (energy r) :=
    root_le sp (remA r.v) r.v.b (by norm_num : 0 < (23/33:ℝ))
  unfold dc at h
  linarith only [h,hm,hr]

theorem exp_tail {a : ℝ} (ha : 0 ≤ a) (hcfg : cfg = full ∨ cfg = zeroThree) :
    qual cfg*disc a*a^2 + 2*(77/750)*(1-disc a)*disc a ≤ 2*(77/750)*(1-disc a) := by
  have hs := disc_square ha
  rcases hcfg with rfl|rfl <;> norm_num [qual,full,zeroThree] <;>
    linarith only [hs,sq_nonneg (1-disc a)]

theorem amountL (x : Book sp r cap) (cfg : Config) :
    x.amount - 33/20*x.symL cfg =
      (x.m r.i - x.l r.i) + (x.m r.l - x.l r.l) + (x.m r.j - x.l r.j) +
      pos (ell (x.l r.i) (x.l r.l))/2 + sp.moment (totY r)/6 - 33/20*sp.moment r.v.b +
      33/20*(1-disc x.a)*root sp.moment (remA r.v) r.v.b +
      qual cfg*disc x.a*(sp.moment (qq r cfg) + x.a^2 - 2*x.a*sp.moment (imagQ r cfg)) +
      33/20*cfg.β*disc x.a*symClip sp.moment (remA r.v) r.v.b x.a := by
  unfold Book.amount Book.symL stdM parentU U parentL lam loss shifted quad qual totY qq realQ imagQ
  ring

theorem budget {γ w : ℝ} (x : Book sp r cap) (hh : cfg = full ∨ cfg = zeroThree)
    (hw : disc x.a*x.a=(1-disc x.a)*w)
    (hc : 33/20*cfg.β*disc x.a*symClip sp.moment (remA r.v) r.v.b x.a ≤
      disc x.a*γ*sp.moment (clipTerm r) - 4*γ*pos (ell (x.l r.i) (x.l r.l)) +
      2*(77/750)*(1-disc x.a)*disc x.a)
    (hv : ∀ z, 0 < z → z ≤ Fund.q → costV r cfg γ z ≤ purse r κi κl fee gift z)
    (hu : ∀ z, 0 < z → z ≤ Fund.q → costU r cfg w z ≤ purse r κi κl fee gift z)
    [Nonempty W] :
    x.amount - 33/20*x.symL cfg + sp.moment (rates r.v (33/20) 0) ≤
    x.positiveCost γ + 13/10*(1-disc x.a) + disc x.a * sp.moment (r.posV γ) +
      (1-disc x.a) * sp.moment r.posU + (x.m r.j-x.l r.j) +
      sp.moment (purse r κi κl fee gift) := by
  have h1 := mul_le_mul_of_nonneg_left (intV (sp:=sp) hv) (disc_pos x.a).le
  have h2 := mul_le_mul_of_nonneg_left (intU (sp:=sp) hu) (sub_nonneg.mpr (disc_one (a_pos x)))
  have h3 := congrArg (fun p => 2*qual cfg*p*sp.moment (imagQ r cfg)) hw
  rw [amountL]
  unfold Book.positiveCost
  linarith only [h1,h2,h3,hc,exp_tail (a_pos x) hh]

theorem top_pay [Nonempty W] (x : Book sp r cap)
    (hcfg : cfg = full ∨ cfg = zeroThree)
    (hp : Interpolated x κi κl gift) (hn : x.buys r.j 1 fee)
    (hv : ∀ γ : ℝ, 0 ≤ γ → γ ≤ 77/750 → ∀ z, 0 < z → z ≤ Fund.q →
        costV r cfg γ z ≤ purse r κi κl fee gift z)
    (hu : ∀ w : ℝ, 0 ≤ w → w ≤ 1 → ∀ z, 0 < z → z ≤ Fund.q →
        costU r cfg w z ≤ purse r κi κl fee gift z) :
    x.highPay (x.symL cfg) := by
  have heq : 33/20*cfg.β*2/9 = 77/750 := by
    rcases hcfg with rfl|rfl <;> norm_num [Config.β,full,zeroThree]
  have hb : 0 ≤ 33/20*cfg.β := by linarith only [heq]
  obtain ⟨γ,hγ,hγ',hc⟩ := clip_bound x hb
  rw [heq] at hγ' hc
  obtain ⟨w,hw,hw',he⟩ := disc_blend (a_pos x)
  have hz := budget x hcfg he hc (hv γ hγ hγ') (hu w hw hw')
  unfold Book.highPay Book.pays Pay Base.cost
  rw [r.scene.triple.sum]
  unfold Book.buys Pay at hn
  unfold purse at hz
  rw [sp.moment_add,sp.moment_add,sp.moment_add] at hz
  linarith only [hz,hn,hp γ hγ hγ']

end Arbor.LowMixed
end
end

section
noncomputable section
namespace Arbor.EvenZero
open Fund LowKernel LowRow LowMixed

variable (r : Base) {z : ℝ}

def D (r : Base) := -Jet.slope r.v.a

def N (r : Base) (z : ℝ) := side (r.t r.j) (r.c r.j) z / 2

theorem D_bounds : 0 ≤ D r ∧ D r ≤ 2 := by
  have hs : Chart.cond r.v := r.valid.2.1
  have h1 := hs.1.slope_lower
  have h2 := hs.1.slope_upper
  rw [r.vv] at h1 h2
  unfold D
  constructor <;> linarith only [h1,h2]

theorem D_eq : D r = (r.c r.i).entry.b q + (r.c r.l).entry.b q - (r.c r.j).entry.b q := by
  have h := row_eq r q
  unfold remA at h
  unfold D Jet.slope
  rw [r.vv]
  change -((r.v.a q - 1) / q) = _
  rw [h,mul_div_cancel_left₀ _ q_pos.ne']
  ring

theorem line_eq (v : Entry) (z : ℝ) :
    v.x z = (1-z/q)*v.b 0 + (z/q)*v.b q := by
  unfold Entry.x Jet.line Jet.slope
  change v.b 0 + z*((v.b q-v.b 0)/q) = _
  ring

theorem window (hz : 0 < z) (hu : z ≤ q) :
    Window z (D r) ((r.c r.j).entry.x z) (r.posX z) := by
  obtain ⟨hi,_,hi1,_⟩ := EvenRow.line_ok (r.tree r.i).cond_at hz hu
  obtain ⟨hl,_,hl1,_⟩ := EvenRow.line_ok (r.tree r.l).cond_at hz hu
  obtain ⟨_,hx,hx1,_⟩ := EvenRow.line_ok (r.tree r.j).cond_at hz hu
  refine ⟨hz,hu,(D_bounds r).1,(D_bounds r).2,hx,hx1,?_,?_⟩
  · unfold Base.posX
    linarith only [hi1,hl1]
  rcases le_total ((r.c r.j).entry.x z) (r.posX z) with h|h
  · exact Or.inl h
  have he : r.posX z - (r.c r.j).entry.x z =
      (1-z/q)*((r.c r.i).entry.b 0 + (r.c r.l).entry.b 0 - (r.c r.j).entry.b 0) +
      z/q*(D r) := by
    unfold Base.posX
    rw [line_eq,line_eq,line_eq,D_eq]
    ring
  have hD := mul_nonneg (div_nonneg hz.le q_pos.le) (D_bounds r).1
  have hu0 := sub_nonneg.mpr ((div_le_one q_pos).mpr hu)
  have hsum := mul_nonneg hu0 (add_nonneg hi hl)
  rcases (r.tree r.j).cond_at.2.2.1 with h0|h1
  · left
    rw [h0,sub_zero] at he
    linarith only [he,hD,hsum]
  right
  have hs := (r.tree r.j).cond_at.2.slope_lower
  rw [h1] at hs he
  constructor
  · unfold Entry.x Jet.line
    rw [h1]
    linarith only [mul_le_mul_of_nonneg_left hs hz.le]
  · linarith only [he,hD,hsum]

theorem low_x (hz : 0 < z) : 0 ≤ r.v.x z ∧ r.v.x z ≤ z := by
  have hs : Chart.cond r.v := r.valid.2.1
  have h1 := hs.2.slope_lower
  have h2 := hs.2.slope_upper
  rw [r.low] at h1 h2
  unfold Entry.x Jet.line
  rw [r.low]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h1 hz.le,
    mul_le_mul_of_nonneg_left h2 hz.le]

theorem rem_eq (z : ℝ) :
    remA r.v z = z*((r.c r.j).entry.x z + (r.c r.j).entry.e z -
      (r.posX z + ((r.c r.i).entry.e z + (r.c r.l).entry.e z))) := by
  rw [row_eq]
  unfold Entry.e Base.posX
  ring

theorem F_eq (z : ℝ) : r.v.F z = remA r.v z + z*D r := by
  unfold Entry.F Jet.line remA D
  rw [r.vv]
  ring

theorem J_eq (ha : (r.c r.j).entry.a 0 = 0) (z : ℝ) :
    (r.c r.j).entry.J z = 4*(N r z)^2 := by
  unfold Entry.J N side Entry.second
  rw [ha,sub_zero]
  cases h : r.t r.j <;> norm_num [bandSign] <;> ring

def bank (r : Base) (z : ℝ) :=
  realBank z (r.v.F z) ((r.c r.j).entry.e z) ((r.c r.i).entry.e z) ((r.c r.l).entry.e z) +
  imagBank z (r.v.x z) (r.v.e z) + 0.28*r.v.e z^2 + 0.434*(r.c r.j).entry.x z +
  8/3*N r z^2 + 0.211

theorem G_lower {v : Entry} (h : Chart.cond v) (hu : z ≤ q) :
    2*c z*z*|v.e z| ≤ v.G z := by
  have hb : 0 ≤ v.b 0 := by rcases h.2.2.1 with h0|h0 <;> linarith
  exact le_add_of_nonneg_right (mul_nonneg (eps_nonneg hu) hb)

theorem charge (hz : 0 < z) (hu : z ≤ q) :
    M z 0 (r.v.x z) (r.v.e z) + K z*(r.v.e z^2 + 20/9*r.v.F z^2) +
      2*c z*z*(|(r.c r.j).entry.e z|+|(r.c r.i).entry.e z|+|(r.c r.l).entry.e z|) +
      0.211 ≤ r.p.charge r.χ r.ω z := by
  have hk := K_pos hz.le
  have hK := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right r.ch (sq_nonneg (r.v.e z)))
      (mul_le_mul_of_nonneg_right r.om (sq_nonneg (r.v.F z)))) hk.le
  have hAct : 1 ≤ (r.c r.i).act + (r.c r.l).act + (r.c r.j).act - 1 := by
    linarith only [r.lives]
  have hc : 0 ≤ C z := le_trans (by norm_num) (C_lower hz.le)
  rw [Base.p,Chart.charge,r.scene.triple.sum,r.scene.triple.sum,r.active,Entry.M,r.low]
  linarith only [hK,G_lower (r.tree r.i).cond_at hu,G_lower (r.tree r.l).cond_at hu,
    G_lower (r.tree r.j).cond_at hu, C_lower hz.le,mul_le_mul_of_nonneg_left hAct hc]

theorem bank_le (ha : (r.c r.j).entry.a 0 = 0) (hz : 0 < z) (hu : z ≤ q) :
    bank r z ≤ purse r 0 0 (zeroFee (r.c r.j).entry) (fun _ => 0) z := by
  unfold bank realBank imagBank purse Base.posA zeroFee
  rw [J_eq r ha]
  linarith only [charge r hz hu]

end Arbor.EvenZero
end
end

section
noncomputable section
namespace Arbor.EvenZero
open LowRow LowKernel Fund LowMixed GlobalTree

variable (r : Base) {z : ℝ}

theorem volume (z : ℝ) :
    totY r z / 6 = (remA r.v z + z*(r.c r.j).entry.b z)^2 / (24*z) +
      (r.v.b z/2+N r z)^2/6 := by
  unfold totY N yr yi
  rw [div_mul_eq_div_div]
  ring

theorem q_real (z : ℝ) :
    realQ r zeroThree z = 1 + 2.3*remA r.v z + 1.3*z*(r.c r.j).entry.b z := by
  unfold realQ zeroThree qr yr
  dsimp
  ring

theorem q_imag (z : ℝ) : imagQ r zeroThree z = 2.3*r.v.b z + 2.6*N r z := by
  unfold imagQ zeroThree qi yi N
  dsimp
  ring

theorem qual_zero : qual zeroThree = 0.165 := by norm_num [qual,zeroThree]

theorem cost_v (ha : (r.c r.j).entry.a 0 = 0)
    (γ : ℝ) (hg : 0 ≤ γ) (hg' : γ ≤ 77/750)
    (z : ℝ) (hz : 0 < z) (hu : z ≤ q) :
    costV r zeroThree γ z ≤ purse r 0 0 (zeroFee (r.c r.j).entry) (fun _ => 0) z := by
  apply le_trans _ (bank_le r ha hz hu)
  have h₁ := realV (window r hz hu) hg hg' _ _ _ _ _ (rem_eq r z) (F_eq r z)
  have hx := low_x r hz
  have h₂ := imagV hz hu hg' hx.1 hx.2 (r.v.e z) (N r z)
  have he (v : Entry) : v.x z + v.e z = v.b z := by unfold Entry.e; ring
  rw [he] at h₁ h₂
  rw [costV,volume,qual_zero,qq,q_real,q_imag,clipTerm,rates,Base.posV,bank]
  unfold Base.posX at h₁
  linarith only [h₁,h₂]

theorem cost_u (ha : (r.c r.j).entry.a 0 = 0)
    (w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (z : ℝ) (hz : 0 < z) (hu : z ≤ q) :
    costU r zeroThree w z ≤ purse r 0 0 (zeroFee (r.c r.j).entry) (fun _ => 0) z := by
  apply le_trans _ (bank_le r ha hz hu)
  have h₁ := realU (window r hz hu) _ _ _ _ _ (rem_eq r z) (F_eq r z)
  have hx := low_x r hz
  have h₂ := imagU hz hu hw hw' hx.1 hx.2 (r.v.e z) (N r z)
  have he (v : Entry) : v.x z + v.e z = v.b z := by unfold Entry.e; ring
  rw [he] at h₁ h₂
  rw [costU,volume,qual_zero,q_imag,energy,rates,Base.posU,bank,dc]
  unfold Base.posX at h₁
  linarith only [h₁,h₂]

theorem zero_ok {W : Type*} [Fintype W] [Nonempty W] {A : W → W → Prop}
    (sp : SpeSplit A (bias A)) (cap : Fin 3 → ℝ) : ZeroOK sp r cap := by
  intro x hi hl ha hj
  exact top_pay x (Or.inr rfl) (plain hi hl) (x.zeroFee_pay _ ha hj) (cost_v r ha) (cost_u r ha)

end Arbor.EvenZero
end
end

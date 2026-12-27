import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Single
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Book
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Kernel

section
noncomputable section
namespace Arbor.LowRow
open Fund GlobalTree LowKernel

variable {W : Type*} [Fintype W] {A : W → W → Prop}

def ActiveOK (sp : SpeSplit A (bias A)) (r : Base) (cap : Fin 3 → ℝ) : Prop :=
  ∀ x : Book sp r cap, x.plus r.i 0 → x.odd r.j 1 → 2 ≤ r.χ →
    (r.c r.l).entry.a 0 = 0 → ActiveInput x →
    Offers sp r.p (r.cost sp.moment cap) (plusMenu r.v)

def EvenInputOK (sp : SpeSplit A (bias A)) (r : Base) (cap : Fin 3 → ℝ) : Prop :=
  ∀ x : Book sp r cap, (r.c r.l).entry.a 0 = 0 → ActiveInput x →
    ∃ η : ℝ, ∃ fee : Spec,
      (∀ z : ℝ, 0 < z → z ≤ q →
        Input z η ((r.c r.l).entry.x z) ((r.c r.l).entry.e z)
          (side (r.t r.l) (r.c r.l) z) (fee z)) ∧
      x.m r.l - x.l r.l + LowKernel.pos (x.l r.l)/2 + 1.30*(LowKernel.neg (x.l r.l)/2) ≤
        cap r.l + sp.moment fee

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow
open Fund GlobalTree LowKernel

variable {W : Type*} [Fintype W] {A : W → W → Prop}

def ChildOK (sp : SpeSplit A (bias A)) (r : Base) (cap : Fin 3 → ℝ) : Prop :=
  ∀ x : Book sp r cap, (r.c r.l).entry.a 0 = 0 → ActiveInput x →
    ∃ η : ℝ, ∃ fee : Spec,
      (∀ z : ℝ, 0 < z → z ≤ q →
        Input z η ((r.c r.l).entry.x z) ((r.c r.l).entry.e z)
          (side (r.t r.l) (r.c r.l) z) (fee z)) ∧
      x.m r.l - x.l r.l + LowKernel.pos (x.l r.l)/2 + 1.30*(LowKernel.neg (x.l r.l)/2) ≤
        cap r.l + sp.moment fee + sp.moment (r.c r.l).entry.G

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow

open Fund GlobalTree LowKernel

variable {W : Type*} [Fintype W] {A : W → W → Prop}
  {sp : SpeSplit A (bias A)} {r : Base} {cap : Fin 3 → ℝ}

namespace Base

def Y (r : Base) (z : ℝ) :=
  yr (remA r.v) (r.c r.j).entry.b z ^ 2 / z +
  yi r.v.b (side (r.t r.j) (r.c r.j)) z ^ 2

def QR (r : Base) :=
  qr (remA r.v) (r.c r.j).entry.b (r.c r.i).entry.b (r.c r.l).entry.b paired.k paired.d

def QI (r : Base) :=
  qi r.v.b (side (r.t r.j) (r.c r.j)) (side (r.t r.i) (r.c r.i))
    (side (r.t r.l) (r.c r.l)) paired.k paired.d

def Q2 (r : Base) (z : ℝ) := r.QR z ^ 2 + z * r.QI z ^ 2

def H2 (r : Base) (z : ℝ) := (1+remA r.v z)^2 + z*r.v.b z^2

def ov (r : Base) (z : ℝ) := activeTerm r.D (remA r.v) z + r.v.b z^2/4

def paid (r : Base) (z : ℝ) :=
  r.p.charge r.χ r.ω z - (r.c r.l).entry.G z + posFee (r.c r.i).entry 0 (3/4) z

def vspent (r : Base) (θ j : ℝ) (fee : Spec) (z : ℝ) :=
  r.Y z / 6 + LowRow.m θ * r.Q2 z + clipK θ * r.ov z -
    θ*r.v.b z + rates r.v θ j z + fee z

def uspent (r : Base) (θ j tc w : ℝ) (fee : Spec) (z : ℝ) :=
  r.Y z / 6 + tc * r.H2 z - 2*LowRow.m θ*w*r.QI z +
    rates r.v θ j z + fee z - 3*(1.286-θ^2/(4*tc))

def data (r : Base) (η : ℝ) (fee : Spec) :=
  ∀ z : ℝ, 0 < z → z ≤ q → Input z η ((r.c r.l).entry.x z) ((r.c r.l).entry.e z)
    (side (r.t r.l) (r.c r.l) z) (fee z)

theorem room_le (r : Base) (hχ : 2 ≤ r.χ) {z : ℝ} (hz : 0 < z) (hu : z ≤ q) :
    room z (r.v.x z) (r.v.b z) ((r.c r.i).entry.x z) ((r.c r.i).entry.e z)
        (remA r.v z) r.D + 7/25*r.v.e z^2 ≤ r.paid z := by
  have hK := (K_pos hz.le).le
  have hC : 0 ≤ C z := by linarith only [C_lower hz.le]
  have hG : 0 ≤ (r.c r.j).entry.G z := le_trans
    (mul_nonneg (mul_nonneg (by have h := c_pos hz.le; positivity) hz.le)
      (abs_nonneg _)) (r.G_le r.j hu)
  have he : r.v.b z - r.v.x z = r.v.e z := rfl
  have hm : M z 0 (r.v.x z) (r.v.e z) = r.v.M z := by rw [Entry.M,r.low]
  unfold paid p room posFee Zabs
  rw [he, hm, ← r.F_eq, Chart.charge,r.scene.triple.sum,r.scene.triple.sum,r.active]
  linarith only [r.G_le r.i hu,hG,
    mul_le_mul_of_nonneg_left r.lives hC,
    mul_le_mul_of_nonneg_right hχ (mul_nonneg hK (sq_nonneg (r.v.e z))),
    mul_le_mul_of_nonneg_right r.om (mul_nonneg hK (sq_nonneg (r.v.F z)))]

end Base

namespace Book

theorem active_sign (x : Book sp r cap) (hj : x.odd r.j 1) (z : ℝ) :
    side (r.t r.j) (r.c r.j) z = bandSign (r.t r.j) := by
  rw [side,Entry.second,hj.2,mul_one]

theorem active_rem (x : Book sp r cap) (hj : x.odd r.j 1) (z : ℝ) :
    remA r.v z = -z*((r.c r.i).entry.x z+(r.c r.l).entry.x z+
      (r.c r.l).entry.e z+(r.c r.i).entry.e z) := by
  rw [r.rem_eq,hj.1.2.2.2]
  unfold Entry.e
  ring

theorem active_hl (x : Book sp r cap) (hj : x.odd r.j 1) {z : ℝ}
    (hz0 : 0 ≤ z) (hu : z ≤ q) :
    z * (r.D-1) ≤ q * (r.c r.l).entry.x z := by
  have h1 := (r.tree r.i).cond_at.2.2.2.2.1
  have h2 : 0 ≤ (r.c r.l).entry.b 0 := by
    rcases r.vk r.l with ⟨h,_⟩|⟨h,_⟩ <;> norm_num [h]
  have he : (r.c r.i).entry.b q ≤ 1 := h1
  have h4 := mul_le_mul_of_nonneg_left he hz0
  have h5 := mul_nonneg h2 (sub_nonneg.mpr hu)
  unfold Base.D Entry.x Jet.line Jet.slope
  rw [hj.1.2.2.2]
  change z * (_-1) ≤ q *((r.c r.l).entry.b 0 + z * (((r.c r.l).entry.b q -
    (r.c r.l).entry.b 0) / q))
  unfold q at h4 h5 ⊢
  linarith only [h4,h5]

theorem active_y (x : Book sp r cap) (hj : x.odd r.j 1) (z : ℝ) :
    r.Y z / 6 = ((remA r.v z)^2/z + (r.v.b z+bandSign (r.t r.j))^2)/24 := by
  rw [Base.Y,yr,yi,x.active_sign hj,hj.1.2.2.2]
  ring

theorem active_qr (x : Book sp r cap) (hj : x.odd r.j 1) (z : ℝ) :
    r.QR z = 1 + 3.4*remA r.v z + 1.5*z*((r.c r.l).entry.x z+(r.c r.l).entry.e z) := by
  rw [Base.QR,qr,yr,r.rem_eq,hj.1.2.2.2]
  unfold Entry.e paired
  ring

theorem active_qi (x : Book sp r cap) (hj : x.odd r.j 1) (z : ℝ) :
    r.QI z = auxQ (r.v.b z) (bandSign (r.t r.j)) (side (r.t r.l) (r.c r.l) z) := by
  rw [Base.QI,qi,yi,auxQ,r.col_eq,x.active_sign hj]
  unfold paired
  ring

end Book
end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow
open Fund GlobalTree BridgeLemmas

def spare (z θ : ℝ) : ℝ :=
  if θ = 1/2 then 0.009 else if z ≤ 0.07 then 0.024 else if z ≤ 0.23 then 0.0053 else 0

def turnImag (θ : ℝ) : Prop :=
  ∀ {z η x B H h Y : ℝ}, 0 < z → z ≤ q → (η = 0 ∨ η = 1) →
    0 ≤ x → x ≤ z → Kid z H h →
    imag0 z θ x B (2*K z-0.28) (kPay z θ η B H h Y) + spare z θ ≤ C z

def dT (z θ : ℝ) := 1/24 + 11.56*m θ*z

def turnReal0 (z θ W X D E U y Y : ℝ) : ℝ :=
  let t := W + X + E + U
  z * dT z θ * t^2 - z * lin z θ (X+E) * t
    + 2.25 * m θ * z^2 * (X+E)^2 + 3 * m θ * z * (X+E)
    + y - resK z * (D - t)^2 - 0.225 * W - 0.28 * U^2 - Zabs z * |U| + Y

def turnReal (θ : ℝ) : Prop :=
  ∀ {z η W X D E U y Y : ℝ}, 0 < z → z ≤ q → (η = 0 ∨ η = 1) →
    0 ≤ W → W ≤ 1 → 0 ≤ X → X ≤ 1 → 0 ≤ D → D ≤ 2 → z*(D-1) ≤ q*X →
    Clip z θ D (W+X+E+U) y →
    (Y = lFee z η X E ∨
      (X = 1 ∧ E = 0 ∧ η = 0 ∧ Y = muStar z - 0.45*z^2 - 0.44098)) →
    turnReal0 z θ W X D E U y Y ≤ spare z θ

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow
open Fund GlobalTree BridgeLemmas

def Outer (θ : ℝ) : Prop := θ = 1/2 ∨ θ = 33/20

theorem Outer.range {θ : ℝ} (h : Outer θ) : 0.039 ≤ m θ ∧ m θ ≤ 0.1287 := by
  rcases h with rfl|rfl <;> norm_num [m]

theorem Outer.positive {θ : ℝ} (h : Outer θ) : 0 ≤ θ ∧ θ ≤ 1.65 := by
  rcases h with rfl|rfl <;> norm_num

theorem dT_pos {θ z : ℝ} (h : Outer θ) (hz : 0 ≤ z) : 0 ≤ dT z θ := by
  have hm : 0 ≤ m θ := by linarith only [h.range.1]
  unfold dT
  positivity

theorem K_tangent {z : ℝ} (hz : 0 < z) :
    0.9294 + 3.9*(z-0.3171) ≤ K z := by
  apply le_trans _ (K_bridge hz)
  unfold KFork
  apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
  linarith only [le_max_right (0:ℝ) (z-3171/10000)]

theorem turn_c_slack {z η : ℝ} (hz : 0 < z) (hs : η ≤ 1) :
    0.412 ≤ K z - cl z η := by
  have hn : nu η ≤ 1.65 := by unfold nu; linarith only [hs]
  unfold cl
  linarith only [mul_le_mul_of_nonneg_right hn hz.le,K_lower hz,K_tangent hz]

def overshoot (z θ : ℝ) :=
  max 0 (z * dT z θ + 1.2 * clipK θ * z - resK z)

theorem turn_room {z θ : ℝ} (hz : 0 < z) (hq : z ≤ q) (ht : Outer θ) :
    z * dT z θ + clipK θ * z / 4 ≤ resK z := by
  have hq' : z ≤ 49 / 120 := hq
  have h := mul_le_mul_of_nonneg_right ht.range.2 (sq_nonneg z)
  have h1 := mul_le_mul_of_nonneg_right ht.positive.2 hz.le
  unfold dT clipK
  linarith only [resK_min hz, h, h1, mul_le_mul_of_nonneg_right hq' hz.le,hz]

theorem turn_small {z θ : ℝ} (hz : 0 < z) (ht : Outer θ) :
    z * dT z θ + 1.2 * clipK θ * z - resK z ≤ 0.5084*z+0.0063*z^2 := by
  have h := mul_le_mul_of_nonneg_right ht.range.2 (sq_nonneg z)
  have h1 := mul_le_mul_of_nonneg_right ht.positive.2 hz.le
  unfold dT clipK
  linarith only [resK_min hz,h,h1,hz,sq_nonneg z]

theorem turn_cap {z θ : ℝ} (hz : 0 < z) (ht : Outer θ) :
    overshoot z θ ≤ 0.164 := by
  refine max_le (by norm_num) ?_
  rcases le_total z 0.32 with h|h
  · linarith only [h,pow_le_pow_left₀ hz.le h 2,turn_small hz ht]
  have ht1 := mul_le_mul_of_nonneg_right ht.range.2 (sq_nonneg z)
  have ht2 := mul_le_mul_of_nonneg_right ht.positive.2 hz.le
  have hk := mul_le_mul_of_nonneg_right (K_tangent hz) (sq_nonneg z)
  have h3 := sq_nonneg (z-0.32)
  have h4 := mul_nonneg (sub_nonneg.mpr h) h3
  unfold dT clipK resK
  linarith only [h,h3,h4,hk,ht1,ht2]

theorem turn_cross {z θ : ℝ} (hz : 0 < z) (hq : z ≤ q) (ht : Outer θ)
    {d₀ : ℝ} (hd : 0 ≤ d₀) (hd' : d₀ ≤ overshoot z θ) :
    -0.22 ≤ 2*d₀ - b θ * z^2 ∧ 2*d₀ - b θ * z^2 ≤ 0.22 := by
  have hq' : z ≤ 49/120 := hq
  have hu := pow_le_pow_left₀ hz.le hq' 2
  constructor
  · unfold b
    linarith only [hd,mul_le_mul ht.range.2 hu (sq_nonneg z) (by norm_num)]
  · rcases ht with h|h
    · have h1 : overshoot z θ ≤ 0.023 := by
        refine max_le (by norm_num) ?_
        rw [h]
        unfold dT m clipK
        linarith only [hq',hz,sq_nonneg z,resK_min hz]
      rw [h] at h1 hd' ⊢
      unfold b m
      linarith only [h1,hd',sq_nonneg z]
    · have ht' : Outer θ := Or.inr h
      rcases le_total z 0.32 with hs|hs
      · have h1 : 2*overshoot z θ - b θ*z^2 ≤ 0.22 := by
          unfold overshoot
          rcases max_choice (0:ℝ) (z*dT z θ+1.2*clipK θ*z-resK z) with h0|h0
          · rw [h0,h]
            unfold b m
            linarith only [sq_nonneg z]
          · rw [h0]
            have h2 := turn_small hz ht'
            rw [h] at h2 ⊢
            unfold b m
            linarith only [h2, hs, sq_nonneg (z-0.32)]
        linarith only [hd',h1]
      · have h1 := hd'.trans (turn_cap hz ht')
        rw [h]
        unfold b m
        linarith only [h1,pow_le_pow_left₀ (by norm_num) hs 2]

theorem turn_lin {z θ X D : ℝ} (hz : 0 < z) (hq : z ≤ q)
    (ht : Outer θ) (hd : D ≤ 2) (hx : z * (D-1) ≤ q * X) :
    0 ≤ lin z θ X - 2*dT z θ*D + 2*c z := by
  have hm := ht.range.1
  have hb : 0 ≤ b θ := by unfold b; linarith only [hm]
  have hd2 : b θ * z^2 ≤ 2 * dT z θ * q := by
    have e : b θ * z ≤ 2 * dT z θ := by
      unfold b dT
      linarith only [mul_le_mul_of_nonneg_right hm hz.le,hz]
    linarith only [mul_le_mul_of_nonneg_right e hz.le,
      mul_le_mul_of_nonneg_left hq (dT_pos ht hz.le)]
  have h1 := mul_le_mul_of_nonneg_left hx (mul_nonneg hb hz.le)
  have h2 := mul_le_mul_of_nonneg_right hd2 (sub_nonneg.mpr hd)
  have hq' : z ≤ 49/120 := hq
  unfold q at h1 h2
  have h4 := sq_nonneg (z - 49/120)
  rcases ht with he|he
  · have h5 := mul_nonneg hb (sq_nonneg z)
    rw [he] at h1 h2 h5 ⊢
    unfold lin b dT m c
    unfold b m at h1 h5
    unfold dT b m at h2
    linarith only [h1,h2,h5,hz]
  · rw [he] at h1 h2 ⊢
    unfold lin b dT m c
    unfold b m at h1
    unfold dT b m at h2
    linarith only [h1,h2,h4,hq']

theorem turn_split {z θ D W X E U y : ℝ} (hz : 0 < z) (hq : z ≤ q)
    (ht : Outer θ) (hd : 0 ≤ D) (hd' : D ≤ 2)
    (hw : 0 ≤ W) (hx : 0 ≤ X) (hl : z*(D-1) ≤ q*X)
    (hc : Clip z θ D (W+X+E+U) y) :
    ∃ Z d₀, -Zabs z ≤ Z ∧ Z ≤ z*lin z θ X + 0.017*clipK θ ∧
      0 ≤ d₀ ∧ d₀ ≤ overshoot z θ ∧
      z*dT z θ*(W+X+E+U)^2-z*lin z θ X*(W+X+E+U)+y-resK z*(D-(W+X+E+U))^2 ≤
        z*dT z θ*(W+X)^2-z*lin z θ X*(W+X)-Z*(E+U)+d₀*(E+U)^2 := by
  have hL := turn_lin hz hq ht hd' hl
  have hD := mul_nonneg hz.le (dT_pos ht hz.le)
  have hQ := mul_nonneg hD (sq_nonneg (D-(W+X)))
  have hD' := mul_nonneg hD hd
  have hQ' : 0 ≤ W+X := add_nonneg hw hx
  have hp : 0 ≤ 0.017 * clipK θ := by unfold clipK; linarith only [ht.positive.1]
  have hh := mul_nonneg hz.le hL
  rcases hc with ⟨_,hc⟩|⟨hs,hc⟩
  · refine ⟨z * (lin z θ X - 2*dT z θ*D),0,?_,?_,le_rfl,le_max_left _ _,?_⟩
    · unfold Zabs; linarith only [hh]
    · linarith only [hp,hD']
    · linarith only [hc,hQ,
        mul_le_mul_of_nonneg_right (turn_room hz hq ht) (sq_nonneg (D-(W+X+E+U)))]
  · have hZ : -Zabs z ≤ z*lin z θ X+0.017*clipK θ := by
      unfold Zabs
      linarith only [hh,hD',hp]
    refine ⟨_,overshoot z θ,hZ,le_rfl,le_max_left _ _,le_rfl,?_⟩
    have hy : (W+X+E+U)^2 ≤ (E+U)^2 := by
      linarith only [mul_nonpos_of_nonneg_of_nonpos hQ' hs,sq_nonneg (W+X)]
    have hK : 0 ≤ resK z := by unfold resK; have hk := K_pos hz.le; positivity
    have hg : (W+X+E+U)^2 ≤ (D-(W+X+E+U))^2 := by
      linarith only [sq_nonneg D,mul_nonpos_of_nonneg_of_nonpos hd hs]
    have h1 : z*dT z θ + 1.2*clipK θ*z - resK z ≤ overshoot z θ := le_max_right _ _
    have h2 : 0 ≤ overshoot z θ := le_max_left _ _
    linarith only [hc,mul_nonneg hD (sq_nonneg (W+X)),mul_nonneg hp hQ',
      mul_le_mul_of_nonneg_left hg hK,mul_le_mul_of_nonneg_right h1 (sq_nonneg (W+X+E+U)),
      mul_le_mul_of_nonneg_left hy h2]

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow
open Fund GlobalTree BridgeLemmas

theorem turn_quadratic {z θ η d₀ : ℝ} (hz : 0 < z) (hq : z ≤ q)
    (ht : Outer θ) (hs' : η ≤ 1) (hd : 0 ≤ d₀) (hd' : d₀ ≤ overshoot z θ)
    (E U : ℝ) :
    d₀*(E+U)^2 - b θ*z^2*(E+U)*E +
        (2.25*m θ*z^2 + cl z η - K z)*E^2 - 0.28*U^2 ≤ -0.065*U^2 := by
  have h0 : 0 ≤ m θ := by linarith only [ht.range.1]
  have h1 := hd'.trans (turn_cap hz ht)
  obtain ⟨hlo,hhi⟩ := turn_cross hz hq ht hd hd'
  have hdet : (2*d₀-b θ*z^2)*E*U ≤ 0.248*E^2+0.051*U^2 := by
    rcases le_total (E*U) 0 with he|he
    · linarith only [mul_le_mul_of_nonpos_right hlo he,
        sq_nonneg (E+(0.45:ℝ)*U),sq_nonneg E,sq_nonneg U]
    · linarith only [mul_le_mul_of_nonneg_right hhi he,
        sq_nonneg (E-(0.45:ℝ)*U),sq_nonneg E,sq_nonneg U]
  have h2 : 2.25*m θ*z^2 ≤ b θ*z^2 := by
    unfold b
    linarith only [mul_nonneg h0 (sq_nonneg z)]
  have h3 : d₀+2.25*m θ*z^2 + cl z η - K z - b θ*z^2 ≤ -0.248 := by
    linarith only [h2, h1, turn_c_slack hz hs']
  linarith only [hdet,mul_le_mul_of_nonneg_right h3 (sq_nonneg E),
    mul_le_mul_of_nonneg_right h1 (sq_nonneg U)]

theorem turn_eBounds {z θ η W X Z : ℝ} (hz : 0 ≤ z) (hq : z ≤ q)
    (ht : Outer θ) (hs : 0 ≤ η) (hs' : η ≤ 1)
    (hw : 0 ≤ W) (hw' : W ≤ 1) (hx : 0 ≤ X) (hx' : X ≤ 1)
    (hlo : -Zabs z ≤ Z) (hhi : Z ≤ z*lin z θ X+0.017*clipK θ) :
    -(1/2 + Zabs z) ≤ affineE z θ W X Z + nu η - 2 * cl z η * X ∧
    affineE z θ W X Z + nu η - 2 * cl z η * X ≤ nu η + 0.016 + Zabs z := by
  obtain ⟨hm,hn⟩ := ht.range
  have h0 : 0 ≤ m θ := by linarith only [hm]
  obtain ⟨hc,_,hl⟩ := cl_bounds hz hq hs hs'
  have hc0 : 0 ≤ cl z η := by linarith only [hc]
  have hq' : z ≤ 49 / 120 := hq
  have hmz := mul_le_mul_of_nonneg_right hn hz
  have hz2 := sq_nonneg z
  have hz3 := pow_le_pow_left₀ hz hq' 2
  have hk : 0 ≤ m θ * z^2 := mul_nonneg h0 hz2
  unfold affineE b
  constructor
  · linarith only [mul_nonneg hk hw,mul_nonneg hk hx,
      mul_le_mul_of_nonneg_left hx' hc0,hmz,hl,hlo,hq']
  · have ht1 : 15.9*m θ*z^2 ≤ 2*cl z η := by
      have hA : 1/6 + z/3 ≤ cl z η := by
        unfold cl nu; linarith only [mul_nonneg hs hz]
      linarith only [hA,mul_le_mul_of_nonneg_right hn hz2,mul_le_mul_of_nonneg_right hq' hz,hz,hq']
    unfold lin b clipK at hhi
    unfold Zabs c
    linarith only [hhi,hmz,hz,
      mul_le_mul_of_nonneg_right hn hz2,hz2,mul_le_mul_of_nonneg_left hw' hk,
      mul_le_mul_of_nonneg_right ht1 hx,ht.positive.2,sq_nonneg (z-0.06)]

theorem turn_even {z η X E s : ℝ} (hz : 0 ≤ z) (hq : z ≤ q)
    (hs : 0 ≤ η) (hs' : η ≤ 1) (hx : 0 ≤ X) (hx' : X ≤ 1)
    (hn : -(1/2 + Zabs z) ≤ s + nu η - 2 * cl z η * X)
    (hp : s + nu η - 2 * cl z η * X ≤ nu η + 0.016 + Zabs z) :
    lFee z η X E - s * E ≤ (0.008 - 0.45*z^2)*X + (cl z η-K z)*E^2 := by
  have hk : 0 ≤ nu η - 0.5 + 0.016 := by unfold nu; linarith
  have hu : nu η - 0.5 + 0.016 ≤ 1.5 := by unfold nu; linarith
  have hh := real_efee (E:=E) (X:=X) hn (by linarith only [hp]) hk hu
  have hu0 : -nu η + rho0 z + (cl z η - 0.45*z^2)*X + (nu η-0.5+0.016)/2
      ≤ 0.008 - 0.45*z^2 := by
    have h : 0 ≤ cl z η - 0.45*z^2 := by
      have hq2 := pow_le_pow_left₀ hz hq 2
      unfold q at hq2
      linarith only [(cl_bounds hz hq hs hs').1,hq2]
    have h1 := mul_le_mul_of_nonneg_left hx' h
    have he : η*z ≤ η*(49/120) := mul_le_mul_of_nonneg_left hq hs
    unfold cl nu at h1 ⊢
    linarith only [h1,he,hs,rho_upper z]
  have h1 := mul_le_mul_of_nonneg_right hu0 hx
  unfold lFee
  rcases hh with h|h
  · linarith only [h,h1]
  · linarith only [h,h1,mul_nonneg hk hx]

theorem turn_az {z θ X Z : ℝ} (hz : 0 ≤ z) (ht : Outer θ) (hx : 0 ≤ X)
    (hhi : Z ≤ z*lin z θ X+0.017*clipK θ) :
    Z - Zabs z ≤ (1-X)*(0.00924+0.542*z-8/3*z^2)
        + X*(0.00924+0.542*z-1.353*z^2) := by
  unfold lin b clipK at hhi
  unfold Zabs c
  linarith only [ht.positive.2,hhi,mul_le_mul_of_nonneg_right ht.range.2 hz,
    mul_le_mul_of_nonneg_right ht.range.2 (mul_nonneg (sq_nonneg z) hx),
    hz,mul_nonneg (sq_nonneg z) hx]

theorem turn_linear_bound {z θ X Z : ℝ} (hz : 0 ≤ z) (ht : Outer θ)
    (hx : 0 ≤ X) (hx' : X ≤ 1)
    (hhi : Z ≤ z*lin z θ X+0.017*clipK θ) :
    Z - Zabs z ≤ (if z ≤ 0.23 then 0.037 else 0)*(1-X) + 0.064*X := by
  have h1 : 0.00924+0.542*z-8/3*z^2 ≤ if z ≤ 0.23 then 0.037 else 0 := by
    split
    · linarith only [sq_nonneg (z-0.102),hz,sq_nonneg z]
    next h =>
      have he : 0.23 < z := lt_of_not_ge h
      linarith only [he,mul_nonneg hz (sub_nonneg.mpr he.le)]
  have h2 : 0.00924+0.542*z-1.353*z^2 ≤ 0.064 := by
    linarith only [sq_nonneg (z-0.201),hz,sq_nonneg z]
  linarith only [turn_az hz ht hx hhi,
    mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hx'),
    mul_le_mul_of_nonneg_left h2 hx]

theorem turn_linear {z θ X Z U : ℝ} (hz : 0 ≤ z) (ht : Outer θ)
    (hx : 0 ≤ X) (hx' : X ≤ 1)
    (hlo : -Zabs z ≤ Z) (hhi : Z ≤ z*lin z θ X+0.017*clipK θ) :
    -Z*U - Zabs z*|U| - 0.065*U^2 ≤
      (if z ≤ 0.23 then 0.0053 else 0)*(1-X)+0.016*X := by
  have h1 := turn_linear_bound hz ht hx hx' hhi
  rcases le_total 0 U with he|he
  · rw [abs_of_nonneg he]
    have h : 0 ≤ (if z ≤ (0.23:ℝ) then (0.0053:ℝ) else 0) := by split <;> norm_num
    linarith only [mul_le_mul_of_nonneg_right hlo he,sq_nonneg U,hx,
      mul_nonneg h (sub_nonneg.mpr hx')]
  · rw [abs_of_nonpos he]
    have h2 : -0.064*U-0.065*U^2 ≤ 0.016 := by
      linarith only [sq_nonneg (U+64/130),sq_nonneg U]
    have h3 : -(if z ≤ 0.23 then 0.037 else 0)*U-0.065*U^2 ≤
        (if z ≤ 0.23 then 0.0053 else 0) := by
      split_ifs <;> linarith only [sq_nonneg (U+37/130),sq_nonneg U]
    linarith only [mul_le_mul_of_nonpos_right h1 he,
      mul_le_mul_of_nonneg_right h2 hx,
      mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr hx')]

theorem turn_linear_half {z X Z U : ℝ} (hz : 0 ≤ z) (hx : X ≤ 1)
    (hlo : -Zabs z ≤ Z) (hhi : Z ≤ z*lin z (1/2) X+0.017*clipK (1/2)) :
    -Z*U - Zabs z*|U| - 0.065*U^2 ≤ 0.001 := by
  have hh : Z-Zabs z ≤ 0.003 := by
    unfold lin b m clipK at hhi
    unfold Zabs c
    linarith only [hhi,hz,sq_nonneg z,mul_le_mul_of_nonneg_left hx (sq_nonneg z)]
  rcases le_total 0 U with he|he
  · rw [abs_of_nonneg he]
    linarith only [mul_le_mul_of_nonneg_right hlo he,sq_nonneg U]
  · rw [abs_of_nonpos he]
    linarith only [mul_le_mul_of_nonpos_right hh he,sq_nonneg (U+3/130)]

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow
open Fund

def tcorn (z θ W X : ℝ) :=
  z * dT z θ * (W + X)^2 - z*lin z θ X*(W+X)
    + 2.25*m θ*z^2*X^2 + 3*m θ*z*X - 0.225*W + (0.008-0.45*z^2)*X

def tx (z θ : ℝ) :=
  0.008 + (1/24-3.8*m θ)*z + (3.61*m θ-0.45)*z^2

theorem pure_x {z θ : ℝ} (hz : 0 ≤ z) (hq : z ≤ q) (ht : Outer θ) :
    tx z θ ≤ 0.008 := by
  have hq' : z ≤ 49/120 := hq
  unfold tx
  rcases ht with rfl|rfl <;> unfold m <;>
    linarith only [hz,sq_nonneg z,mul_le_mul_of_nonneg_right hq' hz]

theorem pure_top_x {z : ℝ} (hz : 0 ≤ z) (hq : z ≤ q) :
    tx z (33/20) ≤ 0.008-0.40*z := by
  have hq' : z ≤ 49/120 := hq
  unfold tx m
  linarith only [hz, mul_le_mul_of_nonneg_right hq' hz]

theorem pure_w {z θ : ℝ} (hz : 0 ≤ z) (hq : z ≤ q) (ht : Outer θ) :
    (1/8-6.8*m θ)*z + 24.48*m θ*z^2 ≤ 0.225 := by
  rw [add_comm]
  apply quad_right hz hq
  · linarith only [ht.range.1]
  · norm_num
  · unfold q
    linarith only [ht.range.1, ht.range.2]

theorem max_turn {z θ W X : ℝ} (hz : 0 ≤ z) (hq : z ≤ q)
    (ht : Outer θ) (hw : 0 ≤ W) (hw' : W ≤ 1) (hx : 0 ≤ X) (hx' : X ≤ 1) :
    tcorn z θ W X ≤ tx z θ * X := by
  have hm : 0 ≤ m θ := by linarith only [ht.range.1]
  have hW := mul_nonneg (mul_nonneg hz (dT_pos ht hz))
    (mul_nonneg hw (sub_nonneg.mpr hw'))
  have hX := mul_nonneg (show 0 ≤ z*(1/24+3.61*m θ*z) by positivity)
    (mul_nonneg hx (sub_nonneg.mpr hx'))
  have hWX := mul_le_mul_of_nonneg_left hx'
    (show 0 ≤ (z/12+12.92*m θ*z^2)*W by positivity)
  unfold tcorn tx lin b dT
  unfold dT at hW
  linarith only [hW,hX,hWX,mul_le_mul_of_nonneg_right (pure_w hz hq ht) hw]

theorem turn_corner_fee {z θ W X Z U : ℝ} (hz : 0 ≤ z) (hq : z ≤ q)
    (ht : Outer θ) (hw : 0 ≤ W) (hw' : W ≤ 1) (hx : 0 ≤ X) (hx' : X ≤ 1)
    (hlo : -Zabs z ≤ Z) (hhi : Z ≤ z*lin z θ X+0.017*clipK θ) :
    tcorn z θ W X - Z*U - Zabs z*|U| - 0.065*U^2 ≤ spare z θ := by
  have hc := max_turn hz hq ht hw hw' hx hx'
  have h := mul_le_mul_of_nonneg_right (pure_x hz hq ht) hx
  have he := turn_linear (U:=U) hz ht hx hx' hlo hhi
  rcases ht with ht|ht
  · subst θ
    rw [spare, ite_eq_left rfl]
    linarith only [hc,h,hx',turn_linear_half (U:=U) hz hx' hlo hhi]
  · subst θ
    have hd := mul_le_mul_of_nonneg_right (pure_top_x hz hq) hx
    rw [spare,ite_eq_right (by norm_num : (33:ℝ)/20 ≠ 1/2)]
    by_cases hu : z ≤ 0.23
    · rw [ite_eq_left hu] at he
      rw [ite_eq_left hu]
      split
      · linarith only [h,hc,he,hx']
      next hv =>
        linarith only [hc,he,hd,mul_nonneg (sub_nonneg.mpr (le_of_not_ge hv)) hx,hx]
    · rw [ite_eq_right hu] at he
      rw [ite_eq_right hu,ite_eq_right (by linarith : ¬ z ≤ 0.07)]
      linarith only [hc,he,hd,mul_nonneg (sub_nonneg.mpr (le_of_not_ge hu)) hx,hx]

theorem turn_real {θ : ℝ} (ht : Outer θ) : turnReal θ := by
  intro z η W X D E U y Y hz hq hs hw hw' hx hx' hd hd' hl hc ha
  have hη : 0 ≤ η ∧ η ≤ 1 := by rcases hs with h|h <;> rw [h] <;> norm_num
  obtain ⟨Z,d₀,hlo,hhi,h0,h1,h2⟩ := turn_split hz hq ht hd hd' hw hx hl hc
  obtain ⟨hn,hp⟩ := turn_eBounds hz.le hq ht hη.1 hη.2 hw hw' hx hx' hlo hhi
  have hY : Y - affineE z θ W X Z * E ≤
      (0.008 - 0.45*z^2)*X + (cl z η-K z)*E^2 := by
    rcases ha with h|⟨h1,h2,_,h3⟩
    · rw [h]
      exact turn_even hz.le hq hη.1 hη.2 hx hx' hn hp
    · rw [h1,h2,h3]
      have h : BridgeLemmas.muStar z ≤ 0.447 := by
        unfold BridgeLemmas.muStar
        split_ifs <;> norm_num
      linarith only [h]
  have hQ := turn_quadratic hz hq ht hη.2 h0 h1 E U
  have hI := turn_corner_fee (U:=U) hz.le hq ht hw hw' hx hx' hlo hhi
  unfold tcorn at hI
  unfold turnReal0
  unfold affineE at hY
  unfold lin at h2 hI ⊢
  linarith only [hY,h2,hI,hQ]

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow
open Fund GlobalTree BridgeLemmas

theorem turn_input {z η X E T fee : ℝ} (hz : 0 < z) (hi : Input z η X E T fee) (B θ : ℝ) :
    ∃ H h Y C₀, Kid z H h ∧
      (C₀ = lFee z η X E ∨
        (X = 1 ∧ E = 0 ∧ η = 0 ∧ C₀ = muStar z - 0.45*z^2 - 0.44098)) ∧
      fee - C₀ + m θ*z*(2.25*T^2 + 2.7*|T| + 10.2*|B| *|T|) ≤
        kPay z θ η B H h Y := by
  cases hi with
  | leaf he hxl hE hT hf =>
    refine ⟨0,0,0,fee,.inl ⟨le_rfl,q_pos.le,by ring⟩,.inr ⟨hxl,hE,he,hf⟩,?_⟩
    simp [kPay,hT]
  | kid he H h Y hk hT hf =>
    refine ⟨H,h,Y,lFee z η X E,hk,.inl rfl,?_⟩
    have ha : T^2 = z^2*Y^2 := by rcases hT with h|h <;> rw [h] <;> ring
    have h1 : |T| = z*|Y| := by
      rcases hT with h|h
      · rw [h, abs_mul, abs_of_pos hz]
      · rw [h, abs_neg,abs_mul,abs_of_pos hz]
    rw [hf,ha,h1]
    unfold kPay rK ell b childCost
    exact le_of_eq (by ring)

theorem turn_eq {z : ℝ} (_hz : 0 < z) (θ W X D E U y Y : ℝ) :
    let R := -z*(W+X+E+U)
    turnReal0 z θ W X D E U y Y =
      R^2/(24*z) + m θ*((1+3.4*R+1.5*z*(X+E))^2-1)
        + y - 20/9*K z*(R+z*D)^2 - 0.225*W - 0.28*U^2 - Zabs z*|U| + Y := by
  dsimp [turnReal0,resK,dT,lin,b]
  field_simp
  ring

theorem turn_joint {z θ η D W X E U B T ε fee x clip : ℝ}
    (hz : 0 < z) (ht : Outer θ) (he : ε^2 = 1)
    {H h Y C₀ : ℝ}
    (hk : fee - C₀ + m θ*z*(2.25*T^2 + 2.7*|T| + 10.2*|B| *|T|) ≤
      kPay z θ η B H h Y) :
    let R := -z*(W+X+E+U)
    vCost z θ 0 R B ε T fee x X E clip - room z x B W U R D ≤
      turnReal0 z θ W X D E U (clipK θ*clip) C₀ +
      imag0 z θ x B (2*K z-0.28) (kPay z θ η B H h Y) - C z := by
  have hm : 0 ≤ m θ := by linarith only [ht.range.1]
  obtain ⟨h1,h2⟩ := signed_bounds he B T
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hm hz.le)
  have hm0 : M z 0 x (B-x) = -templ z x + wedge x B := by
    rw [M_low,show x+(B-x)=B by ring]
    unfold wedge
    ring
  dsimp only
  rw [turn_eq hz]
  unfold vCost room imag0
  rw [hm0]
  unfold baseL ci wedge bill clipK templ
  rw [mul_comm (24:ℝ) z, ← div_div]
  linarith only [h1,h3,hk]

theorem v_turn {θ : ℝ} (ht : Outer θ) (him : turnImag θ) : LowerRow θ 0 := by
  intro z η W X D x B E U ε T fee R hz hq hw hw' hx hx' hd hd' hl h0 h1 he hr hi clip
  have hs : η = 0 ∨ η = 1 := by
    cases hi with
    | leaf h => exact .inl h
    | kid h => exact h
  obtain ⟨H,h,Y,C₀,hk,hY,hf⟩ := turn_input hz hi B θ
  have hclip : Clip z θ D (W+X+E+U) (clipK θ*clip) := by
    unfold clip
    split
    next h =>
      left
      have hg : 0 ≤ W+X+E+U := by
        rw [hr,neg_mul,neg_nonpos] at h
        exact nonneg_of_mul_nonneg_right h hz
      refine ⟨hg,le_of_eq ?_⟩
      rw [hr]
      field_simp
      ring
    next h =>
      right
      have hg : W+X+E+U ≤ 0 := by
        have h' := le_of_not_ge h
        rw [hr,neg_mul,neg_nonneg] at h'
        exact nonpos_of_mul_nonpos_right h' hz
      refine ⟨hg,le_of_eq ?_⟩
      rw [hr]
      field_simp
      ring
  have h2 := him (B:=B) (Y:=Y) hz hq hs h0 h1 hk
  have h3 := turn_real ht hz hq hs hw hw' hx hx' hd hd' hl hclip hY
  have h5 := turn_joint (W:=W) (X:=X) (E:=E) (U:=U) (D:=D) (x:=x) (clip:=clip)
    hz ht he hf
  rw [hr]
  linarith only [h2,h3,h5]

theorem lower_row {θ j : ℝ} (ht : strongTiers θ j) (him : ∀ θ, Outer θ → turnImag θ) :
    LowerRow θ j := by
  rcases ht with ⟨hu,rfl⟩|⟨hu,rfl⟩
  · exact v_turn hu (him θ hu)
  · apply v_mid <;> rcases hu with h|h <;> linarith

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow
open Fund BridgeLemmas

namespace Swing

variable {z θ η H x : ℝ}

def R (z : ℝ) := z/6+1.1013*z^2+0.29*z^3
def P (z : ℝ) := 0.2045+1.488*z
def L (z : ℝ) := 1/12+0.788*z+1.343*z^2
def fl (z : ℝ) := z/6+1.449*z^2+0.29*z^3-0.30
def p0 (z θ : ℝ) := 1/24+clipK θ/4+11.56*m θ*z

def Child (z θ η ε : ℝ) : Prop :=
  0 ≤ m θ ∧ 0 ≤ rK z θ η ∧ rK z θ η ≤ z/6+1.10*z^2+0.29*z^3 ∧
  ell θ*z^2 ≤ Zabs z ∧ 2*rK z θ η + ell θ*z^2 ≤ Zabs z + ε*z^2

theorem young {a v z w : ℝ} (h : z^2 ≤ 4*0.092*a) :
    v*z^2*|w| ≤ 0.092*z^2*v^2 + a*w^2 := by
  have he : z^2*|w|^2 = z^2*w^2 := by rw [sq_abs]
  linarith only [sq_nonneg (z*|w|-0.184*z*v),he,
    mul_le_mul_of_nonneg_right h (sq_nonneg w)]

theorem space {r : ℝ} (hz : 0 < z) (hq : z ≤ q)
    (h : r ≤ z/6+1.10*z^2+0.29*z^3) :
    z^2 ≤ 4*0.092*(5*K z*z^2-r) := by
  have he := mul_le_mul_of_nonneg_right (K_c hz) (sq_nonneg z)
  rw [show c z/(2*z)*z^2=c z*z/2 by field_simp] at he
  unfold c at he
  unfold q at hq
  linarith only [he,h,hz,mul_le_mul_of_nonneg_right hq hz.le,
    mul_le_mul_of_nonneg_right hq (sq_nonneg z)]

theorem child_cap (hz : 0 < z) (hq : z ≤ q) (hu : 0 ≤ η) (hu' : η ≤ 1)
    (ht : θ = 1/2 ∨ θ = 33/20) :
    Child z θ η (if θ = 1/2 then 0 else 0.118) := by
  have hq' : z ≤ 49/120 := hq
  have hn : 0 ≤ nu η := by unfold nu; linarith only [hu]
  have hv : nu η ≤ 1.65 := by unfold nu; linarith only [hu']
  have h3 := mul_le_mul_of_nonneg_right hq' (sq_nonneg z)
  have hs := mul_le_mul_of_nonneg_right hv (sq_nonneg z)
  unfold Child rK cl Zabs c ell m
  rcases ht with rfl|rfl <;> norm_num <;> refine ⟨by positivity, ?_, ?_, ?_⟩
  all_goals linarith only [hs,h3,pow_nonneg hz.le 3,hz,sq_nonneg z]

theorem child_pay {ε : ℝ} (hz : 0 < z) (hq : z ≤ q) (hc : Child z θ η ε)
    (h0 : 0 ≤ H) (h1 : H ≤ 1) (B Y x : ℝ) :
    kPay z θ η B H x Y ≤ rK z θ η * H^2 + ell θ*z^2*H - 0.30*x +
      Zabs z*|x-H| + b θ*z^2*H*|B| + 0.092*z^2*(ε*H+b θ*|B|)^2 := by
  obtain ⟨hm,hr,hr',ha,hb⟩ := hc
  have hn : 0 ≤ (ell θ + b θ * |B|) * z^2 := by unfold ell b; positivity
  have hz0 : 0 ≤ Zabs z := by unfold Zabs; have hc := c_pos hz.le; positivity
  have hy : |Y| ≤ H + |Y-H| := by
    simpa only [show H+(Y-H) = Y by ring, abs_of_nonneg h0] using abs_add_le H (Y-H)
  have he := abs_sub_le Y x H
  have hv : 2*rK z θ η * H + ell θ*z^2 ≤ Zabs z + ε*H*z^2 := by
    linarith only [mul_le_mul_of_nonneg_right hb h0, mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr h1)]
  have ht := young (v:=ε*H+b θ*|B|) (w:=Y-H) (space hz hq hr')
  unfold kPay
  linarith only [ht, mul_le_mul_of_nonneg_left he hz0, mul_le_mul_of_nonneg_left hy hn,
    mul_le_mul_of_nonneg_right hv (abs_nonneg (Y-H)),
    mul_le_mul_of_nonneg_left (le_abs_self (Y-H)) (mul_nonneg hr h0)]

end Swing
end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow.Swing
open Fund BridgeLemmas

variable {z η H x : ℝ}

theorem template {v : ℝ} (hz : 0 ≤ z) (hq : z ≤ q)
    (_hv : 0 ≤ v) (hv' : v ≤ 0.3475*z^2) (hx : Kid z H x) :
    R z*H^2 + v*H - 0.30*x + Zabs z*|x-H| ≤ max 0 (R z+v-0.30) := by
  obtain ⟨hH,hH'⟩ := kid_range hx
  have hq0 : 0 ≤ 1-z/q := sub_nonneg.mpr ((div_le_one q_pos).mpr hq)
  have hR : 0 ≤ R z := by unfold R; positivity
  rcases hx with ⟨_,hh,rfl⟩|⟨hh,_,rfl⟩
  · have hne : H*z/q-H ≤ 0 := by
      rw [sub_nonpos,div_le_iff₀ q_pos]
      exact mul_le_mul_of_nonneg_left hq hH
    rw [abs_of_nonpos hne]
    have hk : R z*q+v-0.30*z/q+Zabs z*(1-z/q) ≤ 0 := by
      unfold R Zabs c q
      linarith only [hv',hz,sq_nonneg z,pow_nonneg hz 3,
        mul_nonneg hz (sq_nonneg (z-2.648/(2*6.41)))]
    apply le_trans _ (le_max_left _ _)
    unfold q at hk ⊢
    have h0 := mul_le_mul_of_nonneg_left hh (mul_nonneg hR hH)
    unfold q at h0
    linarith only [h0,mul_nonpos_of_nonneg_of_nonpos hH hk]
  · have hnn := mul_nonneg (sub_nonneg.mpr hH') hq0
    rw [abs_of_nonneg (by linarith only [hnn] : 0 ≤ H+(1-H)*(1-z/q)-H)]
    have h₀ : 0.034 ≤ 0.19*H := by unfold q at hh; linarith only [hh]
    have hl := mul_le_mul_of_nonneg_right h₀ (sub_nonneg.mpr hH')
    have ht := mul_le_mul_of_nonneg_right (zabs_top hz hq) (sub_nonneg.mpr hH')
    have ht' : v ≤ 0.11 := by
      unfold q at hq
      linarith only [hv',pow_le_pow_left₀ hz hq 2]
    have he : R z*H + 0.19*(1-H)+v-0.30 ≤ max 0 (R z+v-0.30) := by
      have hn := le_max_left (0:ℝ) (R z+v-0.30)
      have hp := le_max_right (0:ℝ) (R z+v-0.30)
      linarith only [mul_le_mul_of_nonneg_right hp hH,
        mul_le_mul_of_nonneg_right ht' (sub_nonneg.mpr hH'),
        mul_nonneg hn (sub_nonneg.mpr hH')]
    linarith only [hl,ht,mul_le_mul_of_nonneg_left he hH,
      mul_le_mul_of_nonneg_right hH' (le_max_left (0:ℝ) (R z+v-0.30))]

theorem lowCap (hz : 0 < z) (hq : z ≤ q) (hs : η = 0 ∨ η = 1)
    (hk : Kid z H x) (B Y : ℝ) :
    p0 z (1/2) * B^2 + baseL z (1/2)*|B| + kPay z (1/2) η B H x Y ≤
    0.271 * B^2 + 0.248 * |B| := by
  have hη : 0 ≤ η := by rcases hs with rfl|rfl <;> norm_num
  have hη' : η ≤ 1 := by rcases hs with rfl|rfl <;> norm_num
  obtain ⟨h0,h1⟩ := kid_range hk
  have hc := child_cap hz hq hη hη' (Or.inl (rfl : (1:ℝ)/2 = 1/2))
  rw [ite_eq_left rfl] at hc
  have h := child_pay hz hq hc h0 h1 B Y x
  have hs' : rK z (1/2) η ≤ R z := by unfold R; linarith only [hc.2.2.1,sq_nonneg z]
  have ht := template hz.le hq (v:=0.1053*z^2) (by positivity)
    (by linarith only [sq_nonneg z]) hk
  have hq' : z ≤ 49/120 := hq
  have hq2 := pow_le_pow_left₀ hz.le hq' 2
  have h₀ : R z+0.1053*z^2-0.30 ≤ 0 := by
    unfold R
    linarith only [hq',hq2,pow_le_pow_left₀ hz.le hq' 3]
  rw [max_eq_left h₀] at ht
  have hc1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg z) (abs_nonneg B))
  have hb : z^2*|B|^2 = z^2*B^2 := by rw [sq_abs]
  unfold ell b m at h
  unfold p0 baseL clipK m
  linarith only [ht,h,hb,hc1,mul_le_mul_of_nonneg_right hs' (sq_nonneg H),
    sq_nonneg B,abs_nonneg B,mul_le_mul_of_nonneg_right hq2 (sq_nonneg B),
    mul_le_mul_of_nonneg_right hq2 (abs_nonneg B),mul_le_mul_of_nonneg_right hq' (sq_nonneg B),
    mul_le_mul_of_nonneg_right hq' (abs_nonneg B)]

theorem highCap (hz : 0 < z) (hq : z ≤ q) (hs : η = 0 ∨ η = 1)
    (hk : Kid z H x) (B Y : ℝ) :
    p0 z (33/20)*B^2+baseL z (33/20)*|B|+kPay z (33/20) η B H x Y ≤
    P z*B^2 + L z*|B| + max 0 (fl z) := by
  have hη : 0 ≤ η := by rcases hs with rfl|rfl <;> norm_num
  have hη' : η ≤ 1 := by rcases hs with rfl|rfl <;> norm_num
  obtain ⟨h0,h1⟩ := kid_range hk
  have hc := child_cap hz hq hη hη' (Or.inr (rfl : (33:ℝ)/20 = 33/20))
  rw [ite_eq_right (by norm_num : (33:ℝ)/20 ≠ 1/2)] at hc
  have h := child_pay hz hq hc h0 h1 B Y x
  have hs' : rK z (33/20) η + 0.092*0.118^2*z^2 ≤ R z := by
    unfold R; linarith only [hc.2.2.1,sq_nonneg z]
  have ht := template hz.le hq (v:=0.34749*z^2) (by positivity)
    (by linarith only [sq_nonneg z]) hk
  have ht' : max 0 (R z+0.34749*z^2-0.30) ≤ max 0 (fl z) := by
    apply max_le_max le_rfl
    unfold R fl
    linarith only [sq_nonneg z]
  have hq' : z ≤ 49/120 := hq
  have hq2 := pow_le_pow_left₀ hz.le hq' 2
  have hc1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg z) (abs_nonneg B))
  have hb : z^2*|B|^2 = z^2*B^2 := by rw [sq_abs]
  unfold ell b m at h
  unfold p0 baseL clipK m P L
  linarith only [ht,ht',h,hb,hc1,mul_le_mul_of_nonneg_right hs' (sq_nonneg H),
    sq_nonneg B,mul_nonneg hz.le (sq_nonneg B),mul_nonneg hz.le (abs_nonneg B),
    mul_nonneg (sq_nonneg z) (abs_nonneg B),mul_le_mul_of_nonneg_right hq2 (sq_nonneg B)]

end Arbor.LowRow.Swing
end
end

section
noncomputable section
namespace Arbor.LowRow.Swing
open Fund BridgeLemmas

variable {z θ x B η : ℝ}

def bal (z θ x B p l κ : ℝ) :=
  p*B^2+l*|B|-θ*B+bill z θ x-κ*(B-x)^2-wedge x B

theorem balance {p l κ M : ℝ} (hx : 0 ≤ x) (_hM : 0 ≤ M) (hk : 0 ≤ κ) (hp : p ≤ κ)
    (hl : -2 ≤ 2*p*x+l-θ) (hu : 2*p*x+l-θ ≤ 0.5)
    (h1 : (p*x+l-θ)*x + bill z θ x ≤ M)
    (h2 : (l-θ)*x/2 - 0.25*x + bill z θ x ≤ M)
    (h3 : ∀ y : ℝ, 0 ≤ y → (p-κ)*y^2+(l+θ-2)*y ≤ M)
    (h4 : bill z θ x ≤ 1.25*x) (B : ℝ) :
    bal z θ x B p l κ ≤ M := by
  unfold bal wedge
  rcases le_total B 0 with hb|hb
  · rw [abs_of_nonpos hb,abs_of_nonpos (sub_nonpos.mpr (hb.trans hx))]
    linarith only [h4,h3 (-B) (neg_nonneg.mpr hb),le_max_right (0:ℝ) (x/2-B),
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hk hx) hb,mul_nonneg hk (sq_nonneg x)]
  rw [abs_of_nonneg hb]
  have hsq := mul_le_mul_of_nonneg_right hp (sq_nonneg (B-x))
  have hn := le_max_left (0:ℝ) (x/2-B)
  rcases le_total x B with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [h1,hn,hsq,mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr h)]
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  rcases le_total 0 (2*p*x+l-θ+0.5) with hc|hc
  · linarith only [h1,hn,hsq,mul_nonneg hc (sub_nonneg.mpr h)]
  have h5 := mul_nonpos_of_nonpos_of_nonneg hc
    (sub_nonneg.mpr (le_max_right (0:ℝ) (x/2-B)))
  have h6 := mul_nonneg (by linarith only [hl] : 0 ≤ 2*p*x+l-θ+2) hn
  linarith only [h2,h5,h6,hsq]

theorem low_bal (hz : 0 < z) (hq : z ≤ q) (hx : 0 ≤ x) (hxz : x ≤ z) (B : ℝ) :
    bal z (1/2) x B 0.271 0.248 (2*K z-0.28) ≤ 0.1 := by
  have hq' : x ≤ 49/120 := hxz.trans hq
  have hk := K_lower hz
  have h : 0.271 ≤ 2*K z-0.28 := by linarith only [hk]
  refine balance hx (by norm_num) (by linarith only [h]) h (by linarith only [hx])
    (by linarith only [hq']) ?_ ?_ ?_ ?_ _
  · unfold bill
    have he : 0.271*x+0.248-1/2+0.30*(1/2)+rho0 z ≤ 0.232 := by
      linarith only [hxz,rho_upper z,hx]
    linarith only [mul_le_mul_of_nonneg_right he hx,hq',mul_nonneg (sq_nonneg z) (sq_nonneg x)]
  · unfold bill
    linarith only [mul_le_mul_of_nonneg_right (rho_top z) hx,hq',mul_nonneg
      (sq_nonneg z) (sq_nonneg x)]
  · intro y hy
    linarith only [hy,mul_le_mul_of_nonneg_right h (sq_nonneg y)]
  · unfold bill
    linarith only [hx,mul_le_mul_of_nonneg_right (rho_top z) hx,mul_nonneg
      (sq_nonneg z) (sq_nonneg x)]

theorem high_basic (hz : 0 < z) (hq : z ≤ q) :
    0 ≤ P z ∧ P z ≤ 0.813 ∧ 0 ≤ L z ∧ L z ≤ 0.630 ∧ P z-0.45*z^2 ≤ 0.738 := by
  have hq' : z ≤ 49/120 := hq
  unfold P L
  refine ⟨by positivity,by linarith only [hq'],by positivity,?_,?_⟩
  · linarith only [hq',pow_le_pow_left₀ hz.le hq' 2]
  linarith only [hq',sq_nonneg (z-49/120)]

theorem high_bal (hz : 0 < z) (hq : z ≤ q) (hx : 0 ≤ x) (hxz : x ≤ z)
    {M : ℝ} (hM : 0 ≤ M)
    (h3 : ∀ y : ℝ, 0 ≤ y → (P z-(2*K z-0.28))*y^2+(L z-0.35)*y ≤ M) (B : ℝ) :
    bal z (33/20) x B (P z) (L z) (2*K z-0.28) ≤ M := by
  obtain ⟨hp,hp',hl,hl',h⟩ := high_basic hz hq
  have hq' : x ≤ 49/120 := hxz.trans hq
  have hk := K_lower hz
  refine balance hx hM (by linarith only [hk]) (by linarith only [hk,hp']) ?_ ?_ ?_ ?_ ?_ ?_ _
  · linarith only [mul_nonneg hp hx,hl]
  · linarith only [mul_le_mul_of_nonneg_right hp' hx,hq',hl']
  · unfold bill
    have he : (P z-0.45*z^2)*x+L z-1.155+rho0 z ≤ 0 := by
      linarith only [mul_le_mul_of_nonneg_right h hx,hxz,rho_upper z,hl',hq']
    linarith only [mul_nonpos_of_nonpos_of_nonneg he hx,hM]
  · unfold bill
    linarith only [mul_le_mul_of_nonneg_right (rho_top z) hx,mul_le_mul_of_nonneg_right hl' hx,
      mul_nonneg (sq_nonneg z) (sq_nonneg x),hx,hM]
  · intro y hy
    linarith only [h3 y hy]
  · unfold bill
    linarith only [hx,mul_le_mul_of_nonneg_right (rho_top z) hx,
      mul_nonneg (sq_nonneg z) (sq_nonneg x)]

theorem lowImag : turnImag (1/2) := by
  intro z η x B H h Y hz hq hs hx hxz hk
  have hc := lowCap hz hq hs hk B Y
  have he := low_bal hz hq hx hxz B
  have hq' : z ≤ 49/120 := hq
  unfold bal at he
  rw [spare,ite_eq_left rfl]
  unfold imag0 ci
  unfold p0 at hc
  unfold m at hc ⊢
  linarith only [he,hc,C_lower hz.le,hq']

end Arbor.LowRow.Swing
end
end

section
noncomputable section
namespace Arbor.LowRow
open Fund BridgeLemmas

namespace Swing

variable {z : ℝ}

theorem small (hz : 0 < z) (hq : z ≤ 0.28) :
    ci z (33/20) + spare z (33/20) + max 0 (fl z)+0.001 ≤ C z ∧
    ∀ y : ℝ, 0 ≤ y → (P z - (2*K z-0.28))*y^2+(L z-0.35)*y ≤ 0.001 := by
  have h2 := pow_le_pow_left₀ hz.le hq 2
  have hf : fl z ≤ 0 := by unfold fl; linarith only [hq,h2,pow_le_pow_left₀ hz.le hq 3]
  constructor
  · rw [max_eq_left hf,spare,ite_eq_right (by norm_num : (33:ℝ)/20 ≠ 1/2)]
    unfold ci m
    split_ifs <;> linarith [C_lower hz.le]
  · intro y hy
    have hd : P z-(2*K z-0.28) ≤ -0.95 := by unfold P; linarith only [K_lower hz,hq]
    have hl : L z-0.35 ≤ 0.06 := by unfold L; linarith only [hq,h2]
    linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg y),
      mul_le_mul_of_nonneg_right hl hy,sq_nonneg (0.95*y-0.03)]

def secant (z : ℝ) := 0.060+1.713*(z-0.28)

theorem big (hz : 0.28 ≤ z) (hq : z ≤ q) :
    ci z (33/20) + spare z (33/20) + max 0 (fl z)+0.0126 ≤ C z ∧
    ∀ y : ℝ, 0 ≤ y → (P z - (2*K z-0.28))*y^2+(L z-0.35)*y ≤ 0.0126 := by
  have hz0 : 0 ≤ z := by linarith only [hz]
  unfold q at hq
  have ht := mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hq)
  have hf : max 0 (fl z) ≤ 0.2295*(z-0.28) := by
    apply max_le (by linarith only [hz])
    unfold fl
    linarith only [ht,hq,hz,mul_le_mul_of_nonneg_right hq (sq_nonneg z)]
  constructor
  · rw [spare,ite_eq_right (by norm_num : (33:ℝ)/20 ≠ 1/2),
      ite_eq_right (by linarith : ¬z ≤ 0.07),ite_eq_right (by linarith : ¬z ≤ 0.23)]
    unfold ci m
    linarith only [hf,c_line hz0,hq,hz]
  intro y hy
  have hk : 1/6+5/6*z+625/126*z^2 ≤ K z := by
    apply le_trans _ (K_kr z)
    unfold kr
    split <;> linarith
  have hl : L z-0.35 ≤ secant z := by
    unfold L secant
    linarith only [ht,hz,hq]
  have hs : secant z ^ 2 ≤ 4*0.0126*(2*K z-0.28-P z) := by
    unfold secant P
    linarith only [ht,hz,hq,hk]
  linarith only [mul_le_mul_of_nonneg_right hl hy,
    mul_le_mul_of_nonneg_right hs (sq_nonneg y),sq_nonneg (secant z*y-2*0.0126)]

theorem highImag : turnImag (33/20) := by
  intro z η x B H h Y hz hq hs hx hxz hk
  have hc := highCap hz hq hs hk B Y
  have hm : ∃ M : ℝ, 0 ≤ M ∧ ci z (33/20) + spare z (33/20) + max 0 (fl z)+M ≤ C z ∧
      ∀ y : ℝ, 0 ≤ y → (P z - (2*K z-0.28))*y^2+(L z-0.35)*y ≤ M := by
    rcases le_total z 0.28 with h|h
    · exact ⟨0.001,by norm_num,small hz h⟩
    exact ⟨0.0126,by norm_num,big h hq⟩
  obtain ⟨M,hM,hm,he⟩ := hm
  have hp := high_bal hz hq hx hxz hM he B
  unfold bal at hp
  unfold p0 at hc
  unfold imag0
  linarith only [hm,hp,hc]

end Swing

theorem turn_imag_half : turnImag (1/2) := Swing.lowImag
theorem turn_imag_high : turnImag (33/20) := Swing.highImag

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow
open Fund GlobalTree BridgeLemmas

def urD (z : ℝ) : ℝ := 1/24 + 1.55*z

def urL (z D : ℝ) : ℝ := z * (2.20-2*urD z * D)

def urGap (z : ℝ) : ℝ := z * (2.20 - 2*c z)

theorem ur_gap {z : ℝ} (hz : 0 ≤ z) (hq : z ≤ q) :
    0 ≤ urGap z ∧ urGap z ≤ 0.327 := by
  have hq' : z ≤ 49/120 := hq
  unfold urGap c
  exact ⟨mul_nonneg hz (by linarith only [hq']), by linarith only [sq_nonneg (z - 7/20)]⟩

theorem ur_bounds {z D : ℝ} (hz : 0 ≤ z) (hq : z ≤ q)
    (hd : 0 ≤ D) (hd' : D ≤ 2) :
    -Zabs z ≤ urL z D ∧ urL z D ≤ Zabs z + urGap z := by
  have h0 : 0 ≤ urD z := by unfold urD; positivity
  have hq' : z ≤ 49/120 := hq
  have h1 : 4 * urD z ≤ 2.20 + 2*c z := by
    unfold urD c
    linarith only [hq']
  have hh : -(2*c z) ≤ 2.20 - 2 * urD z * D := by
    linarith only [h1,mul_le_mul_of_nonneg_left hd' h0]
  unfold urL Zabs urGap
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hh hz]
  · linarith only [mul_nonneg hz (mul_nonneg h0 hd)]

theorem ur_k {z : ℝ} (hz : 0 < z) (hq : z ≤ q) :
    urD z / z ≤ (20/9)*K z := by
  have h := mul_le_mul_of_nonneg_right (K_left z) hz.le
  have he : (2/3+1/(12*z))*z=2/3*z+1/12 := by field_simp
  rw [he] at h
  rw [div_le_iff₀ hz]
  have hq' : z ≤ 49/120 := hq
  unfold urD
  linarith only [h,hq']

theorem ur_price {z η X E D : ℝ} (hz : 0 < z) (hq : z ≤ q)
    (hs : 0 ≤ η) (hs' : η ≤ 1) (hx : 0 ≤ X) (hx' : X ≤ 1)
    (hd : 0 ≤ D) (hd' : D ≤ 2) :
    lFee z η X E - urL z D * E ≤ urGap z * X / 2 := by
  obtain ⟨h0,h1,h2⟩ := cl_bounds hz.le hq hs hs'
  obtain ⟨hg,hg'⟩ := ur_gap hz.le hq
  obtain ⟨hl,hl'⟩ := ur_bounds hz.le hq hd hd'
  have h3 : 0 ≤ cl z η := by linarith only [h0]
  have h4 : 0 ≤ nu η - 0.5 + urGap z := by unfold nu; linarith only [hg,hs]
  have h5 : nu η - 0.5 + urGap z ≤ 1.5 := by unfold nu; linarith only [hg',hs']
  have h6 : -(1/2 + Zabs z) ≤ urL z D + nu η - 2*cl z η*X := by
    linarith only [hl,h2,mul_le_mul_of_nonneg_left hx' h3]
  have h7 : urL z D + nu η - 2 * cl z η * X ≤ 1/2 + Zabs z + (nu η - 0.5 + urGap z) := by
    linarith only [hl',mul_nonneg h3 hx]
  have h8 := real_efee (E := E) (X := X) h6 h7 h4 h5
  have h9 : -nu η + rho0 z + (cl z η - 0.45*z^2)*X + (nu η - 0.5)/2 ≤ 0 := by
    have hc : 0 ≤ cl z η - 0.45*z^2 := by
      have hz2 := pow_le_pow_left₀ hz.le (show z ≤ 49/120 by exact hq) 2
      linarith only [hz2,h0]
    have ht := mul_le_mul_of_nonneg_left hx' hc
    have ha := mul_le_mul_of_nonneg_left (show z ≤ 49/120 by exact hq) hs
    unfold cl nu at ht ⊢
    linarith only [ht,ha,hs,rho_upper z,sq_nonneg z]
  have h10 : cl z η ≤ K z := by linarith only [h1,K_lower hz]
  have h11 := mul_nonpos_of_nonpos_of_nonneg h9 hx
  have h12 := mul_le_mul_of_nonneg_right h10 (sq_nonneg E)
  unfold lFee
  rcases h8 with h|h
  · linarith only [h,h11,h12]
  · linarith only [h,h11,h12,mul_nonneg h4 hx]

theorem ur_u {z D U : ℝ} (hz : 0 ≤ z) (hq : z ≤ q) (hd : 0 ≤ D) (hd' : D ≤ 2) :
    -urL z D * U ≤ 0.28 * U^2 + Zabs z * |U| + 0.096 := by
  obtain ⟨hl,hh⟩ := ur_bounds hz hq hd hd'
  have hg := (ur_gap hz hq).2
  rcases le_total 0 U with h|h
  · rw [abs_of_nonneg h]
    linarith only [mul_le_mul_of_nonneg_right hl h,sq_nonneg U]
  · rw [abs_of_nonpos h]
    have h1 : urL z D ≤ Zabs z + 0.327 := by linarith only [hh,hg]
    linarith only [mul_le_mul_of_nonpos_right h1 h,sq_nonneg (U+327/560)]

theorem ur_x {z Q X : ℝ} (hz : 0 ≤ z) (hq : z ≤ q) (h0 : 0 ≤ X) (h1 : X ≤ Q) (h2 : Q ≤ 2) :
    z * urD z * Q^2 - 2.20*z*Q + urGap z * X / 2 ≤ 0 := by
  have hd : 0 ≤ urD z := by unfold urD; positivity
  have hq' : z ≤ 49/120 := hq
  have hs : 2*urD z - 2.20 + (2.20-2*c z)/2 ≤ 0 := by
    unfold urD c
    linarith only [hq']
  have hu := mul_le_mul_of_nonneg_left h1 (ur_gap hz hq).1
  have ht := mul_nonpos_of_nonpos_of_nonneg hs (mul_nonneg hz (h0.trans h1))
  have hq2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg hz hd) (h0.trans h1))
  unfold urGap at hu ⊢
  linarith only [hu,ht,hq2]

theorem ur_step {z W X D E U R j : ℝ}
    (hz : 0 < z) (hq : z ≤ q) (hw : 0 ≤ W) (hw' : W ≤ 1) (hx : 0 ≤ X) (hx' : X ≤ 1)
    (hd : 0 ≤ D) (hd' : D ≤ 2) (hj : j ≤ 0.45) (hr : R = -z*(W+X+E+U)) :
    R^2/z/24 + 1.10*(1+R)^2 + j*R^2 ≤
      1.10 + (20/9) * K z * (R+z*D)^2 + 0.225 * W + 0.28 * U^2 + Zabs z * |U| +
      0.096 - urL z D * E - urGap z * X / 2 := by
  have h1 : R^2/z/24 + 1.10*(1+R)^2 + 0.45*R^2 =
      1.10 + 2.20*R + urD z / z * R^2 := by
    unfold urD
    field_simp
    ring
  have h2 : urD z / z * R^2 - urD z / z * (R+z*D)^2 =
      -2*urD z*D*R - z*urD z*D^2 := by
    field_simp
    ring
  have h3 : 2.20*R-2*urD z*D*R-z*urD z*D^2 =
      z*urD z*(W+X)^2 - 2.20*z*(W+X) -
      z*urD z*(D-(W+X))^2 - urL z D * E - urL z D * U := by
    rw [hr]
    unfold urL
    ring
  have h4 : 0 ≤ z*urD z*(D-(W+X))^2 := by unfold urD; positivity
  have h5 := ur_x (Q := W+X) hz.le hq hx (by linarith) (by linarith)
  have h6 := ur_u (U := U) hz.le hq hd hd'
  linarith only [h1,h2,h3,h4,h5,h6,hw,mul_le_mul_of_nonneg_right hj (sq_nonneg R),
    mul_le_mul_of_nonneg_right (ur_k hz hq) (sq_nonneg (R+z*D))]

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow
open Fund

def ukRate (z : ℝ) : ℝ := 1/4 + 67/30*z

def ukGain (z : ℝ) : ℝ := 0.966 - 7/15*z

theorem uk_loss {z : ℝ} (hz : 0 ≤ z) (hq : z ≤ q) (d : ℝ) :
    z*(ukGain z*d - ukRate z*d^2) ≤ 0.058 := by
  have hq' : z ≤ 49/120 := hq
  have hb : ukGain z ^ 2 ≤ 0.966^2-0.81*z := by
    unfold ukGain
    linarith only [mul_le_mul_of_nonneg_left hq' hz,hz]
  have hh : z * ukGain z ^ 2 ≤ 4*ukRate z*0.058 := by
    unfold ukRate
    linarith only [mul_le_mul_of_nonneg_left hb hz, sq_nonneg (z-0.257),hz]
  have hp : 0 < 4 * ukRate z := by unfold ukRate; positivity
  apply le_of_mul_le_mul_left _ hp
  linarith only [hh,mul_nonneg hz (sq_nonneg (2*ukRate z*d-ukGain z))]

theorem uk_rate_le {z η : ℝ} (hz : 0 < z) (hs : η ≤ 1) :
    cl z η + ukRate z ≤ 5*K z*z := by
  have h := mul_le_mul_of_nonneg_right (K_left z) hz.le
  rw [show (2/3+1/(12*z))*z=2/3*z+1/12 by field_simp] at h
  unfold ukRate cl nu
  linarith only [h,mul_le_mul_of_nonneg_right hs hz.le]

theorem uk_gain_le {z η τ H : ℝ} (hz : 0 ≤ z) (hq : z ≤ q) (hs : 0 ≤ η)
    (hs' : η ≤ 1) (ht : τ ≤ 0.966) (hh : H ≤ 1) :
    2 * cl z η * H + τ - 2*c z ≤ ukGain z := by
  have hcl : 0 ≤ cl z η := by linarith only [(cl_bounds hz hq hs hs').1]
  have h := mul_le_mul_of_nonneg_left hh hcl
  unfold ukGain c cl nu
  unfold cl nu at h
  linarith only [ht,h,mul_le_mul_of_nonneg_right hs' hz]

def ukBase (z H x τ : ℝ) : ℝ :=
  0.616*z*H^2 + τ*z*H - 0.30*x + Zabs z*|H-x|

theorem uk_reduce {z η τ H x : ℝ} (Y : ℝ) (hz : 0 < z) (hq : z ≤ q) (hs : 0 ≤ η)
    (hs' : η ≤ 1) (ht0 : 0 ≤ τ) (ht : τ ≤ 0.966) (hk : Kid z H x) :
    childCost z η H x Y + τ * z * |Y| ≤ ukBase z H x τ + 0.058 := by
  obtain ⟨hh,hh'⟩ := kid_range hk
  have hcl := (cl_bounds hz.le hq hs hs').2.1
  have hc : 0 ≤ cl z η := by linarith only [(cl_bounds hz.le hq hs hs').1]
  have hZ : 0 ≤ Zabs z := by have := c_pos hz.le; unfold Zabs; positivity
  have h1 : Y^2 ≤ (H+|Y-H|)^2 := by
    have hu : |Y| ≤ H+|Y-H| := by
      simpa only [add_sub_cancel,add_sub_cancel_right,abs_of_nonneg hh] using abs_add_le H (Y-H)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg Y) hu 2
  have h2 : |Y| ≤ H+|Y-H| := by
    have h := abs_add_le H (Y-H)
    rwa [add_sub_cancel,abs_of_nonneg hh] at h
  have h3 := abs_sub_le Y x H
  rw [abs_sub_comm x H] at h3
  have h4 := mul_le_mul_of_nonneg_right (uk_rate_le hz hs') (mul_nonneg hz.le (sq_nonneg (Y-H)))
  have h5 := mul_le_mul_of_nonneg_right (uk_gain_le hz.le hq hs hs' ht hh')
    (mul_nonneg hz.le (abs_nonneg (Y-H)))
  have h6 := uk_loss hz.le hq |Y-H|
  rw [sq_abs] at h6
  have h7 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hc hz.le)
  have hsqa : (H+|Y-H|)^2 = H^2 + 2*H*|Y-H| + (Y-H)^2 := by rw [add_sq,sq_abs]
  rw [hsqa] at h7
  have h8 := mul_le_mul_of_nonneg_right hcl (mul_nonneg hz.le (sq_nonneg H))
  unfold childCost ukBase
  have h9 := mul_le_mul_of_nonneg_left h3 hZ
  unfold Zabs at h9 ⊢
  linarith only [h4,h5,h6,h7,h8,h9,mul_le_mul_of_nonneg_left h2 (mul_nonneg ht0 hz.le)]

theorem uk_small {z H x τ : ℝ} (hz : 0 ≤ z) (hq : z ≤ q)
    (h : 0 ≤ H) (h' : H ≤ q) (hx : x = H*z/q) :
    ukBase z H x τ ≤ z*H*(0.616*q + τ - 0.30/q + 0.47) := by
  have hc : 2*c z*(1-z/q) ≤ 0.47 := by
    unfold c q
    linarith only [sq_nonneg (z-17/120)]
  have h0 : 0 ≤ H*z := mul_nonneg h hz
  have h1 := mul_le_mul_of_nonneg_left h' h0
  have h2 := mul_le_mul_of_nonneg_left hc h0
  have h3 : H*z/q ≤ H := (div_le_iff₀ q_pos).mpr (mul_le_mul_of_nonneg_left hq h)
  unfold ukBase Zabs
  rw [hx,abs_of_nonneg (sub_nonneg.mpr h3)]
  unfold q at h1 h2 ⊢
  linarith only [h1,h2]

theorem uk_large {z H x τ : ℝ} (hz : 0 ≤ z) (hq : z ≤ q)
    (h : 0 ≤ H) (h' : H ≤ 1) (hx : x = H+(1-H)*(1-z/q)) :
    ukBase z H x τ ≤ (0.616*z + τ*z - 0.30)*H + 0.034*(1-H) := by
  have hv := sub_nonneg.mpr h'
  have hj := sub_nonneg.mpr ((div_le_one q_pos).mpr hq)
  have hr : H - x ≤ 0 := by linarith only [hx,mul_nonneg hv hj]
  unfold ukBase
  rw [abs_of_nonpos hr,hx]
  linarith only [mul_le_mul_of_nonneg_right (zabs_top hz hq) hv,
    mul_nonneg hz (mul_nonneg h hv)]

theorem uk_high {z η H x : ℝ} (Y : ℝ) (hz : 0 < z) (hq : z ≤ q) (hs : 0 ≤ η)
    (hs' : η ≤ 1) (hk : Kid z H x) :
    childCost z η H x Y + 0.966*z*|Y| ≤ C z + 0.155 := by
  apply le_trans (uk_reduce Y hz hq hs hs' (by norm_num) le_rfl hk)
  obtain ⟨hh,hh'⟩ := kid_range hk
  rcases hk with ⟨h,h',hx⟩|⟨_,h',hx⟩
  · have hu := mul_le_mul hq h' h q_pos.le
    have h1 := uk_small (τ := 0.966) hz.le hq h h' hx
    unfold q at hu h1
    linarith only [hu,h1,C_lower hz.le]
  · have hu := uk_large (τ := 0.966) hz.le hq hh h' hx
    have hb : 0.616*z + 0.966*z - 0.30 ≤ C z + 0.097 := by
      unfold q at hq
      linarith only [c_line hz.le,hq]
    linarith only [hu,mul_le_mul_of_nonneg_right hb hh,
      mul_le_mul_of_nonneg_right (C_lower hz.le) (sub_nonneg.mpr hh'),hh']

theorem uk_low {z η H x : ℝ} (Y : ℝ) (hz : 0 < z) (hq : z ≤ q) (hs : 0 ≤ η)
    (hs' : η ≤ 1) (hk : Kid z H x) :
    childCost z η H x Y + 0.194*z*|Y| ≤ 0.16 := by
  apply le_trans (uk_reduce Y hz hq hs hs' (by norm_num) (by norm_num) hk)
  obtain ⟨hh,hh'⟩ := kid_range hk
  rcases hk with ⟨h,h',hx⟩|⟨_,h',hx⟩
  · have hu := mul_le_mul hq h' h q_pos.le
    have h1 := uk_small (τ := 0.194) hz.le hq h h' hx
    unfold q at hu h1
    linarith only [hu,h1]
  · have hu := uk_large (τ := 0.194) hz.le hq hh h' hx
    have hb : 0.616*z + 0.194*z - 0.30 ≤ 0.034 := by unfold q at hq; linarith
    linarith only [hu,mul_le_mul_of_nonneg_right hb hh]

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow
open Fund BridgeLemmas

def ui (z x B ε w : ℝ) : ℝ :=
  (B+ε)^2/24 + 1.10*z*B^2 - 0.156*w*(3.4*B+0.9*ε) + 0.495*x -
    M z 0 x (B-x) - (2*K z - 0.28)*(B-x)^2

theorem ui_reduce {z x ε : ℝ} (B w : ℝ)
    (hz : 0 < z) (hq : z ≤ q) (hx : 0 ≤ x) (he : ε^2 = 1) :
    ui z x B ε w ≤
      0.50*B^2 + (ε/12-0.5304*w)*B + (1/24-0.1404*w*ε) + 0.755*x -
      0.5 * |B-x| - 1.5 * max 0 (x/2-B) - 1.57*(B-x)^2 := by
  have hh : 1/24 + 1.10*z ≤ 0.50 := by unfold q at hq; linarith only [hq]
  have hk : 1.57 ≤ 2*K z - 0.28 := by linarith only [K_lower hz]
  rw [ui, M_low, show x + (B - x) = B by ring]
  unfold templ
  linarith only [he,mul_le_mul_of_nonneg_right hh (sq_nonneg B),
    mul_le_mul_of_nonneg_right hk (sq_nonneg (B-x)),
    mul_le_mul_of_nonneg_right (rho_top z) hx,
    mul_nonneg (sq_nonneg z) (sq_nonneg x)]

theorem ui_high {z x ε : ℝ} (B : ℝ)
    (hz : 0 < z) (hq : z ≤ q) (hx : 0 ≤ x) (hx' : x ≤ z) (he : ε^2 = 1) :
    ui z x B ε 4.125 ≤ 0.642 := by
  have hl : -1 ≤ ε := by nlinarith only [he]
  have hu : ε ≤ 1 := by nlinarith only [he]
  have h0 : 0 ≤ max 0 (x/2-B) := le_max_left _ _
  have h1 : x/2-B ≤ max 0 (x/2-B) := le_max_right _ _
  have h2 := neg_le_abs (B-x)
  have h3 := ui_reduce B 4.125 hz hq hx he
  have h4 : 1/24-0.1404*4.125*ε ≤ 0.621 := by linarith only [hl]
  rcases le_total 0 B with h|h
  · have hi : ε/12-0.5304*4.125 ≤ -2.10 := by linarith only [hu]
    have h5 : x ≤ 49/120 := hx'.trans hq
    linarith only [h,h0,h1,h2,h3,h4,hx,sq_nonneg (B-x),sq_nonneg x,
      mul_le_mul_of_nonneg_right hi h, mul_le_mul_of_nonneg_right h5 h]
  · have hi : -2.28 ≤ ε/12-0.5304*4.125 := by linarith only [hl]
    have h5 : B^2 ≤ (B-x)^2 := by nlinarith only [h,hx]
    linarith only [h1,h2,h3,h4,h5,hx,sq_nonneg (B+0.14),sq_nonneg B,
      mul_le_mul_of_nonpos_right hi h]

theorem ui_low {z x ε : ℝ} (B : ℝ)
    (hz : 0 < z) (hq : z ≤ q) (hx : 0 ≤ x) (hx' : x ≤ z) (he : ε^2 = 1) :
    ui z x B ε (-0.825) ≤ 0.82 := by
  have hl : -1 ≤ ε := by nlinarith only [he]
  have hu : ε ≤ 1 := by nlinarith only [he]
  have h0 : 0 ≤ max 0 (x/2-B) := le_max_left _ _
  have h1 : 0 ≤ ε/12-0.5304*(-0.825) := by linarith only [hl]
  have h2 : ε/12-0.5304*(-0.825) ≤ 0.522 := by linarith only [hu]
  have h3 := ui_reduce B (-0.825) hz hq hx he
  have h4 : 1/24-0.1404*(-0.825)*ε ≤ 0.158 := by linarith only [hu]
  have h5 : x ≤ 49/120 := hx'.trans hq
  have h6 : B ≤ 49/120 + |B-x| := by linarith only [h5,le_abs_self (B-x)]
  have h7 : |B| ≤ 49/120 + |B-x| := by
    rw [abs_le]
    constructor
    · linarith only [neg_le_abs (B-x), hx]
    · exact h6
  have hb := pow_le_pow_left₀ (abs_nonneg B) h7 2
  rw [sq_abs,add_sq,sq_abs] at hb
  have h8 := mul_le_mul h6 h2 h1 (by positivity)
  have h9 := sq_nonneg (|B-x|-0.216)
  rw [sub_sq,sq_abs] at h9
  linarith only [h0,h3,h4,h5,hb,h8,h9,abs_nonneg (B-x),sq_nonneg (B-x)]

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow
open Fund GlobalTree BridgeLemmas

def uTotal (z x B ε T fee D E X w : ℝ) : ℝ :=
  ui z x B ε w + fee - urL z D * E - urGap z * X / 2 + 0.234*w*T

theorem u_total_ends {z η X E T fee D x B ε : ℝ}
    (hz : 0 < z) (hq : z ≤ q) (hx : 0 ≤ X) (hx' : X ≤ 1)
    (hd : 0 ≤ D) (hd' : D ≤ 2) (hv : 0 ≤ x) (hv' : x ≤ z)
    (he : ε^2 = 1) (hin : Input z η X E T fee) :
    uTotal z x B ε T fee D E X (-0.825) ≤ C z + 0.804 ∧
    uTotal z x B ε T fee D E X 4.125 ≤ C z + 0.804 := by
  have hl := ui_low B hz hq hv hv' he
  have hu := ui_high B hz hq hv hv' he
  have hc := C_lower hz.le
  unfold uTotal
  cases hin with
  | leaf _ hX hE hT hf =>
    have hm : muStar z ≤ 0.447 := by unfold muStar; split_ifs <;> norm_num
    rw [hE,hT,hX,hf]
    constructor <;> linarith only [hl,hu,hc,hm,sq_nonneg z,(ur_gap hz.le hq).1]
  | kid hη H s Y hk hT hf =>
    have hs : 0 ≤ η := by rcases hη with h|h <;> linarith only [h]
    have hs' : η ≤ 1 := by rcases hη with h|h <;> linarith only [h]
    have h0 := ur_price (E := E) hz hq hs hs' hx hx' hd hd'
    have h1 := uk_high Y hz hq hs hs' hk
    have h2 := uk_low Y hz hq hs hs' hk
    have hlT : - (z*|Y|) ≤ T ∧ T ≤ z*|Y| := by
      rcases hT with rfl|rfl <;> constructor <;>
        linarith only [mul_le_mul_of_nonneg_left (le_abs_self Y) hz.le,
          mul_le_mul_of_nonneg_left (neg_le_abs Y) hz.le]
    rw [hf]
    constructor
    · linarith only [hl,hc,h0,h2,hlT.1,mul_nonneg hz.le (abs_nonneg Y)]
    · linarith only [hu,h0,h1,hlT.2,mul_nonneg hz.le (abs_nonneg Y)]

theorem u_total {z η X E T fee D x B ε w : ℝ}
    (hz : 0 < z) (hq : z ≤ q) (hx : 0 ≤ X) (hx' : X ≤ 1)
    (hd : 0 ≤ D) (hd' : D ≤ 2) (hv : 0 ≤ x) (hv' : x ≤ z)
    (he : ε^2 = 1) (hin : Input z η X E T fee)
    (hw : -0.825 ≤ w) (hw' : w ≤ 4.125) :
    uTotal z x B ε T fee D E X w ≤ C z + 0.804 := by
  obtain ⟨hl,hu⟩ := u_total_ends (B := B) hz hq hx hx' hd hd' hv hv' he hin
  unfold uTotal ui at hl hu ⊢
  rcases le_total 0 (3.4*B+0.9*ε-1.5*T) with h|h
  · linarith only [hl,mul_le_mul_of_nonneg_right hw h]
  · linarith only [hu,mul_le_mul_of_nonpos_right hw' h]

theorem upper_all {θ : ℝ} : UpperRow θ 1.10 := by
  intro z η W X D x B E U ε T fee R j ω hz hq ht hw hw' hx hx' hd hd' hv hv' he hr hin hω hω'
  have hp : 0 ≤ θ ∧ θ ≤ 1.65 ∧ j ≤ 0.45 := by
    rcases ht with ⟨h|h,hj⟩|⟨h|h,hj⟩ <;> rw [h,hj] <;> norm_num
  obtain ⟨ht0,ht1,hj⟩ := hp
  have h1 : -0.825 ≤ θ*ω := by
    linarith only [ht1,mul_le_mul_of_nonneg_left hω ht0]
  have h2 : θ*ω ≤ 4.125 := by
    linarith only [ht1,mul_le_mul_of_nonneg_left hω' ht0]
  have hr0 := ur_step hz hq hw hw' hx hx' hd hd' hj hr
  have hi := u_total (B := B) hz hq hx hx' hd hd' hv hv' he hin h1 h2
  have ha : 0.30*θ*x ≤ 0.495*x := by
    linarith only [mul_le_mul_of_nonneg_right ht1 hv]
  have h3 : 2 ≤ 3*(1.286-θ^2/(4*1.10)) := by
    have hq2 := pow_le_pow_left₀ ht0 ht1 2
    norm_num at hq2 ⊢
    linarith only [hq2]
  have hb : (R^2/z + (B+ε)^2)/24 = R^2/z/24 + (B+ε)^2/24 := by ring
  unfold uTotal ui at hi
  unfold uCost m auxQ room
  rw [hb]
  linarith only [hr0,hi,ha,h3]

theorem upper_row {θ j : ℝ} (_ht : strongTiers θ j) : ∃ tc, 0 < tc ∧ UpperRow θ tc :=
  ⟨1.10, by norm_num, upper_all⟩

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow
open Fund GlobalTree LowKernel

variable {W : Type*} [Fintype W] {A : W → W → Prop}
  {sp : SpeSplit A (bias A)} {r : Base} {cap : Fin 3 → ℝ}
  {η θ j w : ℝ} {fee : Spec}

theorem turn_imag_all (θ : ℝ) (ht : Outer θ) : turnImag θ := by
  rcases ht with rfl|rfl
  · exact turn_imag_half
  · exact turn_imag_high

theorem sign_square (t : Bool) : bandSign t ^ 2 = 1 := by
  cases t <;> norm_num [bandSign]

theorem Book.vbound (x : Book sp r cap)
    (hj : x.odd r.j 1) (hc : 2 ≤ r.χ) (hdata : r.data η fee)
    (ht : strongTiers θ j) (z : ℝ) (hz : 0 < z) (hu : z ≤ q) :
    r.vspent θ j fee z ≤ r.paid z := by
  obtain ⟨hW, hW'⟩ := r.xk r.i hz hu
  obtain ⟨hX, hX'⟩ := r.xk r.l hz hu
  obtain ⟨hx, hx'⟩ := r.x_bound hz hu
  have hv := lower_row ht turn_imag_all hz hu hW hW' hX hX'
    r.D_bound.1 r.D_bound.2 (x.active_hl hj hz.le hu) hx hx'
    (sign_square (r.t r.j)) (x.active_rem hj z) (hdata z hz hu)
    (B := r.v.b z)
  have hr := r.room_le hc hz hu
  unfold Base.vspent Base.Q2 rates
  rw [x.active_y hj,x.active_qr hj,x.active_qi hj,r.J_eq]
  dsimp only at hv
  unfold vCost at hv
  unfold Base.ov clipK activeTerm
  linarith only [hv,hr]

theorem Book.ubound (x : Book sp r cap)
    (hj : x.odd r.j 1) (hc : 2 ≤ r.χ) (hdata : r.data η fee)
    (ht : strongTiers θ j) (hw : -0.5 ≤ w) (hw' : w ≤ 2.5)
    (z : ℝ) (hz : 0 < z) (hu : z ≤ q) :
    r.uspent θ j 1.10 w fee z ≤ r.paid z := by
  obtain ⟨hW, hW'⟩ := r.xk r.i hz hu
  obtain ⟨hX, hX'⟩ := r.xk r.l hz hu
  obtain ⟨hx, hx'⟩ := r.x_bound hz hu
  have hv := upper_all hz hu ht hW hW' hX hX'
    r.D_bound.1 r.D_bound.2 hx hx' (sign_square (r.t r.j))
    (x.active_rem hj z) (hdata z hz hu) hw hw'
    (B := r.v.b z)
  have hr := r.room_le hc hz hu
  unfold Base.uspent Base.H2 rates
  rw [x.active_y hj,x.active_qi hj,r.J_eq]
  unfold uCost at hv
  linarith only [hv,hr]

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow

open BernsteinCert

theorem credit_cubic {a : ℝ} (ha : 0 ≤ a) :
    a^2/2+a^3/3 ≤ (a-1)*Real.exp a+1 := by
  let f : ℝ → ℝ := fun t => (t-1)*Real.exp t+1 - t^2/2 - t^3/3
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_Ici_of_hasDerivAt_nonneg (f' := fun t => t*(Real.exp t-(1+t)))
    · intro t _
      have h1 : HasDerivAt (fun s : ℝ => s-1) 1 t := by
        simpa using (hasDerivAt_id t).fun_sub (hasDerivAt_const t (1 : ℝ))
      have h2 := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      have h3 := (hasDerivAt_pow 3 t).div_const (3 : ℝ)
      have h4 := (h1.fun_mul (Real.hasDerivAt_exp t)).fun_add (hasDerivAt_const t (1 : ℝ))
      convert (h4.fun_sub h2).fun_sub h3 using 1
      norm_num
      ring
    · intro t ht
      have h0 : 0 ≤ t := ht
      exact mul_nonneg h0 (sub_nonneg.mpr (by linarith only [Real.add_one_le_exp t]))
  have h := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ha) ha
  norm_num [f] at h
  linarith only [h]

theorem credit_weight {a b u : ℝ} (ha : 0 ≤ a) (hb : |b| ≤ 2.5*a)
    (hl : -a/2 ≤ b) (hu : u = 1 - Real.exp (-a)) :
    ∃ ω : ℝ, -0.5 ≤ ω ∧ ω ≤ 2.5 ∧ u*ω = Real.exp (-a)*b := by
  have he : a*Real.exp (-a) ≤ u := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp a) (Real.exp_pos (-a)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    linarith only [h,hu]
  have h1 : -0.5*u ≤ Real.exp (-a)*b := by
    linarith only [he,mul_le_mul_of_nonneg_left hl (Real.exp_pos (-a)).le]
  have h2 : Real.exp (-a)*b ≤ 2.5*u := by
    linarith only [he,mul_le_mul_of_nonneg_left ((le_abs_self b).trans hb) (Real.exp_pos (-a)).le]
  have h0 : 0 ≤ u := by linarith only [he,mul_nonneg ha (Real.exp_pos (-a)).le]
  rcases h0.eq_or_lt with h|h
  · exact ⟨0,by norm_num,by norm_num,by linarith only [h,h1,h2]⟩
  · exact ⟨Real.exp (-a)*b/u, (le_div_iff₀ h).mpr h1, (div_le_iff₀ h).mpr h2,
      mul_div_cancel₀ _ h.ne'⟩

theorem upper_credit {a b θ u : ℝ} (ha : 0 ≤ a) (hb : |b| ≤ 2.5*a)
    (hl : -a/2 ≤ b) (hu : u = 1 - Real.exp (-a)) (ht : 0.5 ≤ θ) (ht' : θ ≤ 1.65) :
    0 ≤ u ∧ Real.exp (-a) ≤ 1 ∧
    (∃ ω : ℝ, -0.5 ≤ ω ∧ ω ≤ 2.5 ∧ u*ω = Real.exp (-a)*b) ∧
    1.286*u + m θ * Real.exp (-a) * b^2 ≤ 1.30*a := by
  have hv : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  refine ⟨by linarith only [hv,hu],hv,credit_weight ha hb hl hu,?_⟩
  have h0 : 0 ≤ m θ := by unfold m; linarith only [ht]
  have h1 : m θ ≤ 0.1287 := by unfold m; linarith only [ht']
  have h2 := pow_le_pow_left₀ (abs_nonneg b) hb 2
  rw [sq_abs] at h2
  have h3 : m θ*b^2 ≤ 0.804375*a^2 := by
    linarith only [mul_le_mul h2 h1 h0 (sq_nonneg (2.5*a))]
  have h4 : 0 ≤ 0.014 - 0.154375*a + 13/30*a^2 := by
    linarith only [sq_nonneg (a-57/320)]
  have h5 : 1.286*(Real.exp a-1)+m θ*b^2 ≤ 1.30*a*Real.exp a := by
    linarith only [h3,credit_cubic ha,Real.add_one_le_exp a,mul_nonneg ha h4]
  have h6 := mul_le_mul_of_nonneg_right h5 (Real.exp_pos (-a)).le
  have h7 : Real.exp a * Real.exp (-a) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linarith only [h6,h7,hu,congrArg (fun t => a*t) h7]

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow
open Fund GlobalTree LowKernel

variable {W : Type*} [Fintype W] {A : W → W → Prop}
  {sp : SpeSplit A (bias A)} {r : Base} {cap : Fin 3 → ℝ}
  {η θ j w : ℝ} {fee : Spec}

theorem theta_bounds (h : strongTiers θ j) : 0.5 ≤ θ ∧ θ ≤ 1.65 := by
  rcases h with ⟨h,_⟩|⟨h,_⟩ <;> rcases h with rfl|rfl <;> norm_num

theorem int_v (sp : SpeSplit A (bias A)) (r : Base)
    (h : ∀ z, 0 < z → z ≤ q → r.vspent θ j fee z ≤ r.paid z) :
    sp.moment r.Y / 6 + m θ * sp.moment r.Q2 + clipK θ * sp.moment r.ov -
      θ*sp.moment r.v.b + sp.moment (rates r.v θ j) + sp.moment fee ≤ sp.moment r.paid := by
  have h1 := moment_mono_pos sp h
  unfold Base.vspent at h1
  simp only [sp.moment_add,sp.moment_sub,sp.moment_smul,sp.moment_div] at h1
  exact h1

theorem int_root (sp : SpeSplit A (bias A)) (r : Base) (θ : ℝ) :
    θ*(root sp.moment (remA r.v) r.v.b - sp.moment r.v.b) ≤
      θ^2/(4*1.10)+1.10*sp.moment r.H2 := by
  have h : 0 ≤ sp.moment r.H2 := quad_nn sp (fun z => 1+remA r.v z) r.v.b
  change θ*(sp.moment r.v.b+Real.sqrt (sp.moment r.H2) - sp.moment r.v.b) ≤ _
  rw [show θ^2/(4*1.10) = 5/22*θ^2 by ring]
  linarith only [sq_nonneg (θ - 2*1.10*Real.sqrt (sp.moment r.H2)),Real.sq_sqrt h]

theorem int_u [Nonempty W] (sp : SpeSplit A (bias A)) (r : Base)
    (ht : strongTiers θ j)
    (h : ∀ z, 0 < z → z ≤ q → r.uspent θ j 1.10 w fee z ≤ r.paid z) :
    sp.moment r.Y / 6 + θ*(root sp.moment (remA r.v) r.v.b - sp.moment r.v.b) -
      2*m θ*w*sp.moment r.QI + sp.moment (rates r.v θ j) + sp.moment fee ≤
      sp.moment r.paid + 1.286 := by
  have h1 := moment_mono_pos sp h
  unfold Base.uspent at h1
  rw [sp.moment_sub,sp.moment_const] at h1
  simp only [sp.moment_add,sp.moment_sub,sp.moment_smul,sp.moment_div] at h1
  obtain ⟨hlo,hhi⟩ := theta_bounds ht
  have h2 : 0 ≤ 3*(1.286-θ^2/(4*1.10)) := by
    rw [show θ^2/(4*1.10) = 5/22*θ^2 by ring]
    linarith only [pow_le_pow_left₀ (by linarith only [hlo] : 0 ≤ θ) hhi 2]
  have h3 : dot (bias A) (bias A) ≤ 1/3 := by rw [dot_self]; exact skew_bias_sq_le A
  linarith only [h1,int_root sp r θ,mul_le_mul_of_nonneg_left h3 h2]

theorem pay_blend {Y Q T B G P θ L E S a t : ℝ}
    (ht : strongTiers θ j)
    (ha : 0 ≤ a)
    (hb : |t| ≤ 2.5*a) (hl : -a/2 ≤ t)
    (hv : Y/6 + m θ * Q + clipK θ*T - θ*B + G + E ≤ P)
    (hu : ∀ w : ℝ, -0.5 ≤ w → w ≤ 2.5 →
      Y/6 + θ*(L-B) - 2*m θ*w*S + G + E ≤ P + 1.286) :
    Y/6 - θ*(B - ((1-disc a)*L + 2*0.039*disc a*(Q+t^2-2*t*S) +
      0.3292*disc a*T)) + G + E ≤ P + 1.30*a := by
  obtain ⟨h0,h1⟩ := theta_bounds ht
  obtain ⟨hh,_,⟨ω,hω,hω',hωe⟩,hc⟩ := upper_credit ha hb hl rfl h0 h1
  have h2 := mul_le_mul_of_nonneg_left (hu ω hω hω') hh
  have h3 := mul_le_mul_of_nonneg_left hv (Real.exp_pos (-a)).le
  have h4 := congrArg (fun p => 2*m θ*p*S) hωe
  unfold m clipK at h3
  unfold m at h2 hc h4
  unfold disc
  linarith only [h2,h3,h4,hc]

namespace Book

def a0 (x : Book sp r cap) := actA (x.l r.i) (x.l r.l)

def shift0 (x : Book sp r cap) := actShift (x.l r.i) (x.l r.l)

def amount0 (x : Book sp r cap) :=
  actM (x.m r.i) (x.l r.i) (x.m r.l) (x.l r.l) (x.m r.j) (x.l r.j)
    (parentU sp.moment r.v r.t r.c r.j)

def lambda0 (x : Book sp r cap) :=
  parentL sp.moment paired r.v r.t r.c r.i r.l r.j x.a0 x.shift0
    (activeClip sp.moment (remA r.v) r.v.b r.D)

theorem shift_bounds (x : Book sp r cap) :
    |x.shift0| ≤ 2.5*x.a0 ∧ -x.a0/2 ≤ x.shift0 := by
  have h1 : 0 ≤ LowKernel.neg (x.l r.i) := le_max_right _ _
  have h2 : 0 ≤ LowKernel.neg (x.l r.l) := le_max_right _ _
  unfold shift0 actShift a0 actA
  rw [abs_le]
  constructor
  · constructor <;> linarith only [h1,h2]
  · linarith only [h1]

theorem lambda0_eq (x : Book sp r cap) :
    x.lambda0 = sp.moment r.v.b -
      ((1-disc x.a0)*root sp.moment (remA r.v) r.v.b +
        2*0.039*disc x.a0*(sp.moment r.Q2 + x.shift0^2 - 2*x.shift0*sp.moment r.QI) +
        0.3292*disc x.a0*sp.moment r.ov) := by
  have he : paired.β = 0.3292 := by norm_num [paired,Config.β]
  unfold lambda0 parentL lam loss
  rw [he]
  rfl

theorem int_bill [Nonempty W] (x : Book sp r cap)
    (hj : x.odd r.j 1) (hc : 2 ≤ r.χ) (hdata : r.data η fee)
    (ht : strongTiers θ j) :
    sp.moment r.Y / 6 - θ*x.lambda0 + sp.moment (rates r.v θ j) + sp.moment fee ≤
    sp.moment r.paid + 1.30*x.a0 := by
  have h1 := int_v sp r (x.vbound hj hc hdata ht)
  have h2 := fun w hw hw' => int_u sp r ht (x.ubound hj hc hdata ht (w:=w) hw hw')
  rw [x.lambda0_eq]
  exact pay_blend ht (actA_nn _ _) x.shift_bounds.1 x.shift_bounds.2 h1 h2

end Book
end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow

open GlobalTree EvenRow Fund BridgeLemmas LowKernel

def activeFee (v w : Entry) (η z : ℝ) :=
  lFee z η (v.x z) (v.e z) + childCost z η (w.b q) (w.x z) (w.b z)

theorem toKid {w : Entry} (hw : Chart.cond w) (z : ℝ) : Kid z (w.b q) (w.x z) := by
  have hh : w.x z = w.b 0 + z*(w.b q - w.b 0)/q := by
    unfold Entry.x Jet.line Jet.slope
    rw [mul_div_assoc]
    rfl
  have hu : 0 ≤ w.b q ∧ w.b q ≤ 1 := ⟨hw.2.2.2.1,hw.2.2.2.2.1⟩
  have he : 0 ≤ w.b q - w.b 0 + 2*q*w.b 0 := hw.2.2.2.2.2.1
  have hd : w.b q - w.b 0 ≤ q*(1-w.b 0) := hw.2.2.2.2.2.2.1
  rcases hw.2.2.1 with h|h
  · left
    rw [h] at hd hh
    exact ⟨hu.1,by linarith only [hd],by rw [hh]; ring⟩
  right
  rw [h] at he hh
  exact ⟨by linarith only [he],hu.2,by rw [hh]; ring⟩

theorem G_bound {w : Entry} (hw : Chart.cond w) {z : ℝ} (hu : z ≤ q) :
    Zabs z * |w.b z - w.x z| ≤ w.G z := by
  have hb : 0 ≤ w.b 0 := by rcases hw.2.2.1 with h|h <;> linarith
  exact le_add_of_nonneg_right (mul_nonneg (eps_nonneg hu) hb)

theorem active_bound {v w : Entry} (hv : Chart.cond v) (hw : Chart.cond w) (η : ℝ)
    {z : ℝ} (hz : 0 < z) (hu : z ≤ q) :
    -onlyYield v w 1 5 (nu η) z ≤ activeFee v w η z + Zabs z * |v.e z| := by
  have hb : 0 ≤ v.b 0 := by rcases hv.2.2.1 with h|h <;> linarith
  have hx : 0 ≤ v.x z := (line_ok hv hz hu).2.1
  have hT := mul_nonneg (le_trans (by norm_num) (T_lower z)) hb
  have hmax : max 0 (-v.x z / 2 - v.e z) ≤
      max 0 (r (v.b 0)*v.x z - (v.x z + v.e z)) := by
    refine max_le_max le_rfl ?_
    unfold Fund.r
    linarith only [mul_nonneg hb hx]
  have he : v.b z = v.x z + v.e z := by unfold Entry.e; ring
  unfold onlyYield onlyFee activeFee Entry.M M templ lFee childCost cl
  rw [he]
  linarith only [hmax,hT,G_bound hw hu]

theorem signInput {T Y z : ℝ} (s : Bool) (h : T = z*Y ∨ T = -(z*Y)) :
    bandSign s*T = z*Y ∨ bandSign s*T = -(z*Y) := by
  rcases h with rfl|rfl <;> cases s <;> simp [bandSign]

theorem choose_nu (l : ℝ) :
    ∃ η : ℝ, (η=0 ∨ η=1) ∧
      ((0 ≤ l ∧ nu η = 1/2) ∨ (l ≤ 0 ∧ nu η = 33/20)) := by
  rcases le_total 0 l with h|h
  · exact ⟨0,Or.inl rfl, Or.inl ⟨h,by norm_num [nu]⟩⟩
  exact ⟨1,Or.inr rfl, Or.inr ⟨h,by norm_num [nu]⟩⟩

variable {W : Type*} [Fintype W] {A : W → W → Prop}
  {sp : SpeSplit A (bias A)} {r : Base} {cap : Fin 3 → ℝ}

theorem active_leaf_pay (x : Book sp r cap) (hl : x.leaf r.l) :
    x.m r.l - x.l r.l + LowKernel.pos (x.l r.l)/2 + 1.30*(LowKernel.neg (x.l r.l)/2) ≤
    cap r.l + sp.moment (fun z => muStar z - 0.45*z^2 - 0.44098) := by
  obtain ⟨hm,hl,hc,_,_⟩ := hl
  have hn := sp.moment_nonneg (R:=fun _ => 1) (fun _ _ => zero_le_one)
  have hp : 0.88196 * sp.moment (fun _ => 1) ≤ x.l r.l := by
    rw [hl]
    exact mul_le_mul_of_nonneg_right (show 0.88196 ≤ 2-Real.sqrt (5/4) by change 0.88196 ≤ leafCoef; linarith only [leaf_gt]) hn
  have h0 : 0 ≤ x.l r.l := le_trans (by positivity) hp
  have he : (fun z : ℝ => muStar z - 0.45*z^2 - 0.44098) =
      fun z => 0.44098*(-1:ℝ)*1 - leafCap z := by
    funext z
    unfold leafCap
    ring
  unfold LowKernel.pos LowKernel.neg
  rw [hm,max_eq_left h0,max_eq_right (neg_nonpos.mpr h0),he,sp.moment_sub]
  have hh := sp.moment_smul (0.44098*(-1:ℝ)) (fun _ => 1)
  linarith only [hh,hp,hc]

theorem child_ok (sp : SpeSplit A (bias A)) (r : Base) (cap : Fin 3 → ℝ) :
    ChildOK sp r cap := by
  intro x _ h
  rcases h with hl|⟨w,hw,ha,hp⟩
  · refine ⟨0, (fun z => muStar z - 0.45*z^2 - 0.44098), ?_, ?_⟩
    · intro z _ _
      obtain ⟨_,_,_,hA,hB⟩ := hl
      obtain ⟨hx,he,_,_,_⟩ := leaf_data hA hB z
      exact Input.leaf rfl hx he (by simp [side,Entry.second,hA]) rfl
    · exact le_trans (active_leaf_pay x hl)
        (le_add_of_nonneg_right (moment_nonneg_pos sp
          (fun _ hz hu => G_nonneg (r.tree r.l).cond_at hz.le hu)))
  obtain ⟨η,hη,ht⟩ := choose_nu (x.l r.l)
  let v := (r.c r.l).entry
  refine ⟨η,activeFee v w η,?_,?_⟩
  · intro z _ _
    exact Input.kid hη (w.b q) (w.x z) (w.b z) (toKid hw z)
      (signInput (r.t r.l) (ha z)) rfl
  have hv : Chart.cond v := (r.tree r.l).cond_at
  have hh : sp.moment (fun z => -onlyYield v w 1 5 (nu η) z) ≤
      sp.moment (fun z => activeFee v w η z + v.G z) := by
    apply moment_mono_pos sp
    intro z hz hu
    exact le_trans (active_bound hv hw η hz hu) (add_le_add le_rfl (G_bound hv hu))
  have he : (fun z => -onlyYield v w 1 5 (nu η) z) =
      (fun z => (-1:ℝ)*onlyYield v w 1 5 (nu η) z) := by
    simp
  rw [he,sp.moment_smul,sp.moment_add] at hh
  have hpay : Pay sp (x.m r.l) (x.l r.l) (cap r.l) (nu η)
      (onlyYield v w 1 5 (nu η)) := hp _
  unfold Pay at hpay
  have hc := single_combo (m := x.m r.l) ht
  unfold LowKernel.pos LowKernel.neg
  rw [max_comm (x.l r.l) 0,max_comm (-(x.l r.l)) 0,hc]
  change _ ≤ cap r.l + sp.moment (activeFee v w η) + sp.moment v.G
  linarith only [hh,hpay]

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow
open Fund GlobalTree LowKernel

variable {W : Type*} [Fintype W] {A : W → W → Prop}
  {sp : SpeSplit A (bias A)} {r : Base} {cap : Fin 3 → ℝ}

theorem Book.positive_pay (x : Book sp r cap) (hi : x.plus r.i 0) :
    x.m r.i - x.l r.i + LowKernel.pos (x.l r.i)/4 + 1.30*(LowKernel.neg (x.l r.i)/2)
      + sp.moment (posFee (r.c r.i).entry 0 (3/4)) ≤ cap r.i := by
  unfold LowKernel.pos LowKernel.neg
  rcases le_total 0 (x.l r.i) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    have hp := hi _ (Or.inl rfl)
    unfold buys Pay at hp
    linarith only [hp]
  rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
  have hp := hi _ (Or.inr rfl)
  have he : Pay sp (x.m r.i) (x.l r.i) (cap r.i) (33/20) (posFee (r.c r.i).entry 0 (3/4)) := by
    apply Pay.weaken hp
    intro z hz hu
    unfold posFee
    linarith only [(r.xk r.i hz hu).1]
  unfold Pay at he
  linarith only [he]

theorem Book.active_pay [Nonempty W] (x : Book sp r cap)
    (hi : x.plus r.i 0) (hj : x.odd r.j 1) (hc : 2 ≤ r.χ)
    (al : (r.c r.l).entry.a 0 = 0) (he : ActiveInput x)
    {θ j : ℝ} (ht : strongTiers θ j) :
    Pay sp x.amount0 x.lambda0 (r.cost sp.moment cap) θ (rates r.v θ j) := by
  obtain ⟨η,fee,hdata,hfee⟩ := child_ok sp r cap x al he
  have hp := x.positive_pay hi
  have h := x.int_bill hj hc (η:=η) (fee:=fee) hdata ht
  unfold Base.paid a0 actA at h
  rw [sp.moment_add,sp.moment_sub] at h
  have hu : parentU sp.moment r.v r.t r.c r.j = sp.moment r.Y := rfl
  unfold Pay amount0 actM
  rw [hu,r.cost_eq]
  linarith only [h, hp, hfee, hj.1.1, hj.1.2.1, hj.1.2.2.1]

theorem active_ok [Nonempty W] (sp : SpeSplit A (bias A)) (r : Base) (cap : Fin 3 → ℝ) :
    ActiveOK sp r cap := by
  intro x hi hj hc al he
  have hd : Duo sp r.p x.amount0 x.lambda0 ∧ x.lambda0 ≤ sp.moment r.v.b :=
    r.scene.active_duo (x.duo r.i) (x.duo r.l) (x.duo r.j) r.D_bound.1 r.D_bound.2
  refine ⟨x.amount0,x.lambda0,hd.1,hd.2,True.intro,?_⟩
  rintro θ _ ⟨j,ht,rfl⟩
  simpa only [add_zero] using x.active_pay hi hj hc al he ht

end Arbor.LowRow
end
end

import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Even
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Unary

section
noncomputable section
namespace Arbor.Reflect
open GlobalTree

def linW (z : ℝ) := z/3+8*z^2/3

def bank (v w : Entry) (z : ℝ) :=
  v.M z + 27/10 * v.e z ^ 2 + 9/4 * v.F z ^ 2 + linW z * |w.e z|

open Classical in
def bonus (v : Entry) (θ : ℝ) : ℝ :=
  if θ = 1 ∧ v.b 0 = 1 then 1/10 else 0

def claim (v : Entry) (θ j z : ℝ) :=
  rates v θ j z + outNeg v z + bonus v θ

def tight (v : Entry) : Prop :=
  (v.b 0 = 0 ∧ 0 ≤ v.d ∧ v.d ≤ 1) ∨
  (v.b 0 = 1 ∧ -1 ≤ v.d ∧ v.d ≤ 0)

theorem tight.slope {v : Entry} (h : tight v) : |v.d| ≤ 1 := by
  rcases h with ⟨_,hd,hu⟩|⟨_,hd,hu⟩ <;> rw [abs_le] <;> constructor <;> linarith

theorem tight.low {v : Entry} (h : tight v) (hb : v.b 0 = 0) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ v.x z ∧ v.x z ≤ z := by
  change 0 ≤ v.b 0 + z*v.d ∧ v.b 0 + z*v.d ≤ z
  rcases h with ⟨_,hd,hu⟩|⟨hc,_,_⟩
  · exact ⟨by rw [hb];positivity, by rw [hb,zero_add];exact mul_le_of_le_one_right hz hu⟩
  exfalso;linarith only [hb,hc]

theorem tight.high {v : Entry} (h : tight v) (hb : v.b 0 = 1) {z : ℝ} (hz : 0 ≤ z) :
    1-z ≤ v.x z ∧ v.x z ≤ 1 := by
  change 1-z ≤ v.b 0 + z*v.d ∧ v.b 0 + z*v.d ≤ 1
  rcases h with ⟨hc,_,_⟩|⟨_,hd,hu⟩
  · exfalso;linarith only [hb,hc]
  exact ⟨by linarith only [hb,mul_le_mul_of_nonneg_left hd hz],
    by linarith only [hb,mul_le_mul_of_nonneg_left hu hz]⟩

theorem claim_min (v : Entry) (θ j z : ℝ) :
    rates v θ j z + outNeg v z ≤ claim v θ j z := by
  unfold claim bonus
  split <;> linarith

theorem claim_pos (v : Entry) (θ j z : ℝ) :
    rates v θ j z + 0 ≤ claim v θ j z := by
  refine le_trans ?_ (claim_min v θ j z)
  unfold outNeg
  linarith only [le_max_left 0 (v.e z),sq_nonneg (v.F z)]

theorem claim_ext {v : Entry} (h : tight v) {z : ℝ} (hz : 0 < z) :
    rates v 1 (9/20) z + extraPay v z ≤ claim v 1 (9/20) z := by
  unfold extraPay claim bonus
  by_cases hb : v.b 0 = 1
  · simp only [hb,and_self,↓reduceIte]
    have hw : wStar z ≤ 1/10 := (min_le_right _ _).trans (by linarith only [hz])
    linarith only [h.slope, mul_le_mul_of_nonneg_right hw (abs_nonneg v.d)]
  · simp [hb]

variable {W : Type*} [Fintype W] {A : W → W → Prop}
  {sp : SpeSplit A (bias A)} {p : Chart} {m l cap ω χ : ℝ}

def Rates (sp : SpeSplit A (bias A)) (v : Entry) (m l cap : ℝ) : Prop :=
  ∀ θ j, strongTiers θ j → Pay sp m l cap θ (claim v θ j)

theorem Rates.serve (hr : Rates sp p.entry m l cap)
    (hd : Duo sp p m l) (hl : l ≤ sp.moment p.entry.b)
    (ha : p.entry.a 0 = 1) (ht : tight p.entry)
    (hp : p.shape.Active) (hn : ¬LiveLeaf p) : Serves request sp p ω cap := by
  refine Serves.of_odd ha hp hn ?_ ?_ ?_
  · exact Offers.of_rates hd hl (fun θ j h => (hr θ j h).weaken (fun z _ _ => claim_pos _ _ _ _))
  · exact Offers.of_rates hd hl (fun θ j h => (hr θ j (Or.inr h)).weaken (fun z _ _ => claim_min _ _ _ _))
  · apply Offers.of_rates hd hl
    rintro _ _ ⟨rfl,rfl⟩
    exact (hr 1 (9/20) (Or.inr ⟨Or.inr rfl,rfl⟩)).weaken (fun z hz _ => claim_ext ht hz)

variable {n : ℕ} {s t : Fin n → Bool} {c : Fin n → Chart} {v w : Entry} {i j k : Fin n}

theorem row_F (ha : v.a = fun z => 1-z*w.b z) (z : ℝ) :
    v.F z = z*(w.b Fund.q - w.b z) := by
  simp only [Entry.F, Jet.line, Jet.slope, ha]
  norm_num [Jet.q,Fund.q]
  ring

theorem row_J (ha : v.a = fun z => 1-z*w.b z) (z : ℝ) :
    v.J z = z^2*w.b z^2 := by
  simp only [Entry.J,ha]
  ring

theorem row_N (ha : v.a = fun z => 1-z*w.b z) : v.a 0 = 1 := by simp [ha]

theorem charge_basic {z : ℝ} (hz : 0 < z) (hzq : z ≤ Fund.q)
    (hχ : 3 ≤ χ) (hω : 27/10 ≤ ω) (hw : 0 ≤ w.b 0) (v : Entry) :
    bank v w z ≤ v.M z + Fund.K z * (χ*v.e z^2+ω*v.F z^2) + w.G z := by
  have h1 : 27/10 ≤ Fund.K z*χ := by nlinarith only [hχ,Fund.K_lower hz]
  have h2 : 9/4 ≤ Fund.K z*ω := by nlinarith only [hω,Fund.K_lower hz]
  have h3 := mul_nonneg (Fund.eps_nonneg hzq) hw
  unfold bank Entry.G Fund.G Fund.c linW
  linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg (v.e z)),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg (v.F z)),h3]

theorem charge_bound (hp : (Chart.node n s t c v).ValidTree) (hi : (c i).shape.Active)
    (hχ : 3 ≤ χ) (hω : 27/10 ≤ ω)
    {z : ℝ} (hz : 0 < z) (hzq : z ≤ Fund.q) :
    bank v (c i).entry z ≤ (Chart.node n s t c v).charge χ ω z := by
  have hh (l : Fin n) : 0 ≤ (c l).entry.b 0 := by
    rcases (hp.1 l).cond_at.2.2.1 with h|h <;> linarith
  have hg : (c i).entry.G z ≤ ∑ j, (c j).entry.G z :=
    Finset.single_le_sum (fun j _ => Fund.G_nonneg _ hz.le hzq (hh j)) (Finset.mem_univ i)
  have ha : (Chart.node n s t c v).act ≤ ∑ j, (c j).act := by
    have hl := Finset.single_le_sum (s := Finset.univ) (f := fun j => (c j).act)
      (fun j _ => by unfold Chart.act;split <;> norm_num) (Finset.mem_univ i)
    rw [show (c i).act = 1 by simp [Chart.act,hi]] at hl
    refine le_trans ?_ hl
    unfold Chart.act
    split <;> norm_num
  have h0 := mul_nonneg (le_trans (by norm_num : (0:ℝ) ≤ 211/1000) (Fund.C_lower hz.le))
    (sub_nonneg.mpr ha)
  rw [Chart.charge]
  linarith only [charge_basic hz hzq hχ hω (hh i) v,hg,h0]

theorem rates_transfer {f g : ℝ → ℝ} (h : Rates sp v m l (cap + sp.moment f))
    {cap' : ℝ} (hc : cap ≤ cap') (hfg : ∀ z, 0 < z → z ≤ Fund.q → f z ≤ g z) :
    Rates sp v m l (cap' + sp.moment g) := by
  intro θ j ht
  exact le_trans (h θ j ht) (add_le_add hc (Fund.moment_mono_pos sp hfg))

end Arbor.Reflect
end
end

section
noncomputable section
namespace Arbor.Reflect
open GlobalTree BridgeLemmas

theorem rho1 (z : ℝ) : rho0 z ≤ 13/50 := min_le_left _ _
theorem rho2 (z : ℝ) : rho0 z ≤ 3/10-z/5 := (min_le_right _ _).trans (min_le_left _ _)
theorem rho3 (z : ℝ) : rho0 z ≤ (1-z)/3 := (min_le_right _ _).trans (min_le_right _ _)

theorem point_top {z y e a d u k cost : ℝ}
    (hy : 0 ≤ y) (hd : 0 ≤ d) (hd' : d ≤ 1/2+u) (hu : 0 ≤ u) (hu' : u ≤ 3/2)
    (hk : k ≤ 121/50)
    (ht : a + cost + 7/25*y*u ≤ -rho0 z*y + 9/20*z^2*y^2) :
    a-d*e+k*e^2+cost+7/25*e^2+49/200*max 0 e ≤
      Fund.M z 1 y e + 27/10*e^2 := by
  unfold Fund.M Fund.r Fund.templ
  have ht0 := Fund.T_lower z
  have he := mul_le_mul_of_nonneg_right hk (sq_nonneg e)
  have hm := le_max_left (0:ℝ) ((1/2+11/50*1)*y-(y+e))
  rcases le_total 0 e with hp|hp
  · rw [abs_of_nonneg hp,max_eq_right hp]
    linarith only [ht0,ht,he,hm,hp,mul_nonneg hd hp,mul_nonneg hy hu]
  · rw [abs_of_nonpos hp,max_eq_left hp]
    have hm' := le_max_right (0:ℝ) ((1/2+11/50*1)*y-(y+e))
    linarith only [ht0,ht,he,mul_le_mul_of_nonpos_right hd' hp,
      mul_le_mul_of_nonneg_left hm' hu,mul_le_mul_of_nonneg_right hu' hm]

theorem high_base {z y : ℝ} (hy : 1-z ≤ y) (hz : z ≤ 49/120) :
    71/120 ≤ y := by linarith only [hy,hz]

theorem high_adjust {z y : ℝ} (hy : 1-z ≤ y) (hy' : y ≤ 1) (hz : z ≤ 49/120) :
    1/10 ≤ 3/10*y - 194/1000*y^2 := by
  have hh := high_base hy hz
  linarith only [hy',mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hy')]

theorem max_bonus {v : Entry} (θ : ℝ) : bonus v θ ≤ 1/10 := by
  unfold bonus
  split <;> norm_num

end Arbor.Reflect
end
end

section
noncomputable section
namespace Arbor.Reflect

open BridgeLemmas GlobalTree

theorem low_top {z y θ ν : ℝ} (hz : 0 < z) (hu : z ≤ Fund.q)
    (hy : 0 ≤ y) (hy' : y ≤ z) (e : ℝ)
    (hθ : 1/2 ≤ θ) (hθ' : θ ≤ 33/20) (hn : 0 ≤ ν) (hn' : ν ≤ 13/10)
    (hs : (θ = 1/2 ∧ ν ≤ 13/40) ∨ (3/4 ≤ θ ∧ θ ≤ 1 ∧ ν ≤ 13/20) ∨ θ = 33/20) :
    -θ*(y+e) + 3/10*θ*y + ν*(y+e)^2 + 7/25*e^2 + 49/200*max 0 e ≤
    Fund.M z 0 y e + 27/10*e^2 := by
  have hr : rho0 z ≤ 13/50 := min_le_left _ _
  have hr' : rho0 z ≤ (1-z)/3 := (min_le_right _ _).trans (min_le_right _ _)
  have hu' : z ≤ 49/120 := hu
  have hd : 0 ≤ θ-2*ν*y ∧ rho0 z ≤ 7/10*θ-ν*y := by
    rcases hs with ⟨he,hv⟩ | ⟨he,_,hv⟩ | he
    · constructor <;> linarith only [he,hr',mul_le_mul_of_nonneg_right hv hy,hy',hu',hz]
    · constructor <;> linarith only [he,hr',hr,mul_le_mul_of_nonneg_right hv hy,hy',hu',hz]
    · constructor <;> linarith only [he,hr,mul_le_mul_of_nonneg_right hn' hy,hy',hu']
  have h0 : θ - 2*ν*y ≤ 2 := by linarith only [hθ',mul_nonneg hn hy]
  have h1 : rho0 z ≤ 1/5*θ+1/4 := by linarith only [hr,hθ]
  rw [Fund.M_low]
  unfold Fund.templ
  have hq := mul_le_mul_of_nonneg_right hn' (sq_nonneg e)
  have hc := mul_le_mul_of_nonneg_right hd.2 hy
  have ha := mul_nonneg (sq_nonneg z) (sq_nonneg y)
  have hb := le_max_left (0:ℝ) (y/2-(y+e))
  rcases le_total 0 e with he|he
  · rw [max_eq_right he,abs_of_nonneg he]
    linarith only [ha,hb,hq,hc,mul_nonneg hd.1 he, he, sq_nonneg e]
  · rw [max_eq_left he,abs_of_nonpos he]
    by_cases hl : θ-2*ν*y ≤ 1/2
    · linarith only [ha,hb,hq,hc,mul_le_mul_of_nonpos_right hl he, sq_nonneg e]
    · have hr1 := le_max_right (0:ℝ) (y/2-(y+e))
      have h2 := mul_le_mul_of_nonneg_left hr1 (sub_nonneg.mpr (not_le.mp hl).le)
      have h3 := mul_le_mul_of_nonneg_right h0 hb
      linarith only [ha,hq,mul_le_mul_of_nonneg_right h1 hy,h2,h3,sq_nonneg e]

def childPool (z x X B : ℝ) := 7/25*(B-x)^2 + linW z*|B-x| + 37/20*z^2*(B-X)^2

theorem linW_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ linW z := by unfold linW; positivity

theorem childPool_nn {z : ℝ} (hz : 0 ≤ z) (x X B : ℝ) : 0 ≤ childPool z x X B := by
  have hw := linW_nonneg hz
  unfold childPool
  positivity

theorem low_gamma {z : ℝ} (_hz : 0 < z) (hu : z ≤ Fund.q) :
    13/10*z ≤ 7/25+151/100*z^2 := by
  have hq : z ≤ 49/120 := hu
  linarith only [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hq),hq]

theorem low_linear {z d : ℝ} (hz : 0 < z) (hu : z ≤ Fund.q)
    (_hd : 0 ≤ d) (hd' : d ≤ 1) :
    26/10*z*(z*d)+302/100*z^2*(Fund.q*d-z*d) ≤ linW z := by
  have hA : 26/10*z*z+302/100*z^2*(Fund.q-z) ≤ linW z := by
    unfold linW Fund.q
    have h : 302/100*z^2-(26/10+302/100*(49/120)-8/3)*z+1/3 ≥ 0 := by
      linarith only [sq_nonneg (2*(302/100)*z - (26/10+302/100*(49/120)-8/3))]
    linarith only [mul_nonneg hz.le h]
  have hB : 0 ≤ 26/10*z*z+302/100*z^2*(Fund.q-z) := by
    have hx := sub_nonneg.mpr hu
    positivity
  linarith only [hA,mul_le_mul_of_nonneg_left hd' hB]

theorem low_estimate {z d : ℝ} (hz : 0 < z) (hu : z ≤ Fund.q)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (B : ℝ) :
    13/10*z*B^2 ≤ 13/10*z*(z*d)^2 + childPool z (z*d) (Fund.q*d) B := by
  let x := z*d
  let X := Fund.q*d
  have hx : 0 ≤ x := mul_nonneg hz.le hd
  have hX : 0 ≤ X := mul_nonneg Fund.q_pos.le hd
  have hQ := low_gamma hz hu
  have hw := mul_nonneg (linW_nonneg hz.le) (abs_nonneg (B-x))
  change 13/10*z*B^2 ≤ 13/10*z*x^2 + childPool z x X B
  unfold childPool
  rcases le_total B 0 with hb|hb
  · have h1 : B^2 ≤ (B-x)^2 := by nlinarith only [mul_nonpos_of_nonpos_of_nonneg hb hx,sq_nonneg x]
    have h2 : B^2 ≤ (B-X)^2 := by nlinarith only [mul_nonpos_of_nonpos_of_nonneg hb hX,sq_nonneg X]
    linarith only [h1, mul_le_mul_of_nonneg_left h2 (sq_nonneg z),
      mul_le_mul_of_nonneg_right hQ (sq_nonneg B),hw,mul_nonneg hz.le (sq_nonneg x),
      mul_nonneg (sq_nonneg z) (sq_nonneg B)]
  rcases le_total B x with hx'|hx'
  · have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hx' 2) hz.le
    linarith only [h1,hw,sq_nonneg (B-x),mul_nonneg (sq_nonneg z) (sq_nonneg (B-X))]
  · have hl : 26/10*z*x+302/100*z^2*(X-x) ≤ linW z := low_linear hz hu hd hd'
    have he := sub_nonneg.mpr hx'
    rw [abs_of_nonneg he]
    linarith only [mul_le_mul_of_nonneg_right hl he,
      mul_le_mul_of_nonneg_right hQ (sq_nonneg (B-x)),mul_nonneg (sq_nonneg z) (sq_nonneg (B-X)),
      mul_nonneg (sq_nonneg z) (sq_nonneg (X-x))]

theorem low_bill {z d : ℝ} (hz : 0 < z) (hu : z ≤ Fund.q)
    (hd : 0 ≤ d) (hd' : d ≤ 1) {k r : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 13/10)
    (hr : k*(49/120)^2 ≤ r) (B : ℝ) :
    k*z*B^2 ≤ r*(z*d) + childPool z (z*d) (Fund.q*d) B := by
  have h := low_estimate hz hu hd hd' B
  have hc := childPool_nn hz.le (z*d) (Fund.q*d) B
  have hz2 := pow_le_pow_left₀ hz.le (show z ≤ 49/120 from hu) 2
  have hz3 := mul_le_mul_of_nonneg_left hd' (sq_nonneg z)
  have h0 : k*z^2*d ≤ r := by
    linarith only [hr,mul_le_mul_of_nonneg_left (hz3.trans (by simpa using hz2)) hk]
  linarith only [mul_le_mul_of_nonneg_left h hk,mul_le_mul_of_nonneg_right hk' hc,
    mul_le_mul_of_nonneg_right h0 (mul_nonneg hz.le hd)]

end Arbor.Reflect
end
end

section
noncomputable section
namespace Arbor.Reflect

theorem pay_cross {e l u d s : ℝ} (he : 0 ≤ e) (hl : l ≤ u) (hd : 0 < d)
    (hu : u^2 ≤ 4*d*s) : l*e ≤ s+d*e^2 := by
  refine (mul_le_mul_of_nonneg_right hl he).trans ?_
  apply (mul_le_mul_iff_right₀ (show 0 < 4*d by positivity)).mp
  linarith only [sq_nonneg (u-2*d*e), hu]

structure HighSpan (z x X : ℝ) : Prop where
  z0 : 0 < z
  zq : z ≤ 49/120
  Xlo : 11/60 ≤ X
  Xx : X ≤ x
  low : 1-2*z ≤ x
  top : x ≤ 1

variable {z x X B l : ℝ}

theorem HighSpan.x0 (h : HighSpan z x X) : 0 ≤ x := by linarith only [h.Xlo,h.Xx]

theorem high_neg_neg (h : HighSpan z x X) (hl : l ≤ 33/40) (hb : B ≤ 0) :
    99/100*z*B^2 - l*B ≤ 99/200*x + childPool z x X B := by
  let L := l-14/25*x-linW z-37/10*z^2*X
  have hd : 147/1000 ≤ 7/25+37/20*z^2-99/100*z := by
    linarith only [sq_nonneg (370*z-99)]
  have hw : L ≤ 33/40-14/25*(1-2*z) - linW z -37/10*z^2*(11/60) := by
    unfold L
    linarith only [h.low,hl,mul_le_mul_of_nonneg_left h.Xlo (sq_nonneg z)]
  have hs : L*(-B) ≤ 99/200*x+147/1000 * (-B)^2 := by
    rcases le_total z (3/10) with hz|hz
    · refine pay_cross (neg_nonneg.mpr hb) (u := 315/1000) ?_ (by norm_num) ?_
      · unfold linW at hw
        linarith only [hw,sq_nonneg (2007*z-236)]
      · linarith only [hz,h.low]
    · refine pay_cross (neg_nonneg.mpr hb) (u := 1/5) ?_ (by norm_num) ?_
      · unfold linW at hw
        linarith only [hw,hz,sq_nonneg (z-3/10)]
      · linarith only [h.Xlo,h.Xx]
  unfold childPool
  rw [abs_of_nonpos (by linarith only [hb,h.x0] : B-x ≤ 0)]
  unfold L at hs
  linarith only [hs,mul_nonneg (linW_nonneg h.z0.le) h.x0,mul_le_mul_of_nonneg_right hd (sq_nonneg B),sq_nonneg x,
    mul_nonneg (sq_nonneg z) (sq_nonneg X)]

theorem high_neg_pos (h : HighSpan z x X) (hl : 0 ≤ l) (hb : x ≤ B) :
    99/100*z*B^2 - l*B ≤ 99/200*x + childPool z x X B := by
  let L := 198/100*z*x-linW z
  let e := B-x
  have he : 0 ≤ e := sub_nonneg.mpr hb
  have hq : e^2 ≤ (B-X)^2 := pow_le_pow_left₀ he (by unfold e; linarith only [h.Xx]) 2
  have hw : L ≤ x*(198/100*z-linW z) := by
    unfold L
    linarith only [mul_le_mul_of_nonneg_left h.top (linW_nonneg h.z0.le)]
  have hs : L*e ≤ (99/200-99/100*z)*x^2 + (7/25+37/20*z^2-99/100*z)*e^2 := by
    have hd : 147/1000 ≤ 7/25+37/20*z^2-99/100*z := by
      linarith only [sq_nonneg (370*z-99)]
    rcases le_total z (38/100) with hz|hz
    · have hL : L ≤ x*(255/1000) := by
        refine hw.trans (mul_le_mul_of_nonneg_left ?_ h.x0)
        unfold linW
        linarith only [sq_nonneg (1600*z-494)]
      refine pay_cross he hL (by linarith) ?_
      have hc : (255/1000:ℝ)^2 ≤ 4*(7/25+37/20*z^2-99/100*z)*(99/200-99/100*z) := by
        have h1 := mul_le_mul hd (show (99/200-99/100*(38/100):ℝ) ≤ 99/200-99/100*z by linarith only [hz])
          (by norm_num) (by linarith)
        linarith only [h1]
      linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg x)]
    · have hL : L ≤ x*(242/1000) := by
        refine hw.trans (mul_le_mul_of_nonneg_left ?_ h.x0)
        unfold linW
        linarith only [hz,sq_nonneg (z-38/100)]
      refine pay_cross he hL (by linarith) ?_
      have hd2 : 170/1000 ≤ 7/25+37/20*z^2-99/100*z := by
        linarith only [hz,sq_nonneg (z-38/100)]
      have hc : (242/1000:ℝ)^2 ≤ 4*(7/25+37/20*z^2-99/100*z)*(99/200-99/100*z) := by
        have h1 := mul_le_mul hd2 (show (99/200-99/100*(49/120):ℝ) ≤ 99/200-99/100*z by linarith only [h.zq])
          (by norm_num) (by linarith)
        linarith only [h1]
      linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg x)]
  unfold childPool
  rw [abs_of_nonneg he]
  unfold L e at hs
  unfold e at hq
  linarith only [hs,mul_le_mul_of_nonneg_left hq (sq_nonneg z),mul_nonneg hl (h.x0.trans hb),
    mul_le_mul_of_nonneg_left h.top h.x0]

theorem high_neg (h : HighSpan z x X) (hl : 0 ≤ l) (hl' : l ≤ 33/40) (B : ℝ) :
    99/100*z*B^2 - l*B ≤ 99/200*x + childPool z x X B := by
  rcases le_total B 0 with h1|h1
  · exact high_neg_neg h hl' h1
  rcases le_total x B with h2|h2
  · exact high_neg_pos h hl h2
  have hb : B^2 ≤ x := (pow_le_pow_left₀ h1 h2 2).trans
    (by nlinarith only [mul_le_mul_of_nonneg_left h.top h.x0])
  linarith only [mul_le_mul_of_nonneg_left hb h.z0.le,mul_le_mul_of_nonneg_right h.zq h.x0,
    h.x0,mul_nonneg hl h1,childPool_nn h.z0.le x X B]

end Arbor.Reflect
end
end

section
noncomputable section
namespace Arbor.Reflect
open GlobalTree

theorem tiers {θ j : ℝ} (h : strongTiers θ j) :
    1/2 ≤ θ ∧ θ ≤ 33/20 ∧ 0 ≤ j ∧ j ≤ 9/20 ∧ (θ ≤ 1 ∨ j = 0) := by
  rcases h with ⟨rfl|rfl,rfl⟩ | ⟨rfl|rfl,rfl⟩ <;> norm_num

theorem tier_low {θ j : ℝ} (h : strongTiers θ j) {z : ℝ} (hz : z ≤ 49/120) :
    θ/2 + j*z ≤ 33/40 := by
  rcases h with ⟨rfl|rfl,rfl⟩ | ⟨rfl|rfl,rfl⟩ <;> linarith only [hz]

theorem med_poly {θ j z : ℝ} (h : strongTiers θ j) (hz : z ≤ 49/120) :
    let k := (13/20*θ+j*(49/120))
    let l := 3/10*θ
    0 ≤ k ∧ k ≤ 11/10 ∧ k*z-l ≤ 3/20 ∧ 2*k*z-l ≤ linW z := by
  intro k l
  have h1 : 0 ≤ k ∧ k ≤ 11/10 ∧ k*z-l ≤ 3/20 ∧ 3*(2*k-1/3)^2/32 ≤ l := by
    unfold k l
    rcases h with ⟨rfl|rfl,rfl⟩ | ⟨rfl|rfl,rfl⟩ <;>
      refine ⟨by norm_num,by norm_num,by linarith only [hz],by norm_num⟩
  refine ⟨h1.1,h1.2.1,h1.2.2.1,?_⟩
  unfold linW
  linarith only [h1.2.2.2,sq_nonneg (16*z-3*(2*k-1/3))]

theorem med_estimate {z x X k l : ℝ} (h : HighSpan z x X)
    (hk : 0 ≤ k) (h0 : k ≤ 11/10) (h1 : k*z-l ≤ 3/20)
    (h2 : 2*k*z-l ≤ linW z) (hl : l ≤ 1/2) (B : ℝ) :
    k*z*B^2-l*B ≤ 3/20*x + childPool z x X B := by
  have h3 : k*z ≤ 7/25+37/20*z^2 := by
    linarith only [mul_le_mul_of_nonneg_right h0 h.z0.le, sq_nonneg (37*z-11)]
  rcases le_total B 0 with hb|hb
  · have h4 : 1/2 ≤ 14/25*x + linW z := by
      unfold linW
      linarith only [h.low,sq_nonneg (400*z-59)]
    have hm : B^2 ≤ (B-X)^2 := by
      linarith only [mul_nonpos_of_nonpos_of_nonneg hb (show 0 ≤ X by linarith only [h.Xlo]),sq_nonneg X]
    unfold childPool
    rw [abs_of_nonpos (by linarith only [hb,h.x0] : B-x ≤ 0)]
    linarith only [mul_le_mul_of_nonneg_right h3 (sq_nonneg B),mul_le_mul_of_nonneg_left hm (sq_nonneg z),
      mul_nonneg (linW_nonneg h.z0.le) h.x0, h.x0,
      mul_le_mul_of_nonpos_right (hl.trans h4) hb, sq_nonneg x]
  rcases le_total B x with hB|hB
  · have hu : k*z*B-l ≤ 3/20 := by
      linarith only [h1,mul_le_mul_of_nonneg_left (hB.trans h.top) (mul_nonneg hk h.z0.le)]
    linarith only [mul_le_mul_of_nonneg_right hu hb,hB,childPool_nn h.z0.le x X B]
  have hm : (B-x)^2 ≤ (B-X)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hB) (by linarith only [h.Xx]) 2
  have hl' : 2*k*z*x-l ≤ linW z := by
    linarith only [h2,mul_le_mul_of_nonneg_left h.top (mul_nonneg hk h.z0.le)]
  have hu : k*z*x-l ≤ 3/20 := by
    linarith only [h1,mul_le_mul_of_nonneg_left h.top (mul_nonneg hk h.z0.le)]
  unfold childPool
  rw [abs_of_nonneg (sub_nonneg.mpr hB)]
  linarith only [mul_le_mul_of_nonneg_right h3 (sq_nonneg (B-x)), mul_le_mul_of_nonneg_left hm (sq_nonneg z),
    mul_le_mul_of_nonneg_right hl' (sub_nonneg.mpr hB),mul_le_mul_of_nonneg_right hu h.x0]

theorem med_bill {z x X θ j : ℝ} (h : HighSpan z x X)
    (ht : strongTiers θ j) (B : ℝ) :
    (13/20*θ*z+j*z^2)*B^2-3/10*θ*B ≤ 3/20*x + childPool z x X B := by
  obtain ⟨h1,h2,h3,h4⟩ := med_poly ht h.zq
  have hh : 3/10*θ ≤ 1/2 := by linarith only [(tiers ht).2.1]
  have h5 := med_estimate h h1 h2 h3 h4 hh B
  have h6 := mul_le_mul_of_nonneg_left h.zq (mul_nonneg (tiers ht).2.2.1 h.z0.le)
  linarith only [h5, mul_le_mul_of_nonneg_right h6 (sq_nonneg B)]

end Arbor.Reflect
end
end

section
noncomputable section
namespace Arbor.Reflect
open GlobalTree BridgeLemmas

def rpConst (z u θ : ℝ) :=
  -(u^2/2) + θ*(-(1-u)+3/10*(1-u)+(1+z*(1-25*u/6)^2)/7)

def rpLin (z u θ : ℝ) := θ-u-25*θ*z/21*(1-25*u/6)
def rpQuad (z θ : ℝ) := -(1/2)+625*θ*z/252

variable {u z θ j : ℝ}

theorem rpLin_low (hu : 0 ≤ u) (hu' : u ≤ z) (hzq : z ≤ 49/120) :
    0 ≤ rpLin z u (1/2) := by
  unfold rpLin
  linarith only [hzq,mul_le_mul_of_nonneg_right hu' hu,sq_nonneg (625*u-126)]

theorem rpLin_nn (hu : 0 ≤ u) (hu' : u ≤ z) (hzq : z ≤ 49/120) (ht : 1/2 ≤ θ) :
    0 ≤ rpLin z u θ := by
  have h0 : 0 ≤ 1-25*z/21*(1-25*u/6) := by
    linarith only [hzq,mul_nonneg (hu.trans hu') hu]
  have h1 := rpLin_low hu hu' hzq
  unfold rpLin at *
  linarith only [h1,mul_nonneg (sub_nonneg.mpr ht) h0]

theorem rpLin_up (hu : 0 ≤ u) (hu' : u ≤ z) (hzq : z ≤ 49/120)
    (ht : 0 ≤ θ) (ht' : θ ≤ 1) :
    rpLin z u θ ≤ θ := by
  unfold rpLin
  linarith only [mul_le_mul_of_nonneg_right hzq (mul_nonneg ht hu),
    mul_le_mul_of_nonneg_left hu' ht, mul_le_mul_of_nonneg_right ht' hu,hu]

theorem rpLin_max (hu : 0 ≤ u) (hu' : u ≤ z) (hzq : z ≤ 49/120) :
    rpLin z u (33/20) ≤ 2 := by
  unfold rpLin
  linarith only [mul_le_mul_of_nonneg_right hzq hu,hu',hzq]

theorem rpQuad_max (hz : 0 < z) (hzq : z ≤ 49/120) (ht : θ ≤ 33/20) :
    rpQuad z θ ≤ 121/50 := by
  unfold rpQuad
  linarith only [mul_le_mul_of_nonneg_right ht hz.le,hzq]

theorem rp_square (hu : 0 ≤ u) (hu' : u ≤ 49/120) : (1-25*u/6)^2 ≤ 1-u := by
  linarith only [hu,mul_le_mul_of_nonneg_left hu' hu]

theorem rp_half (v : Entry) (hu : 0 ≤ u) (hu' : u ≤ z) (hzq : z ≤ 49/120) :
    rpConst z u (1/2) + bonus v (1/2) + 7/25*(1-u)*0 ≤
      -rho0 z*(1-u)+9/20*z^2*(1-u)^2 := by
  rw [show bonus v (1/2) = 0 by norm_num [bonus]]
  have hy : 0 ≤ 1-u := by linarith only [hu',hzq]
  have hbase : rpConst (1/5) u (1/2) ≤ -(13/50)*(1-u) := by
    unfold rpConst
    linarith only [hu,sq_nonneg u]
  have hsq := mul_nonneg (sq_nonneg z) (sq_nonneg (1-u))
  unfold rpConst at *
  rcases le_total z (1/5) with hz|hz
  · linarith only [hbase,hsq,mul_le_mul_of_nonneg_right (rho1 z) hy,
      mul_le_mul_of_nonneg_right hz (sq_nonneg (1-25*u/6))]
  · have hm : (1-25*u/6)^2 ≤ 1-u := rp_square hu (hu'.trans hzq)
    linarith only [hbase,hsq,mul_le_mul_of_nonneg_right (rho2 z) hy,
      mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hz),mul_nonneg (sub_nonneg.mpr hz) hy]

theorem rp_one (v : Entry) (hu : 0 ≤ u) (hu' : u ≤ z) (hzq : z ≤ 49/120) :
    rpConst z u 1 + bonus v 1 + 7/25*(1-u)*(1/2) ≤
      -rho0 z*(1-u)+9/20*z^2*(1-u)^2 := by
  have hy : 0 ≤ 1-u := by linarith only [hu',hzq]
  have hsq := mul_le_mul_of_nonneg_left (rp_square hu (hu'.trans hzq)) (hu.trans hu')
  unfold rpConst
  linarith only [mul_le_mul_of_nonneg_right (rho1 z) hy, max_bonus (v := v) 1, hsq,
    sq_nonneg (u-3/10), sq_nonneg (63*z*(1-u)-10)]

theorem rp_three (v : Entry) (hu : 0 ≤ u) (hu' : u ≤ z) (hzq : z ≤ 49/120) :
    rpConst z u (3/4) + bonus v (3/4) + 7/25*(1-u)*(1/4) ≤
      -rho0 z*(1-u)+9/20*z^2*(1-u)^2 := by
  rw [show bonus v (3/4) = 0 by norm_num [bonus]]
  have hy : 0 ≤ 1-u := by linarith only [hu',hzq]
  have hsq : z*(1-25*u/6)^2 ≤ 49/120 :=
    (mul_le_of_le_one_right (hu.trans hu') ((rp_square hu (hu'.trans hzq)).trans
       (by linarith only [hu]))).trans hzq
  unfold rpConst
  linarith only [mul_le_mul_of_nonneg_right (rho1 z) hy,hsq,
    sq_nonneg (u-195/1000),mul_nonneg (sq_nonneg z) (sq_nonneg (1-u))]

theorem rp_full (v : Entry) (hu : 0 ≤ u) (hu' : u ≤ z) (hzq : z ≤ 49/120) :
    rpConst z u (33/20) + bonus v (33/20) + 7/25*(1-u)*(3/2) ≤
      -rho0 z*(1-u)+9/20*z^2*(1-u)^2 := by
  rw [show bonus v (33/20) = 0 by norm_num [bonus]]
  have hy : 0 ≤ 1-u := by linarith only [hu',hzq]
  have hsq : z*(1-25*u/6)^2 ≤ 49/120 :=
    (mul_le_of_le_one_right (hu.trans hu') ((rp_square hu (hu'.trans hzq)).trans
       (by linarith only [hu]))).trans hzq
  unfold rpConst
  linarith only [mul_le_mul_of_nonneg_right (rho1 z) hy,hsq,
    sq_nonneg (u-475/1000),mul_nonneg (sq_nonneg z) (sq_nonneg (1-u))]

theorem rp_top (v : Entry) (hu : 0 ≤ u) (hu' : u ≤ z) (hz : 0 < z) (hzq : z ≤ 49/120)
    (ht : strongTiers θ j) (e : ℝ) :
    rpConst z u θ-rpLin z u θ*e+rpQuad z θ*e^2+bonus v θ+7/25*e^2+49/200*max 0 e ≤
    Fund.M z 1 (1-u) e + 27/10*e^2 := by
  have hy : 0 ≤ 1-u := by linarith only [hu',hzq]
  have h0 := rpLin_nn hu hu' hzq (tiers ht).1
  have hk := rpQuad_max hz hzq (tiers ht).2.1
  rcases ht with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
  · exact point_top hy h0 (by linarith only [rpLin_up hu hu' hzq (θ:=1/2) (by norm_num) (by norm_num)])
      le_rfl (by norm_num) hk (rp_half v hu hu' hzq)
  · exact point_top hy h0 (by linarith only [rpLin_max hu hu' hzq])
      (by norm_num) le_rfl hk (rp_full v hu hu' hzq)
  · exact point_top hy h0 (by linarith only [rpLin_up hu hu' hzq (θ:=3/4) (by norm_num) (by norm_num)])
      (by norm_num) (by norm_num) hk (rp_three v hu hu' hzq)
  · exact point_top hy h0 (by linarith only [rpLin_up hu hu' hzq (θ:=1) (by norm_num) (by norm_num)])
      (by norm_num) (by norm_num) hk (rp_one v hu hu' hzq)

end Arbor.Reflect
end
end

section
noncomputable section
namespace Arbor.Reflect

variable {W : Type*} [Fintype W] [Nonempty W] {A : W → W → Prop} {sp : SpeSplit A (bias A)}
  {n : ℕ} {s t : Fin n → Bool} {c : Fin n → Chart} {v : Entry} {i j k : Fin n}
  {m l : ℝ}

def en (v w : Entry) (z : ℝ) := v.b z^2+z*w.b z^2

def sh (v w : Entry) (z : ℝ) := (z*w.b z-1/5)^2+z*v.b z^2

def rCost (H μ S l : ℝ) : ℝ :=
  if 0 ≤ l then
    if H ≤ 2*μ then min (H/2) S else H/2
  else
    min (H/2+(-l)/2) (min (26/33*H+13/33*(-l)) (3/5*H+13/33*(-l)+max 0 (-μ)/2))

def rM (m l : ℝ) := m + max (-l) 0 - max l 0 / 2
def rL (I : (ℝ → ℝ) → ℝ) (v w : Entry) (l : ℝ) :=
  I v.b - rCost (I (en v w)) (I w.b) (I (sh v w)) l

theorem rCost_nn {H S : ℝ} (hH : 0 ≤ H) (hS : 0 ≤ S) (μ l : ℝ) : 0 ≤ rCost H μ S l := by
  have h0 := le_max_left (0:ℝ) (-μ)
  unfold rCost
  split_ifs with h
  · exact le_min (by positivity) hS
  · positivity
  · exact le_min (by linarith) (le_min (by linarith) (by linarith))

omit [Nonempty W] in
theorem rL_le (sp : SpeSplit A (bias A)) (v w : Entry) (l : ℝ) :
    rL sp.moment v w l ≤ sp.moment v.b := by
  apply sub_le_self
  refine rCost_nn (sp.moment_nonneg ?_) (sp.moment_nonneg ?_) _ _
  · intro z hz
    exact add_nonneg (sq_nonneg _) (mul_nonneg hz.1 (sq_nonneg _))
  · intro z hz
    exact add_nonneg (sq_nonneg _) (mul_nonneg hz.1 (sq_nonneg _))

theorem rCost_bound {g : W → ℝ} (hg : l ≤ -avg g) (b : Bool) (x : W) :
    step (skew A) b (resid A g (max (-l) 0)) x ≤
      rCost (dot g g) (-avg g) (avg (fun y => (act (skew A) g y+(1/5:ℝ)*bias A y)^2)) l := by
  unfold rCost
  split_ifs with h hm
  · rw [max_eq_right (neg_nonpos.mpr h)]
    exact le_min (resid_zero_of_mean A b hm x) (resid_shift_of_mean A b hm x)
  · rw [max_eq_right (neg_nonpos.mpr h)]
    exact resid_zero_nonpos_avg A b (by linarith only [hg,h]) x
  · have hl := neg_nonneg.mpr (not_le.mp h).le
    have ha : avg g ≤ -l := by linarith only [hg]
    rw [max_eq_left hl,neg_neg]
    exact le_min (resid_half A b hl ha x)
      (le_min (resid_low A b hl ha x) (resid_high A b g hl x))

omit [Nonempty W] in
theorem shift_avg (sp : SpeSplit A (bias A)) (v w : Entry) :
    avg (fun y => (act (skew A) (sp.pair v.b w.b) y+(1/5:ℝ)*bias A y)^2) =
    sp.moment (sh v w) := by
  let r := fun z : ℝ => -z * w.b z
  have h : (fun y => act (skew A) (sp.pair v.b w.b) y + (1/5:ℝ)*bias A y) =
      sp.pair (fun z => r z + (1/5:ℝ)*1) (fun z => v.b z + (1/5:ℝ)*0) := by
    rw [sp.act_pair,sp.pair_add,sp.pair_smul,sp.pair_one_zero]
    rfl
  have h1 := sp.sq_pair (fun z => r z + (1/5:ℝ)*1) (fun z => v.b z + (1/5:ℝ)*0)
  rw [← h] at h1
  refine h1.trans (congrArg sp.moment ?_)
  funext z
  unfold sh r
  ring

theorem reflect_scalar {d z y : ℝ} (hd : 0 ≤ d) (hr : |z+y/2-1| ≤ 1-l/2) :
    Real.exp m * d * (z+(y-l)/2)^2 ≤ Real.exp (rM m l) *
      (Real.exp (-(max (-l) 0)) * d * (z+(y+max (-l) 0)/2)^2) := by
  unfold rM
  rcases le_total l 0 with h|h
  · rw [max_eq_left (neg_nonneg.mpr h),max_eq_right h,zero_div,sub_zero,
      Real.exp_add,neg_neg,← sub_eq_add_neg y]
    have he : Real.exp (-l) * Real.exp l = 1 := by rw [← Real.exp_add, neg_add_cancel,Real.exp_zero]
    linarith only [congrArg (fun r => r * (Real.exp m * d * (z+(y-l)/2)^2)) he]
  · have hr' := linear_reserve hr (by linarith only [h])
    have hs : (z+(y-l)/2)^2 ≤ (Real.exp (-(l/2)/2) * (z+y/2))^2 := by
      have h0 : 0 ≤ z+(y-l)/2 := by linarith only [(abs_le.mp hr).1]
      apply pow_le_pow_left₀ h0 _ 2
      linarith only [hr']
    rw [mul_pow, sq (Real.exp _),← Real.exp_add,show -(l/2)/2 + -(l/2)/2 = -l/2 by ring] at hs
    rw [max_eq_right (neg_nonpos.mpr h), max_eq_left h, add_zero, neg_zero,
      Real.exp_zero,one_mul,add_zero,sub_eq_add_neg m, Real.exp_add, ← neg_div]
    linarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg (Real.exp_pos m).le hd)]

theorem Mirror.r_bound (h : Mirror s t c v i j k) (hi : Duo sp (c i) m l)
    (hj : Duo sp (c j) 0 0) (hk : Duo sp (c k) 0 0) (hl : l ≤ sp.moment (c i).entry.b) :
    Bound A (msg (skew A) (Chart.node n s t c v).signed) (rM m l)
      (sp.pair v.a v.b) (rL sp.moment v (c i).entry l) := by
  let w := (c i).entry
  let g := sp.pair v.b w.b
  let L := sp.pair v.a v.b
  have hp (y : W) : msg (skew A) (Chart.node n s t c v).signed y ≤
      Real.exp (rM m l) * ((1 + L y) + resid A g (max (-l) 0) y) := by
    obtain ⟨h0,h1⟩ := h.rhs hi hj hk y
    refine (h0.trans (reflect_scalar (D_nn A y) h1)).trans_eq ?_
    have ht : T A y + act (skew A) g y = 1 + L y :=
      spectral_T (v := v) (u := w) sp h.row_eq y
    unfold resid
    rw [ht, add_sub_cancel]
  have hg : l ≤ -avg g := by
    unfold g
    rw [sp.avg_pair,neg_neg]
    exact hl
  intro b x
  have hc := rCost_bound (A := A) hg b x
  unfold g at hc
  rw [dot_self,sp.sq_pair,sp.avg_pair,neg_neg,shift_avg] at hc
  refine (step_order A b hp x).trans ?_
  rw [row_mul,row_add,response_linear]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  unfold rL L
  rw [sp.avg_pair]
  unfold en
  exact le_trans (add_le_add le_rfl hc) (le_of_eq (by ring))

theorem Mirror.r_duo (h : Mirror s t c v i j k) (hi : Duo sp (c i) m l)
    (hj : Duo sp (c j) 0 0) (hk : Duo sp (c k) 0 0) (hl : l ≤ sp.moment (c i).entry.b) :
    Duo sp (Chart.node n s t c v) (rM m l) (rL sp.moment v (c i).entry l) := by
  refine ⟨h.r_bound hi hj hk hl,?_⟩
  have he := h.r_bound hi.swap hj.swap hk.swap (by rw [sp.opposite_moment]; exact hl)
  rw [show sp.opposite.moment = sp.moment by exact funext sp.opposite_moment] at he
  exact he

end Arbor.Reflect
end
end

section
noncomputable section
namespace Arbor.Reflect
open GlobalTree

def phi (θ j t : ℝ) := θ * (t-1/5)^2+j*t^2

theorem phi_small {θ j t : ℝ} (ht : strongTiers θ j) (hl : 0 ≤ t) (hu : t ≤ 1/8) :
    phi θ j t ≤ 33/500 := by
  unfold phi
  rcases ht with ⟨rfl|rfl,rfl⟩ | ⟨rfl|rfl,rfl⟩ <;>
    linarith only [hl,mul_nonneg hl (sub_nonneg.mpr hu)]

theorem phi_main {z x X θ j : ℝ} (h : HighSpan z x X) (ht : strongTiers θ j) :
    phi θ j (z*x) ≤ 3/20*x := by
  let t := z*x
  have h0 : 0 ≤ t := mul_nonneg h.z0.le h.x0
  have h1 : t ≤ (49/120)*x := mul_le_mul_of_nonneg_right h.zq h.x0
  have h2 : t ≤ 49/120 := by linarith only [h1,h.top]
  have h3 : x ≥ 1-120*t/11 := by
    have hx : 11/60 ≤ x := h.Xlo.trans h.Xx
    unfold t
    linarith only [h.low,mul_le_mul_of_nonneg_left hx h.z0.le]
  change phi θ j t ≤ _
  unfold phi
  rcases le_total t (11/60*(49/120)) with hv|hv
  · have h4 := mul_nonneg h0 (sub_nonneg.mpr hv)
    rcases ht with ⟨rfl|rfl,rfl⟩ | ⟨rfl|rfl,rfl⟩ <;>
      linarith only [h4,h3,hv,h0]
  · have h4 := mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr h2)
    rcases ht with ⟨rfl|rfl,rfl⟩ | ⟨rfl|rfl,rfl⟩ <;>
      linarith only [h4,h1,hv,h2]

theorem phi_linear {z x X θ j : ℝ} (h : HighSpan z x X) (ht : strongTiers θ j) :
    let c := 2*(θ+j)*z*x-2/5*θ;
    -(33/50) ≤ c ∧ c*z ≤ linW z ∧ θ+j ≤ 33/20 := by
  intro c
  have hx := mul_le_mul_of_nonneg_left h.top h.z0.le
  have hp := mul_nonneg h.z0.le h.x0
  have h0 := (tiers ht).1
  have h1 := (tiers ht).2.1
  have h2 := (tiers ht).2.2.1
  have hc : c ≤ 1/3+8*z/3 := by
    unfold c
    rcases ht with ⟨rfl|rfl,rfl⟩ | ⟨rfl|rfl,rfl⟩ <;>
      linarith only [hx,h.zq,h.z0]
  refine ⟨?_,?_,?_⟩
  · unfold c
    linarith only [h1,mul_nonneg (show 0 ≤ θ+j by linarith only [h0,h2]) hp]
  · unfold linW
    linarith only [mul_le_mul_of_nonneg_right hc h.z0.le]
  · rcases ht with ⟨rfl|rfl,rfl⟩ | ⟨rfl|rfl,rfl⟩ <;> norm_num

theorem large_bill {z x X θ j : ℝ} (h : HighSpan z x X) (ht : strongTiers θ j) (B : ℝ) :
    θ*(z*B-1/5)^2+j*z^2*B^2 ≤ 3/20*x + childPool z x X B := by
  let e := B-x
  let c := 2*(θ+j)*z*x-2/5*θ
  have he : θ*(z*B-1/5)^2+j*z^2*B^2 = phi θ j (z*x) + c*z*e+(θ+j)*z^2*e^2 := by
    unfold phi c e
    ring
  have hc : -(33/50) ≤ c ∧ c*z ≤ linW z ∧ θ+j ≤ 33/20 := phi_linear h ht
  rw [he]
  refine le_trans (b := 3/20*x + (7/25*e^2 + linW z*|e|)) ?_ ?_
  · have hv : (θ+j)*z^2 ≤ (7/25:ℝ) := by
      linarith only [mul_le_mul_of_nonneg_right hc.2.2 (sq_nonneg z), pow_le_pow_left₀ h.z0.le h.zq 2]
    have hphi := phi_main h ht
    rcases le_total 0 e with he0|he0
    · rw [abs_of_nonneg he0]
      linarith only [mul_le_mul_of_nonneg_right hc.2.1 he0, hphi, mul_le_mul_of_nonneg_right hv (sq_nonneg e)]
    rw [abs_of_nonpos he0]
    rcases le_total (1/8) z with hz|hz
    · have hm : -linW z ≤ c*z := by
        unfold linW
        linarith only [mul_le_mul_of_nonneg_right hc.1 h.z0.le,mul_le_mul_of_nonneg_right hz h.z0.le,h.z0]
      linarith only [mul_le_mul_of_nonpos_right hm he0, hphi, mul_le_mul_of_nonneg_right hv (sq_nonneg e)]
    · have hm : -(1/10) ≤ c*z := by
        linarith only [mul_le_mul_of_nonneg_right hc.1 h.z0.le,hz]
      have hp := phi_small ht (mul_nonneg h.z0.le h.x0)
        ((mul_le_of_le_one_right h.z0.le h.top).trans hz)
      have hq : (θ+j)*z^2 ≤ (2/25:ℝ) := by
        linarith only [mul_le_mul_of_nonneg_right hc.2.2 (sq_nonneg z), pow_le_pow_left₀ h.z0.le hz 2]
      linarith only [h.low,hz,mul_le_mul_of_nonpos_right hm he0,hp,mul_le_mul_of_nonneg_right hq (sq_nonneg e),
        sq_nonneg (e+1/4),mul_nonpos_of_nonneg_of_nonpos (linW_nonneg h.z0.le) he0]
  · unfold childPool e
    linarith only [mul_nonneg (sq_nonneg z) (sq_nonneg (B-X))]

end Arbor.Reflect
end
end

section
noncomputable section
namespace Arbor.Reflect
open GlobalTree

variable {W : Type*} [Fintype W] {A : W → W → Prop} {sp : SpeSplit A (bias A)}
  {v w : Entry} {m l cap θ j ν τ : ℝ} {z : ℝ}

def permitN (θ ν : ℝ) : Prop :=
  0 ≤ ν ∧ ν ≤ 13/10 ∧
  ((θ = 1/2 ∧ ν ≤ 13/40) ∨ (3/4 ≤ θ ∧ θ ≤ 1 ∧ ν ≤ 13/20) ∨ θ = 33/20)

theorem permit_mid (ht : strongTiers θ j) : permitN θ (13/20*θ) := by
  unfold permitN
  rcases ht with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩ <;> norm_num

theorem permit_half (ht : strongTiers θ j) : permitN θ (θ/2) := by
  unfold permitN
  rcases ht with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩ <;> norm_num

theorem low_line (hw : Chart.cond w) (hc : w.b 0 = 0) :
    0 ≤ w.d ∧ w.d ≤ 1 ∧ w.b Fund.q = Fund.q*w.d ∧ ∀ z, w.x z = z*w.d := by
  have hx := endpoint_slope w.b
  rw [hc,zero_add] at hx
  rcases range_of_inside hw.2 with ⟨_,hd,hu⟩|⟨h1,_,_⟩
  · exact ⟨hd,hu,hx,fun z => by simp [Entry.x,Jet.line,hc,Entry.d]⟩
  exact (zero_ne_one (hc.symm.trans h1)).elim

theorem high_line (hw : Chart.cond w) (hc : w.b 0 = 1) (hz : 0 < z) (hu : z ≤ Fund.q) :
    HighSpan z (w.x z) (w.b Fund.q) := by
  have hx : w.b Fund.q = 1+Fund.q*w.d := by
    have h := endpoint_slope w.b
    rw [hc] at h
    exact h
  have he : w.x z = 1+z*w.d := by simp [Entry.x,Jet.line,hc,Entry.d]
  have hd : -2 ≤ w.d ∧ w.d ≤ 0 := by
    rcases range_of_inside hw.2 with ⟨h0,_,_⟩|⟨_,hd,hu⟩
    · exact (zero_ne_one (h0.symm.trans hc)).elim
    exact ⟨hd,hu⟩
  refine ⟨hz,hu,?_,?_,?_,?_⟩
  · rw [hx]
    unfold Fund.q
    linarith only [hd.1]
  · rw [hx,he]
    linarith only [mul_le_mul_of_nonpos_right hu hd.2]
  · rw [he]
    linarith only [mul_le_mul_of_nonneg_left hd.1 hz.le]
  · rw [he]
    linarith only [mul_nonpos_of_nonneg_of_nonpos hz.le hd.2]

theorem rPoint (ht : strongTiers θ j) (hn : permitN θ ν)
    (hb : v.b 0 = 0) (hv : tight v) (ha : v.a = fun z => 1-z*w.b z)
    (hz : 0 < z) (hu : z ≤ Fund.q) {L : ℝ}
    (he : L + j*z^2*(w.b z)^2 ≤ ν*(v.b z)^2 + 3/10*τ*w.x z +
      childPool z (w.x z) (w.b Fund.q) (w.b z)) :
    L + claim v θ j z ≤ θ*v.b z + bank v w z + rates w τ 0 z := by
  obtain ⟨hy,hy'⟩ := hv.low hb hz.le
  have hh := low_top hz hu hy hy' (v.e z) (tiers ht).1 (tiers ht).2.1 hn.1 hn.2.1 hn.2.2
  rw [show v.x z+v.e z = v.b z by unfold Entry.e; ring] at hh
  have hb0 : bonus v θ = 0 := by simp [bonus,hb]
  unfold claim rates outNeg bank
  rw [hb0,row_J ha,row_F ha]
  unfold Entry.M
  rw [hb]
  unfold childPool at he
  simp only [Entry.e] at *
  linarith only [he,hh]

theorem rFinal (ht : strongTiers θ j) (hn : permitN θ ν)
    (hb : v.b 0 = 0) (hv : tight v) (ha : v.a = fun z => 1-z*w.b z)
    (hp : Pay sp m l cap τ (rates w τ 0)) {L : ℝ → ℝ}
    (hc : rM m l + θ*rCost (sp.moment (en v w)) (sp.moment w.b) (sp.moment (sh v w)) l ≤
      m-τ*l + sp.moment L)
    (he : ∀ z, 0 < z → z ≤ Fund.q → L z + j*z^2*(w.b z)^2 ≤ ν*(v.b z)^2 + 3/10*τ*w.x z +
      childPool z (w.x z) (w.b Fund.q) (w.b z)) :
    Pay sp (rM m l) (rL sp.moment v w l) (cap + sp.moment (bank v w)) θ (claim v θ j) := by
  have he' : sp.moment (fun z => L z + claim v θ j z) ≤
      sp.moment (fun z => θ*v.b z+bank v w z+rates w τ 0 z) :=
    Fund.moment_mono_pos sp (fun z hz hu => rPoint ht hn hb hv ha hz hu (he z hz hu))
  rw [sp.moment_add,sp.moment_add,sp.moment_add,sp.moment_smul] at he'
  unfold Pay rL
  unfold Pay at hp
  linarith only [hc,hp,he']

theorem rFinalLinear (ht : strongTiers θ j) (hn : permitN θ ν)
    (hb : v.b 0 = 0) (hv : tight v) (ha : v.a = fun z => 1-z*w.b z)
    (hp : Pay sp m l cap τ (rates w τ 0)) {r : ℝ}
    (hc : rM m l + θ*rCost (sp.moment (en v w)) (sp.moment w.b) (sp.moment (sh v w)) l ≤
      m-τ*l + (ν*sp.moment (en v w) - r*sp.moment w.b))
    (he : ∀ z, 0 < z → z ≤ Fund.q → (ν*z+j*z^2)*(w.b z)^2 - r*w.b z ≤ 3/10*τ*w.x z +
      childPool z (w.x z) (w.b Fund.q) (w.b z)) :
    Pay sp (rM m l) (rL sp.moment v w l) (cap + sp.moment (bank v w)) θ (claim v θ j) := by
  rw [← sp.moment_smul,← sp.moment_smul,← sp.moment_sub] at hc
  refine rFinal ht hn hb hv ha hp hc ?_
  intro z hz hu
  unfold en
  linarith only [he z hz hu]

end Arbor.Reflect
end
end

section
noncomputable section
namespace Arbor.Reflect
open GlobalTree

variable {W : Type*} [Fintype W] {A : W → W → Prop} {sp : SpeSplit A (bias A)}
  {v w : Entry} {m l cap θ j ν τ : ℝ} {z : ℝ}

theorem rCost_nonnegL {H μ S : ℝ} (hl : 0 ≤ l) :
    rCost H μ S l ≤ H/2 := by
  rw [rCost,ite_eq_left hl]
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem rCost_shift {H μ S : ℝ} (hl : 0 ≤ l) (hH : H ≤ 2*μ) :
    rCost H μ S l ≤ S := by
  rw [rCost,ite_eq_left hl,ite_eq_left hH]
  exact min_le_right _ _

theorem rM_nonnegL (hl : 0 ≤ l) (m : ℝ) : rM m l = m-l/2 := by
  rw [rM,max_eq_right (neg_nonpos.mpr hl),max_eq_left hl,add_zero]

theorem rM_negL (hl : l < 0) (m : ℝ) : rM m l = m-l := by
  rw [rM,max_eq_left (neg_nonneg.mpr hl.le),max_eq_right hl.le]
  ring

theorem low_basic {z : ℝ} (hz : 0 < z) (hu : z ≤ Fund.q) (hw : Chart.cond w)
    (hw0 : w.b 0 = 0) (hν : 0 ≤ ν) (hj : 0 ≤ j)
    {d : ℝ} (hD : ν+j*z ≤ d) (hD' : d ≤ 13/10)
    (hr : d*(49/120)^2 ≤ 3/10*τ) :
    (ν*z+j*z^2)*w.b z^2-0*w.b z ≤ 3/10*τ*w.x z +
      childPool z (w.x z) (w.b Fund.q) (w.b z) := by
  obtain ⟨hd,hd',he,hx⟩ := low_line hw hw0
  have hn : 0 ≤ ν+j*z := add_nonneg hν (mul_nonneg hj hz.le)
  have hq : (ν+j*z)*(49/120)^2 ≤ 3/10*τ :=
    (mul_le_mul_of_nonneg_right hD (sq_nonneg _)).trans hr
  have h := low_bill hz hu hd hd' hn (hD.trans hD') hq (w.b z)
  rw [hx, he]
  linarith only [h]

theorem rPositive (ht : strongTiers θ j) (hw : Chart.cond w) (hl : 0 ≤ l)
    (hb : v.b 0 = 0) (hv : tight v) (ha : v.a = fun z => 1-z*w.b z)
    (hp : Pay sp m l cap (1/2) (rates w (1/2) 0)) :
    Pay sp (rM m l) (rL sp.moment v w l) (cap + sp.moment (bank v w)) θ (claim v θ j) := by
  let H := sp.moment (en v w)
  let μ := sp.moment w.b
  let S := sp.moment (sh v w)
  have hn : 0 ≤ θ := by linarith only [(tiers ht).1]
  have hs := mul_le_mul_of_nonneg_left (rCost_nonnegL (H := H) (μ := μ) (S := S) hl) hn
  rcases hw.2.2.1 with hc|hc
  · refine rFinalLinear (r := 0) ht (permit_half ht) hb hv ha hp ?_ ?_
    · change rM m l + θ*rCost H μ S l ≤ m-1/2*l+(θ/2*H-0*μ)
      rw [rM_nonnegL hl]
      linarith only [hs]
    intro z hz hu
    exact low_basic hz hu hw hc (by linarith only [hn]) (tiers ht).2.2.1
      (tier_low ht hu) (by norm_num) (by norm_num)
  by_cases hH : H ≤ 2*μ
  · refine rFinal (L := fun z => θ*sh v w z) ht (permit_half ht) hb hv ha hp ?_ ?_
    · rw [sp.moment_smul,rM_nonnegL hl]
      have ht' := mul_le_mul_of_nonneg_left (rCost_shift (S := S) hl hH) hn
      change m-l/2 + θ*rCost H μ S l ≤ m-1/2*l+θ*S
      linarith only [ht']
    intro z hz hu
    have h0 := large_bill (high_line hw hc hz hu) ht (w.b z)
    unfold sh
    linarith only [h0, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show z ≤ 1/2 by unfold Fund.q at hu; linarith only [hu]) hn) (sq_nonneg (v.b z))]
  refine rFinalLinear (r := 3/10*θ) ht (permit_mid ht) hb hv ha hp ?_ ?_
  · change rM m l + θ*rCost H μ S l ≤ m-1/2*l+(13/20*θ*H-3/10*θ*μ)
    rw [rM_nonnegL hl]
    linarith only [hs,mul_le_mul_of_nonneg_left (not_le.mp hH).le hn]
  intro z hz hu
  have h0 := med_bill (high_line hw hc hz hu) ht (w.b z)
  linarith only [h0]

end Arbor.Reflect
end
end

section
noncomputable section
namespace Arbor.Reflect
open GlobalTree

variable {W : Type*} [Fintype W] {A : W → W → Prop} {sp : SpeSplit A (bias A)}
  {v w : Entry} {m l cap θ j ν : ℝ}

theorem rCost_negL {H μ S : ℝ} (hl : l < 0) :
    rCost H μ S l ≤ H/2+(-l)/2 ∧
    rCost H μ S l ≤ 26/33*H+13/33*(-l) ∧
    rCost H μ S l ≤ 3/5*H+13/33*(-l)+max 0 (-μ)/2 := by
  rw [rCost,ite_eq_right (not_le.mpr hl)]
  exact ⟨min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

theorem high_basic {z : ℝ} (hz : 0 < z) (hu : z ≤ Fund.q) (hw : Chart.cond w)
    (hw1 : w.b 0 = 1) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 33/40)
    (hν : ν+j*z ≤ 99/100) :
    (ν*z+j*z^2)*w.b z^2-r*w.b z ≤ 3/10*(33/20)*w.x z +
      childPool z (w.x z) (w.b Fund.q) (w.b z) := by
  have h := high_neg (high_line hw hw1 hz hu) hr hr' (w.b z)
  linarith only [h,mul_le_mul_of_nonneg_right hν (mul_nonneg hz.le (sq_nonneg (w.b z)))]

theorem rNegative (ht : strongTiers θ j) (hw : Chart.cond w) (hl : l < 0)
    (hb : v.b 0 = 0) (hv : tight v) (ha : v.a = fun z => 1-z*w.b z)
    (hp : Pay sp m l cap (33/20) (rates w (33/20) 0)) :
    Pay sp (rM m l) (rL sp.moment v w l) (cap + sp.moment (bank v w)) θ (claim v θ j) := by
  let H := sp.moment (en v w)
  let μ := sp.moment w.b
  let S := sp.moment (sh v w)
  have hn : 0 ≤ θ := by linarith only [(tiers ht).1]
  obtain ⟨h1,h2,h3⟩ := rCost_negL (H := H) (μ := μ) (S := S) hl
  by_cases hθ : θ ≤ 1
  · refine rFinalLinear (r := 0) ht (permit_half ht) hb hv ha hp ?_ ?_
    · change rM m l + θ*rCost H μ S l ≤ m-33/20*l+(θ/2*H-0*μ)
      rw [rM_negL hl]
      linarith only [mul_le_mul_of_nonneg_left h1 hn,mul_le_mul_of_nonpos_right hθ hl.le,hl]
    intro z hz hu
    rcases hw.2.2.1 with h0|h0
    · exact low_basic hz hu hw h0 (by linarith only [hn]) (tiers ht).2.2.1
        (tier_low ht hu) (by norm_num) (by norm_num)
    exact high_basic hz hu hw h0 le_rfl (by norm_num) (by linarith only [tier_low ht hu])
  obtain ⟨rfl,rfl⟩ : θ = 33/20 ∧ j = 0 := by
    rcases ht with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩ <;> norm_num at hθ
    norm_num
  rcases hw.2.2.1 with h0|h0
  · refine rFinalLinear (r := 0) (ν := 13/10) ht (by norm_num [permitN]) hb hv ha hp ?_ ?_
    · change rM m l + 33/20*rCost H μ S l ≤ m-33/20*l+(13/10*H-0*μ)
      rw [rM_negL hl]
      linarith only [h2]
    intro z hz hu
    exact low_basic hz hu hw h0 (by norm_num) le_rfl (d := 13/10) (by norm_num)
      le_rfl (by norm_num)
  let r : ℝ := if μ ≤ 0 then 33/40 else 0
  have hr : 0 ≤ r ∧ r ≤ 33/40 ∧ 33/40 * max 0 (-μ) = -r * μ := by
    unfold r
    split
    next he => rw [max_eq_right (neg_nonneg.mpr he)]; exact ⟨by norm_num, le_rfl, by ring⟩
    next he => rw [max_eq_left (neg_nonpos.mpr (not_le.mp he).le)]; norm_num
  refine rFinalLinear (r := r) (ν := 99/100) ht (by norm_num [permitN]) hb hv ha hp ?_ ?_
  · change rM m l + 33/20*rCost H μ S l ≤ m-33/20*l+(99/100*H-r*μ)
    rw [rM_negL hl]
    linarith only [h3,hr.2.2]
  intro z hz hu
  exact high_basic hz hu hw h0 hr.1 hr.2.1 (by norm_num)

theorem rRates (hw : Chart.cond w) (hb : v.b 0 = 0) (hv : tight v)
    (ha : v.a = fun z => 1-z*w.b z)
    (hp : Pay sp m l cap (1/2) (rates w (1/2) 0))
    (hn : Pay sp m l cap (33/20) (rates w (33/20) 0)) :
    Rates sp v (rM m l) (rL sp.moment v w l) (cap + sp.moment (bank v w)) := by
  intro θ j ht
  rcases le_or_gt 0 l with hl|hl
  · exact rPositive ht hw hl hb hv ha hp
  exact rNegative ht hw hl hb hv ha hn

end Arbor.Reflect
end
end

section
noncomputable section
namespace Arbor.Reflect
open GlobalTree BridgeLemmas

variable {W : Type*} [Fintype W] {A : W → W → Prop} {sp : SpeSplit A (bias A)}
  {v w : Entry} {m l cap θ j ν : ℝ} {z : ℝ}

theorem muStar_cap (z : ℝ) : muStar z ≤ 447/1000 := by
  unfold muStar
  split_ifs <;> norm_num

theorem rLeaf_ineq (ht : strongTiers θ j) (hz : 0 < z) (hu : z ≤ Fund.q) :
    -(1/2:ℝ) + θ * (z-1/5)^2 + j*z^2 ≤ leafCap z := by
  have hq : z ≤ 49/120 := hu
  unfold leafCap
  by_cases hθ : θ ≤ 1
  · linarith only [muStar_cap z,mul_le_mul_of_nonneg_right hθ (sq_nonneg (z-1/5)),
      mul_le_mul_of_nonneg_right (tiers ht).2.2.2.1 (sq_nonneg z),
      mul_nonneg hz.le (sub_nonneg.mpr hq),hq]
  obtain ⟨rfl,rfl⟩ : θ = 33/20 ∧ j = 0 := by
    rcases ht with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩ <;> norm_num at hθ
    norm_num
  by_cases hh : z < 1/10
  · rw [muStar,ite_eq_left hh]
    linarith only [hz,mul_nonneg hz.le (sub_nonneg.mpr hh.le)]
  · linarith only [muStar_cap z,hq,not_lt.mp hh,
      mul_nonneg (sub_nonneg.mpr (not_lt.mp hh)) (sub_nonneg.mpr hq)]

theorem zero_col (hb : v.b = fun _ => 0) (ha : v.a = fun z => 1-z) (z : ℝ) :
    v.x z = 0 ∧ v.e z = 0 ∧ v.F z = 0 ∧ v.J z = z^2 ∧ v.M z = 0 := by
  have hx : v.x z = 0 := by simp [Entry.x,hb,Jet.line,Jet.slope]
  have he : v.e z = 0 := by rw [Entry.e,hb,hx,sub_self]
  refine ⟨hx,he,?_,?_,?_⟩
  · simp only [Entry.F,ha,Jet.line,Jet.slope]
    norm_num [Jet.q]
    ring
  · simp only [Entry.J,ha]
    ring
  · simp only [Entry.M,hb,Fund.M_low,hx,he]
    simp [Fund.templ]

theorem zero_bill (hb : v.b = fun _ => 0) (ha : v.a = fun z => 1-z)
    (hw : w.b = fun _ => 1) (θ j z : ℝ) :
    claim v θ j z = j*z^2 ∧ bank v w z = 0 := by
  obtain ⟨hx,he,hF,hJ,hM⟩ := zero_col hb ha z
  have he' : w.e z = 0 := by simp [Entry.e,Entry.x,Jet.line,Jet.slope,hw]
  simp [claim, rates, bonus, outNeg, bank, hb,hx,he,hF,hJ,hM,he']

theorem rLeaf_rates (hv : v.b = fun _ => 0) (ha : v.a = fun z => 1-z)
    (hw : w.b = fun _ => 1) (hc : sp.moment leafCap ≤ cap) :
    let L := sp.moment (fun _ => 1)
    Rates sp v (rM 0 L) (rL sp.moment v w L) (cap + sp.moment (bank v w)) := by
  intro L θ j ht
  have hu : 0 ≤ L := sp.moment_nonneg fun _ _ => zero_le_one
  have hH : sp.moment (en v w) ≤ 2*sp.moment w.b := by
    rw [← sp.moment_smul]
    apply Fund.moment_mono_pos
    intro z _ hz
    have hq : z ≤ 49/120 := hz
    simp only [en,hv,hw]
    linarith only [hq]
  have hN := mul_le_mul_of_nonneg_left (rCost_shift (S := sp.moment (sh v w)) hu hH)
    (show 0 ≤ θ by linarith only [(tiers ht).1])
  have hp : sp.moment (fun z => -(1/2:ℝ)*1 + θ*sh v w z + claim v θ j z) ≤
      sp.moment (fun z => leafCap z + bank v w z) := by
    apply Fund.moment_mono_pos
    intro z hz hzq
    obtain ⟨he,hb⟩ := zero_bill hv ha hw θ j z
    rw [he,hb,add_zero,sh,hw,hv]
    simpa only [mul_one,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] using
      rLeaf_ineq ht hz hzq
  rw [sp.moment_add,sp.moment_add,sp.moment_smul,sp.moment_smul,sp.moment_add] at hp
  have h0 : sp.moment v.b = 0 := by rw [hv,sp.moment_const,zero_mul]
  unfold Pay rL
  rw [rM_nonnegL hu]
  unfold L at *
  linarith only [hN,hp,hc,congrArg (fun x => θ*x) h0]

end Arbor.Reflect
end
end

section
noncomputable section
namespace Arbor.Reflect

def rpN (w : Entry) (z : ℝ) := z*w.b z^2+w.a z^2
def rpP (w : Entry) (z : ℝ) :=
  (1-25*z*w.b z/6)^2+z*(1-25*w.a z/6)^2
def rpM (I : (ℝ → ℝ) → ℝ) (w : Entry) (m l : ℝ) := m-l+I (rpN w)/6
def rpL (I : (ℝ → ℝ) → ℝ) (v w : Entry) := I v.b - I (rpP w)/7

variable {W : Type*} [Fintype W] {A : W → W → Prop} {sp : SpeSplit A (bias A)}
  {n : ℕ} {s t : Fin n → Bool} {c : Fin n → Chart} {v : Entry} {i j k : Fin n}
  {m l : ℝ}

theorem rpL_le (sp : SpeSplit A (bias A)) (v w : Entry) : rpL sp.moment v w ≤ sp.moment v.b := by
  apply sub_le_self
  refine div_nonneg (sp.moment_nonneg ?_) (by norm_num)
  intro z hz
  exact add_nonneg (sq_nonneg _) (mul_nonneg hz.1 (sq_nonneg _))

theorem rp_scalar {x y b : ℝ} (_hx : |x| ≤ 1-l) (hy : |y| ≤ 1) (hb : 0 ≤ 1-b) :
    Real.exp m * (1+x-l)*(1+y)*(1-b) ≤
      Real.exp (m-l)*((1+y)*Real.exp (x-b)) := by
  have ht : 0 ≤ 1+y := by linarith only [(abs_le.mp hy).1]
  have h := mul_le_mul (show 1+x-l ≤ Real.exp (x-l) by
    linarith only [Real.add_one_le_exp (x-l)])
    (show 1-b ≤ Real.exp (-b) by linarith only [Real.add_one_le_exp (-b)])
    hb (Real.exp_pos _).le
  have he : Real.exp (m-l)*Real.exp (x-b) =
      Real.exp m * (Real.exp (x-l)*Real.exp (-b)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  linarith only [congrArg (fun r => r * (1+y)) he,
    mul_le_mul_of_nonneg_left h (mul_nonneg (Real.exp_pos m).le ht)]

theorem Mirror.plus_forms (h : Mirror s t c v i j k) (sp : SpeSplit A (bias A)) (x : W) :
    let w := (c i).entry
    (c j).outFun sp (s j) (t j) x = sp.pair (fun _ => 1) (fun _ => 1) x ∧
    (c i).outFun sp (s i) (t i) x - bias A x =
      sp.pair (fun z => -z*w.b z) (fun z => -w.a z) x := by
  intro w
  obtain ⟨hj,hk,hi⟩ := h.lines sp x
  have he : (c j).outFun sp (s j) (t j) x = sp.pair (fun _ => 1) (fun _ => 1) x := by
    rw [hj,SpeSplit.pair, sp.mix_one]
    rfl
  refine ⟨he,?_⟩
  have hx : sp.pair v.a v.b =
      sp.pair (fun _ => 1) (fun _ => 1) + sp.pair (fun z => -z*w.b z) (fun z => -w.a z) := by
    rw [h.row_eq,h.col_eq,← sp.pair_add]
    simp only [w,neg_mul, sub_eq_add_neg]
  rw [hx,Pi.add_apply,← he,hk] at hi
  linarith only [hi]

variable [Nonempty W]

theorem Mirror.rp_bound (h : Mirror s t c v i j k) (hi : Duo sp (c i) m l)
    (hj : Duo sp (c j) 0 0) (hk : Duo sp (c k) 0 0) :
    let w := (c i).entry
    Bound A (msg (skew A) (Chart.node n s t c v).signed)
      (rpM sp.moment w m l) (sp.pair v.a v.b) (rpL sp.moment v w) := by
  intro w
  have hp (x : W) : msg (skew A) (Chart.node n s t c v).signed x ≤
      Real.exp (m-l)*((1+sp.pair (fun _ => 1) (fun _ => 1) x)*
        Real.exp (sp.pair (fun z => -z*w.b z) (fun z => -w.a z) x)) := by
    obtain ⟨h0,h1⟩ := h.plus_forms sp x
    rw [← h1,← h0]
    obtain ⟨hf,hx,hy⟩ := h.major hi hj hk x
    exact hf.trans (rp_scalar hx hy (D_nn A x))
  have ht (x : W) : |sp.pair (fun _ => 1) (fun _ => 1) x| ≤ 1 := by
    rw [← (h.plus_forms sp x).1]
    exact (h.major hi hj hk x).2.2
  have hu : (fun z => (-z*w.b z)^2/z + (-w.a z)^2) = rpN w := by
    funext z
    unfold rpN
    by_cases hz : z = 0
    · simp [hz]
    field_simp
  have hv : (fun z => (1 + (7/2+2/3)*(-z*w.b z))^2+z*(1+(7/2+2/3)*(-w.a z))^2) =
      rpP w := by funext z; unfold rpP; ring
  have hr := sp.transfer_remainder (fun _ => 1) (fun _ => 1)
    (fun z => -z*w.b z) (fun z => -w.a z) (by simp) hp ht (by norm_num : (0:ℝ)<7/2)
  rw [hu,hv,show (2:ℝ)*(7/2)=7 by ring] at hr
  unfold rpM rpL
  rw [h.row_eq,h.col_eq]
  simpa only [w,neg_mul,sub_eq_add_neg] using hr

theorem Mirror.rp_duo (h : Mirror s t c v i j k) (hi : Duo sp (c i) m l)
    (hj : Duo sp (c j) 0 0) (hk : Duo sp (c k) 0 0) :
    Duo sp (Chart.node n s t c v) (rpM sp.moment (c i).entry m l)
      (rpL sp.moment v (c i).entry) := by
  refine ⟨h.rp_bound hi hj hk,?_⟩
  have he := h.rp_bound hi.swap hj.swap hk.swap
  dsimp only at he
  rw [show sp.opposite.moment = sp.moment by exact funext sp.opposite_moment] at he
  exact he

end Arbor.Reflect
end
end

section
noncomputable section
namespace Arbor.Reflect
open GlobalTree

variable {W : Type*} [Fintype W] {A : W → W → Prop} {sp : SpeSplit A (bias A)}
  {v w : Entry} {m l cap θ j ν τ : ℝ} {z : ℝ}

theorem rp_point (ht : strongTiers θ j) (hb : v.b 0 = 1) (hv : tight v)
    (ha : v.a = fun z => 1-z*w.b z) (hc : v.b = fun z => 1-w.a z)
    (hz : 0 < z) (hu : z ≤ Fund.q) :
    rpN w z/6 + θ*(rpP w z/7) + claim v θ j z - θ*v.b z ≤
      bank v w z + EvenRow.parentR w θ (20/9*j) z := by
  obtain ⟨hy,hy'⟩ := hv.high hb hz.le
  have h0 : 0 ≤ 1-v.x z := by linarith only [hy']
  have h1 : 1-v.x z ≤ z := by linarith only [hy]
  have hh := rp_top v h0 h1 hz hu ht (v.e z)
  rw [sub_sub_cancel] at hh
  have he : w.a z = 1-v.x z-v.e z := by unfold Entry.e;rw [hc];ring
  have hvb : v.b z = v.x z + v.e z := by unfold Entry.e;ring
  unfold rpN rpP claim rates outNeg bank EvenRow.parentR Entry.M
  rw [row_J ha,hb,he,hvb]
  unfold rpConst rpLin rpQuad at hh
  linarith only [hh,sq_nonneg (v.F z),mul_nonneg (linW_nonneg hz.le) (abs_nonneg (w.e z))]

theorem rp_rates (hb : v.b 0 = 1) (hv : tight v) (ha : v.a = fun z => 1-z*w.b z)
    (hc : v.b = fun z => 1-w.a z)
    (hp : ∀ θ j, strongTiers θ j → Pay sp m l cap 1 (EvenRow.parentR w θ (20/9*j))) :
    Rates sp v (rpM sp.moment w m l) (rpL sp.moment v w) (cap + sp.moment (bank v w)) := by
  intro θ j ht
  have h1 : sp.moment (fun z => rpN w z/6 + θ*(rpP w z/7) + claim v θ j z - θ*v.b z) ≤
      sp.moment (fun z => bank v w z + EvenRow.parentR w θ (20/9*j) z) :=
    Fund.moment_mono_pos sp (fun _ hz hu => rp_point ht hb hv ha hc hz hu)
  rw [sp.moment_sub,sp.moment_add,sp.moment_add,sp.moment_div,sp.moment_smul,
    sp.moment_div,sp.moment_smul,sp.moment_add] at h1
  have h2 := hp θ j ht
  unfold Pay rpM rpL
  unfold Pay at h2
  linarith only [h1,h2]

theorem rp_parent (h : ∀ α δ : ℝ, 0 ≤ α → 0 ≤ δ →
      (α ≤ 1 ∧ δ ≤ 1 ∨ α ≤ 33/20 ∧ δ = 0) →
      Pay sp m l cap 1 (EvenRow.parentR w α δ)) (ht : strongTiers θ j) :
    Pay sp m l cap 1 (EvenRow.parentR w θ (20/9*j)) := by
  apply h <;> rcases ht with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩ <;> norm_num

theorem rp_leaf_bill (hw : w.a = fun _ => 0) (hb : w.b = fun _ => 1)
    (ht : strongTiers θ j) (hz : 0 < z) (hu : z ≤ Fund.q) :
    EvenRow.parentR w θ (20/9*j) z ≤ leafCap z + (2-Real.sqrt (5/4))*1 := by
  have hq : z ≤ 49/120 := hu
  have hs : (1 - 25*z*1/6)^2 ≤ 1 := by
    linarith only [rp_square hz.le hq,hz]
  have hn : 0 ≤ θ := by linarith only [(tiers ht).1]
  have hm : Real.sqrt (5/4) ≤ 6/5 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5/4),sq_nonneg (Real.sqrt (5/4)-6/5)]
  unfold EvenRow.parentR leafCap
  rw [hw,hb]
  linarith only [hq,hm,muStar_cap z,mul_le_mul_of_nonneg_left hs hn,
    mul_le_mul_of_nonneg_right (tiers ht).2.2.2.1 (sq_nonneg z)]

theorem rp_leaf (hw : w.a = fun _ => 0) (hb : w.b = fun _ => 1)
    (hc : sp.moment leafCap ≤ cap) (ht : strongTiers θ j) :
    Pay sp 0 ((2-Real.sqrt (5/4))*sp.moment (fun _ => 1)) cap 1
      (EvenRow.parentR w θ (20/9*j)) := by
  have hp := Fund.moment_mono_pos sp (fun z hz hu => rp_leaf_bill hw hb ht hz hu)
  rw [sp.moment_add,sp.moment_smul] at hp
  unfold Pay
  linarith only [hc,hp]

end Arbor.Reflect
end
end

section
noncomputable section
namespace Arbor.Reflect
open GlobalTree

variable {W : Type*} [Fintype W] {A : W → W → Prop} {sp : SpeSplit A (bias A)}
  {v w : Entry} {m l cap ω χ γ : ℝ} {p : Chart} {n : ℕ} {s t : Fin n → Bool}
  {c : Fin n → Chart} {i j k : Fin n}

def Provided (sp : SpeSplit A (bias A)) (p : Chart) (w : Entry) (cap : ℝ) : Prop :=
  ∃ m l, Duo sp p m l ∧ l ≤ sp.moment p.entry.b ∧
    Rates sp p.entry m l (cap + sp.moment (bank p.entry w))

theorem Provided.give (h : Provided sp (Chart.node n s t c v) (c i).entry cap)
    (hv : (Chart.node n s t c v).ValidTree) (hi : (c i).shape.Active)
    (ha : v.a 0 = 1) (ht : tight v)
    (hχ : 3 ≤ χ) (hω : 27/10 ≤ ω) {cap' : ℝ} (hc : cap ≤ cap') :
    Serves request sp (Chart.node n s t c v) ω
      (cap' + sp.moment ((Chart.node n s t c v).charge χ ω)) := by
  obtain ⟨a,b,hd,hl,hr⟩ := h
  have hp : (Chart.node n s t c v).shape.Active := Shape.active_node.mpr (.inr ⟨i,hi⟩)
  have hn : ¬LiveLeaf (Chart.node n s t c v) := fun h => h.2 i hi
  have hg : Rates sp (Chart.node n s t c v).entry a b
      (cap' + sp.moment ((Chart.node n s t c v).charge χ ω)) :=
    rates_transfer hr hc (fun _ hz hu => charge_bound hv hi hχ hω hz hu)
  exact hg.serve hd hl ha ht hp hn

theorem take_pair (h : Offers sp p cap (plusMenu p.entry)) :
    ∃ m l, Duo sp p m l ∧ l ≤ sp.moment p.entry.b ∧
      Pay sp m l cap (1/2) (rates p.entry (1/2) 0) ∧
      Pay sp m l cap (33/20) (rates p.entry (33/20) 0) := by
  obtain ⟨a,b,hd,hl,hp⟩ := h.plus_turn.to_rates
  refine ⟨a,b,hd,hl,?_,?_⟩
  · simpa only [add_zero] using hp (1/2) 0 ⟨Or.inl rfl,rfl⟩
  · simpa only [add_zero] using hp (33/20) 0 ⟨Or.inr rfl,rfl⟩

variable [Nonempty W]

theorem Mirror.r_ready (h : Mirror s t c v i j k) (hv : tight v)
    (hw : (c i).ValidTree) (hpr : (c i).shape.Pruned) (hc : (c i).entry.a 0 = 1)
    (hi : Serves request sp (c i) γ cap) (hj : Duo sp (c j) 0 0) (hk : Duo sp (c k) 0 0) :
    Provided sp (Chart.node n s t c v) (c i).entry cap := by
  have hb : v.b 0 = 0 := by simp [h.col_eq,hc]
  by_cases hh : LiveLeaf (c i)
  · obtain ⟨ha1,hb1⟩ := live_high_data hw hpr hc hh
    have h1 : v.b = fun _ => 0 := by rw [h.col_eq,ha1]; simp
    have h2 : v.a = fun z => 1-z := by rw [h.row_eq,hb1];simp
    obtain ⟨hd,hl⟩ := (hi.high hc hh).live
    have hu : sp.moment (fun _ => 1) ≤ sp.moment (c i).entry.b := by rw [hb1]
    exact ⟨_,_,h.r_duo hd hj hk hu,rL_le sp v (c i).entry _, rLeaf_rates h1 h2 hb1 hl⟩
  obtain ⟨a,b,hd,hl,hp,hn⟩ := take_pair (hi.plus hc hh)
  exact ⟨_,_,h.r_duo hd hj hk hl,rL_le sp v (c i).entry _, rRates hw.cond_at hb hv h.row_eq hp hn⟩

theorem Mirror.rp_ready (h : Mirror s t c v i j k) (hv : tight v)
    (hw : (c i).ValidTree) (hpr : (c i).shape.Pruned) (hc : (c i).entry.a 0 = 0)
    (hi : Serves request sp (c i) γ cap) (hj : Duo sp (c j) 0 0) (hk : Duo sp (c k) 0 0)
    (hlive : (c i).shape.Active) (hγ : 2 ≤ γ) :
    Provided sp (Chart.node n s t c v) (c i).entry cap := by
  have hb : v.b 0 = 1 := by simp [h.col_eq,hc]
  by_cases hh : LiveLeaf (c i)
  · obtain ⟨ha1,hb1⟩ := live_data hw hpr hh
    rw [hc] at ha1
    obtain ⟨hd,hl⟩ := (hi.even hc hh).live
    exact ⟨_,_,h.rp_duo hd hj hk,rpL_le sp v (c i).entry,
      rp_rates hb hv h.row_eq h.col_eq (fun _ _ ht => rp_leaf ha1 hb1 hl ht)⟩
  obtain ⟨a,b,hd,_,hp⟩ := EvenRow.take_r (EvenRow.r_from hi hw hc hlive hh hγ)
  exact ⟨_,_,h.rp_duo hd hj hk,rpL_le sp v (c i).entry,
    rp_rates hb hv h.row_eq h.col_eq (fun _ _ ht => rp_parent hp ht)⟩

end Arbor.Reflect
end
end

section
noncomputable section
namespace Arbor.Reflect
open GlobalTree OrientSign Finset
open scoped Classical

variable {n : ℕ} {r : Frame n} {d : Fin n → Bool} {g ω : ℝ}
  {W : Type*} [Fintype W] [Nonempty W] {A : W → W → Prop}
  {sp : SpeSplit A (bias A)} {cap : Fin n → ℝ}

theorem cap_even {i : Fin n} (hr : r.Legal) (hf : GlobalTree.Fits plan r)
    (ha : (r.kids i).entry.a 0 = 0) : 2 ≤ r.ω i := by
  have h : Permit (r.x i) (r.s i) (r.ω i) := hf.permit i
  have he : Even (r.x i).n := by
    rw [← Nat.not_odd_iff_even]
    intro ho
    have hs : (r.kids i).entry.a 0 = 1 := (hr.seals i).inside.1.trans (ite_eq_left ho)
    exact zero_ne_one (ha.symm.trans hs)
  linarith only [h.even he]

theorem child_low {i : Fin n} (hr : r.Legal) (hrw : (r.x i).raw (r.s i) Jet.q ≤ 1) :
    (r.kids i).entry.a 0 - Jet.q ≤ (r.kids i).entry.a Jet.q := by
  change Chart.row (r.x i).kid (r.s i) 0 - Jet.q ≤ Chart.row (r.x i).kid (r.s i) Jet.q
  rw [Chart.Stage.row_raw (r.x i) (r.s i) (hr.seals i).count]
  dsimp only
  linarith only [mul_le_mul_of_nonneg_left hrw Jet.q_pos.le]

theorem tight_of_range {v : Entry} (hv : Chart.cond v)
    (hlo : v.b 0 - Jet.q ≤ v.b Jet.q) : tight v := by
  rcases range_of_inside hv.2 with ⟨h0,hl,hu⟩|⟨h1,_,hu⟩
  · exact Or.inl ⟨h0,hl,hu⟩
  refine Or.inr ⟨h1,?_,hu⟩
  unfold Entry.d Jet.slope
  rw [le_div_iff₀ Jet.q_pos]
  linarith only [hlo]

theorem mirror_signs (hr : r.Legal) (hf : GlobalTree.Fits plan r)
    (hp : plan.permit r.stage d ω)
    (hn : n = 3) (hm : (Shape.live (nodes r.x)).card = 1) :
    ∃ i j k : Fin n, Mirror d r.t r.kids (r.tree d g).entry i j k ∧
      (r.kids i).shape.Active ∧ ¬(r.kids j).shape.Active ∧ ¬(r.kids k).shape.Active := by
  have hpr : (Shape.node n (nodes r.x)).Pruned := hr.pruned
  obtain ⟨_,_,i,j,k,hi,hj,hk,hij,hik,hjk,hu⟩ := hpr.reflect hn hm
  have hjn : ¬(nodes r.x j).Active := by rw [hj]; exact Shape.single_tip_not_active
  have hkn : ¬(nodes r.x k).Active := by rw [hk]; exact Shape.tip_not_active
  have ht : Cubic.Triple i j k := by
    refine ⟨?_,hij,hik,hjk⟩
    ext a
    simp only [mem_univ, mem_insert, mem_singleton,true_iff]
    exact hu a
  have hpp : Permit r.stage d ω := hp
  have hflag : Flags (nodes r.x) (fun j => (r.kids j).entry.b Jet.q) d := hpp.flags
  obtain ⟨hsk,hsj⟩ := hflag.pair k j hk hj
  have hsi := hflag.main (by rw [hn]; decide) hm hi
  have hrule : Rule r := hf.row
  have het := (hrule.mirror (Or.inr hn) hm).2.1
  have hti : r.t i = false := by
    rw [het]
    exact decide_eq_false (by change ¬(¬(nodes r.x i).Active ∨ n = 1); simp [hi,hn])
  have htj : r.t j = true := (het j).trans (decide_eq_true (Or.inl hjn))
  obtain ⟨hA,hB⟩ := one_data (p := r.kids j) (hr.seed.tree j) hj
  obtain ⟨hC,hD⟩ := tip_data (p := r.kids k) (hr.seed.tree k) hk
  exact ⟨i,j,k,⟨ht,hsi,hsj,hsk,hti,htj,rfl,rfl,hA,hB,hC,hD⟩,hi,hjn,hkn⟩

theorem mirror_frame (hr : r.Legal) (hf : GlobalTree.Fits plan r)
    (hs : Seal r.stage d g ω) (hp : plan.permit r.stage d ω)
    (hn : n = 3) (hm : (Shape.live (nodes r.x)).card = 1)
    (hkids : ∀ i, Serves request sp (r.kids i) (r.ω i) (cap i)) :
    Serves request sp (r.tree d g) ω
      ((∑ i, cap i) + sp.moment ((r.tree d g).charge r.χ ω)) := by
  obtain ⟨i,j,k,h,hi,hj,hk⟩ := mirror_signs (g := g) hr hf hp hn hm
  have hrule : Rule r := hf.row
  have hpp : Permit r.stage d ω := hp
  have hω : 27/10 ≤ ω := hpp.single (show Odd n by rw [hn];decide) hm.le
  have hχ := (hrule.mirror (Or.inr hn) hm).1
  have hv : (r.tree d g).ValidTree := hr.seed.close_valid hs.inside
  have ht : tight (r.tree d g).entry := by
    apply tight_of_range hv.cond_at
    have hiv : (r.kids i).ValidTree := hr.seed.tree i
    have hq := hiv.cond_at.1.2.2.2.2.2.1
    have hh : 0 ≤ (r.kids i).entry.a 0 := by
      rcases hiv.cond_at.1.2.1 with h0|h0 <;> linarith
    simp only [h.col_eq]
    linarith only [hq,mul_nonneg Jet.q_pos.le hh]
  obtain ⟨hdj,hcj⟩ := ((hkids j).dead hj).dead
  obtain ⟨hdk,hck⟩ := ((hkids k).dead hk).dead
  have hc : cap i ≤ ∑ l, cap l := by rw [h.tri.sum];linarith only [hcj,hck]
  have he : Provided sp (r.tree d g) (r.kids i).entry (cap i) := by
    rcases (hr.seed.tree i).cond_at.1.2.1 with h0|h1
    · exact h.rp_ready ht (hr.seed.tree i) (hr.children i).pruned h0 (hkids i)
        hdj hdk hi (cap_even hr hf h0)
    exact h.r_ready ht (hr.seed.tree i) (hr.children i).pruned h1 (hkids i) hdj hdk
  exact Provided.give (c := r.kids) (i := i) (s := d) (t := r.t) (v := (r.tree d g).entry)
    he hv hi (row_N h.row_eq) ht hχ hω hc

end Arbor.Reflect
end
end

section
noncomputable section
namespace Arbor.Reflect

def uN (v : Entry) (z : ℝ) := v.a z ^ 2 + z * v.b z ^ 2
def uH (v : Entry) (z : ℝ) := (v.a z-1)^2 + z*v.b z^2
def uRatio (a : ℝ) := a/(1+a)
def uM (m l : ℝ) := if 0 ≤ l then m-l/2 else m+Real.log (1+(-l))
def uL (I : (ℝ → ℝ) → ℝ) (v : Entry) (l : ℝ) :=
  if 0 ≤ l then I v.b else
    max ((1-uRatio (-l)) * (I v.b - I (uH v)/2) - (-l)/2)
        ((1-uRatio (-l)) * I v.b - uRatio (-l) * Real.sqrt (I (uN v)))

theorem ratio_range {a : ℝ} (ha : 0 ≤ a) : 0 ≤ uRatio a ∧ uRatio a ≤ 1 := by
  have hp : 0 < 1+a := by positivity
  exact ⟨div_nonneg ha hp.le, (div_le_one hp).mpr (by linarith)⟩

theorem ratio_id {a : ℝ} (ha : 0 ≤ a) : uRatio a * (1+a) = a :=
  div_mul_cancel₀ _ (by positivity)

theorem ratio_sub {a : ℝ} (ha : 0 ≤ a) : (1-uRatio a)*(1+a) = 1 := by
  linarith only [ratio_id ha]

theorem ratio_young {a r H : ℝ} (ha : 0 ≤ a) (hr : r^2 ≤ H) :
    uRatio a * (1/2+r) ≤ (1-uRatio a) * H/2 + a/2 := by
  have h0 : 0 < 1+a := by positivity
  apply (mul_le_mul_iff_left₀ h0).mp
  linarith only [congrArg (fun x => x*(1/2+r)) (ratio_id ha),
    congrArg (fun x => x*H/2) (ratio_sub ha),hr,sq_nonneg (a-r)]

variable {W : Type*} [Fintype W] {A : W → W → Prop} {sp : SpeSplit A (bias A)}
  {n : ℕ} {s t : Fin n → Bool} {c : Fin n → Chart} {v : Entry} {i : Fin n} {m l : ℝ}

theorem uN_dot (sp : SpeSplit A (bias A)) (v : Entry) :
    dot (sp.pair v.a v.b) (sp.pair v.a v.b) = sp.moment (uN v) := by
  rw [dot_self,sp.sq_pair]
  rfl

theorem uH_dot (sp : SpeSplit A (bias A)) (v : Entry) :
    let g := fun y => sp.pair v.a v.b y - bias A y
    dot g g = sp.moment (uH v) := by
  intro g
  have he : g = sp.pair (fun z => v.a z - 1) (fun z => v.b z - 0) := by
    rw [sp.pair_sub,sp.pair_one_zero]
    rfl
  rw [dot_self,he,sp.sq_pair]
  simp only [sub_zero]
  rfl

variable [Nonempty W]

theorem uL_le (sp : SpeSplit A (bias A)) (v : Entry) (l : ℝ) :
    uL sp.moment v l ≤ sp.moment v.b := by
  unfold uL
  split
  · exact le_rfl
  next h =>
    have ha := neg_nonneg.mpr (not_le.mp h).le
    have hg := avg_dot_sq (fun y => sp.pair v.a v.b y - bias A y)
    rw [spe_avg_sub,sp.avg_pair,bias_avg,sub_zero,uH_dot] at hg
    have hf := avg_dot_sq (sp.pair v.a v.b)
    rw [sp.avg_pair,uN_dot] at hf
    have hu := (ratio_range ha).1
    apply max_le
    · linarith only [ratio_young ha hg,hu]
    · linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (Real.abs_le_sqrt hf)).2 hu]

omit [Nonempty W] in
theorem neg_row {g : W → ℝ} (A : W → W → Prop) (b : Bool) (x : W) :
    -step (skew A) b g x ≤ -avg g + |act (skew A) g x| := by
  cases b
  · rw [step_false_skew]
    linarith only [le_abs_self (act (skew A) g x)]
  · rw [step_true]
    linarith only [neg_le_abs (act (skew A) g x)]

theorem kh_bound (A : W → W → Prop) (x : W) :
    |act (skew A) (bias A) x| ≤ 1/2 := by
  have hh := row_h_le A true x
  have hl := row_h_ge A true x
  rw [step_true,bias_avg,zero_add] at hh hl
  exact abs_le.mpr ⟨hl,hh⟩

theorem neg_uN (sp : SpeSplit A (bias A)) (v : Entry) (b : Bool) (x : W) :
    -step (skew A) b (sp.pair v.a v.b) x ≤ sp.moment v.b + Real.sqrt (sp.moment (uN v)) := by
  refine (neg_row A b x).trans ?_
  rw [sp.avg_pair,neg_neg,← uN_dot]
  exact add_le_add le_rfl (Real.abs_le_sqrt (act_point_sq_le A _ x))

theorem neg_uH (sp : SpeSplit A (bias A)) (v : Entry) (b : Bool) (x : W) :
    -step (skew A) b (sp.pair v.a v.b) x ≤ sp.moment v.b + (1/2 + Real.sqrt (sp.moment (uH v))) := by
  refine (neg_row A b x).trans ?_
  rw [sp.avg_pair,neg_neg]
  have hp := Real.abs_le_sqrt (act_point_sq_le A (fun y => sp.pair v.a v.b y - bias A y) x)
  rw [act_sub,uH_dot] at hp
  have hq := abs_sub_le (act (skew A) (sp.pair v.a v.b) x) (act (skew A) (bias A) x) 0
  simp only [sub_zero] at hq
  linarith only [hp,hq,kh_bound A x]

theorem u_negative {f : W → ℝ} (ha : l < 0)
    (hh : ∀ x, f x ≤ Real.exp m * (1 + sp.pair v.a v.b x - l)) :
    Bound A f (uM m l) (sp.pair v.a v.b) (uL sp.moment v l) := by
  intro b x
  let g := sp.pair v.a v.b
  have h0 : 0 ≤ -l := by linarith
  have hp (y : W) : f y ≤ Real.exp (uM m l)*((1+g y)-uRatio (-l)*g y) := by
    refine (hh y).trans_eq ?_
    rw [uM, ite_eq_right (not_le.mpr ha), Real.exp_add, Real.exp_log (by linarith : 0 < 1 + -l)]
    have hc := ratio_id h0
    change Real.exp m*(1+g y-l) = _
    linarith only [congrArg (fun r => r * Real.exp m * g y) hc]
  refine (step_order A b hp x).trans ?_
  rw [row_mul,row_sub,row_mul,response_linear]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  unfold g
  rw [sp.avg_pair,uL,ite_eq_right (not_le.mpr ha),le_sub_comm]
  have hu := (ratio_range h0).1
  apply max_le
  · have hH : 0 ≤ sp.moment (uH v) := (uH_dot sp v) ▸ dot_nn _
    have hr := ratio_young h0 (Real.sq_sqrt hH).le
    linarith only [hr,mul_le_mul_of_nonneg_left (neg_uH sp v b x) hu]
  · linarith only [mul_le_mul_of_nonneg_left (neg_uN sp v b x) hu]

theorem Unary.u_bound (h : Unary s t c v i) (hi : Duo sp (c i) m l) :
    Bound A (msg (skew A) (Chart.node n s t c v).signed)
      (uM m l) (sp.pair v.a v.b) (uL sp.moment v l) := by
  rcases le_or_gt 0 l with ha|ha
  · rw [uM,uL,ite_eq_left ha,ite_eq_left ha]
    have hm (x : W) := (h.major hi x).2
    have hp (x : W) : msg (skew A) (Chart.node n s t c v).signed x ≤
        Real.exp (m-l/2)*(1+sp.pair v.a v.b x) := by
      refine (h.major hi x).1.trans ?_
      rw [sub_eq_add_neg m,Real.exp_add,← neg_div,mul_assoc]
      exact mul_le_mul_of_nonneg_left (linear_reserve (hm x) ha) (Real.exp_pos _).le
    have he := linear_bound (A := A) hp
    rwa [sp.avg_pair,neg_neg] at he
  exact u_negative ha (fun x => (h.major hi x).1)

theorem Unary.u_duo (h : Unary s t c v i) (hi : Duo sp (c i) m l) :
    Duo sp (Chart.node n s t c v) (uM m l) (uL sp.moment v l) := by
  refine ⟨h.u_bound hi,?_⟩
  have he := h.u_bound hi.swap
  rw [show sp.opposite.moment = sp.moment by exact funext sp.opposite_moment] at he
  exact he

end Arbor.Reflect
end
end

section
noncomputable section
namespace Arbor.Reflect
open GlobalTree BridgeLemmas

variable {v w : Entry} {z u θ j y : ℝ}

theorem u_pos_top (ht : strongTiers θ j) (hv : tight v) (hz : 0 < z) (hu : z ≤ Fund.q) :
    -θ*v.b z + 3/10*θ*v.x z + bonus v θ + 7/25*v.e z^2 + 49/200*max 0 (v.e z) ≤
      v.M z + 27/10*v.e z^2 := by
  have he : v.b z = v.x z + v.e z := by unfold Entry.e; ring
  have hq : z ≤ 49/120 := hu
  rcases hv with hv|hv
  · have h := tight.low (Or.inl hv) hv.1 hz.le
    have hp : permitN θ 0 := by
      unfold permitN
      rcases ht with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩ <;> norm_num
    have h0 := low_top hz hu h.1 h.2 (v.e z) (tiers ht).1 (tiers ht).2.1 hp.1 hp.2.1 hp.2.2
    unfold Entry.M
    rw [hv.1,he,show bonus v θ = 0 by simp [bonus,hv.1]]
    linarith only [h0]
  have h := tight.high (Or.inr hv) hv.1 hz.le
  have hy := high_base h.1 hq
  have hx : 0 ≤ v.x z := by linarith only [hy]
  have ht0 := (tiers ht).1
  have ht1 := (tiers ht).2.1
  have h0 : -7/10*θ*v.x z + bonus v θ + 7/25*v.x z*(θ-1/2) ≤
      -rho0 z * v.x z + 9/20*z^2*v.x z^2 := by
    have ha := mul_le_mul_of_nonneg_right (rho1 z) hx
    have hb := mul_nonneg (sq_nonneg z) (sq_nonneg (v.x z))
    unfold bonus
    split
    next hh => rw [hh.1];linarith only [ha,hb,hy]
    linarith only [ha,hb,mul_le_mul_of_nonneg_right ht0 hx,hx]
  have hc := point_top (e := v.e z) (d := θ) (k := 0) hx (by linarith only [ht0])
    (by linarith) (by linarith) (by linarith) (by norm_num) h0
  unfold Entry.M
  rw [hv.1, he]
  linarith only [hc]

def uGain (y z : ℝ) := y-z*y^2/2
def uConst (z y θ u : ℝ) :=
  3/10*θ*y - θ*(1-u)*uGain y z - 3/2*u^2
def uLin (z y θ u : ℝ) := θ*(1-u)*(1-z*y)
def uQuad (z θ u : ℝ) := θ*(1-u)*z/2

theorem u_taylor (hz : 0 < z) (h0 : 0 ≤ y) (hy : y ≤ 1) (hu : z ≤ 49/120) (θ u : ℝ) :
    uConst z y θ u ≤ -7/10*θ*y + (θ*z/2+θ^2/6)*y^2 := by
  have hg : 0 ≤ uGain y z := by
    unfold uGain
    have hh := mul_le_mul_of_nonneg_left hy h0
    linarith only [mul_le_mul_of_nonneg_left hh hz.le,mul_le_mul_of_nonneg_right hu h0,h0]
  have hs := pow_le_pow_left₀ hg
    (show uGain y z ≤ y by unfold uGain;linarith only [mul_nonneg hz.le (sq_nonneg y)]) 2
  have hm := sq_nonneg (3*u-θ*uGain y z)
  have ha := mul_le_mul_of_nonneg_left hs (sq_nonneg θ)
  unfold uConst uGain
  unfold uGain at hm ha
  linarith only [hm,ha]

theorem u_lin (hz : 0 < z) (hu : z ≤ 49/120) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (ha : 0 ≤ u) (hb : u ≤ 1) (ht : strongTiers θ j) :
    0 ≤ uLin z y θ u ∧ uLin z y θ u ≤ θ*(1-z*y) ∧ θ*(1-z*y) ≤ θ ∧ uQuad z θ u ≤ 121/50 := by
  have hn : 0 ≤ θ := by linarith only [(tiers ht).1]
  have hh : 0 ≤ 1-z*y := by linarith only [mul_le_mul_of_nonneg_left hy' hz.le,hu]
  have hu1 : 0 ≤ 1-u := sub_nonneg.mpr hb
  unfold uLin uQuad
  refine ⟨mul_nonneg (mul_nonneg hn hu1) hh,?_,?_,?_⟩
  · linarith only [mul_nonneg (mul_nonneg hn ha) hh]
  · linarith only [mul_nonneg (mul_nonneg hn hz.le) hy]
  · linarith only [mul_nonneg (mul_nonneg hn ha) hz.le,
      mul_le_mul_of_nonneg_right (tiers ht).2.1 hz.le,hu]

theorem u_high_templ (hv : v.b 0 = 1) (hz : 0 < z) (hu : z ≤ 49/120)
    (hy : 1-z ≤ y) (hy' : y ≤ 1) (ht : strongTiers θ j) (ht' : θ ≤ 1) (u : ℝ) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 3/2 ∧ θ*(1-z*y) ≤ 1/2+p ∧
      uConst z y θ u + bonus v θ + 7/25*y*p ≤ -rho0 z*y+9/20*z^2*y^2 := by
  have hx := high_base hy hu
  have h0 : 0 ≤ y := by linarith only [hx]
  have h1 := u_taylor hz h0 hy' hu θ u
  have h2 := mul_le_mul_of_nonneg_right (rho1 z) h0
  have h3 : y^2 ≤ y := by linarith only [mul_le_mul_of_nonneg_left hy' h0]
  have h4 := mul_nonneg hz.le h0
  rcases ht with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
  · refine ⟨0,le_rfl,by norm_num,by linarith only [h4],?_⟩
    rw [show bonus v (1/2) = 0 by norm_num [bonus]]
    have hc : (1/2:ℝ)*z/2+(1/2:ℝ)^2/6 - 9/20*z^2 ≤ 8/100 := by
      linarith only [sq_nonneg (18*z-5)]
    linarith only [h1,h2,h3,h0,mul_le_mul_of_nonneg_right hc (sq_nonneg y)]
  · norm_num at ht'
  · refine ⟨1/4,by norm_num,by norm_num,by linarith only [h4],?_⟩
    rw [show bonus v (3/4) = 0 by norm_num [bonus]]
    have hc : (3/4:ℝ)*z/2+(3/4:ℝ)^2/6 - 9/20*z^2 ≤ 18/100 := by
      linarith only [sq_nonneg (12*z-5)]
    linarith only [h1,h2,h3,h0,mul_le_mul_of_nonneg_right hc (sq_nonneg y)]
  · refine ⟨1/2-z*y,by linarith only [mul_le_mul_of_nonneg_left hy' hz.le,hu],
      by linarith only [h4],by ring_nf; exact le_rfl,?_⟩
    rw [show bonus v 1 = 1/10 by simp [bonus,hv]]
    have hc : (22/100:ℝ)*z+1/6-9/20*z^2 ≤ 194/1000 := by
      linarith only [sq_nonneg (45*z-11)]
    linarith only [h1,h2,high_adjust hy hy' hu,mul_le_mul_of_nonneg_right hc (sq_nonneg y)]

end Arbor.Reflect
end
end

section
noncomputable section
namespace Arbor.Reflect
open GlobalTree BridgeLemmas

variable {v w : Entry} {z u θ j y : ℝ}

theorem low_cost_curve (ht : strongTiers θ j) (_hz : 0 < z) (hu : z ≤ 49/120) :
    (θ*z/2+θ^2/6-9/20*z^2)*(49/120) ≤ 1/5*θ+1/4-13/50 := by
  rcases ht with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
  · linarith only [sq_nonneg (18*z-5)]
  · linarith only [sq_nonneg (z-49/120),hu]
  · linarith only [sq_nonneg (12*z-5)]
  · linarith only [sq_nonneg (z-49/120),hu]

theorem u_low_templ (hz : 0 < z) (hu : z ≤ 49/120) (hy : 0 ≤ y) (hy' : y ≤ z)
    (ht : strongTiers θ j) (u : ℝ) :
    uConst z y θ u + 1/2*y*(θ-1/2) ≤ -rho0 z*y + 9/20*z^2*y^2 := by
  have hh := low_cost_curve ht hz hu
  have hc : (θ*z/2+θ^2/6-9/20*z^2)*y ≤ 1/5*θ+1/4-13/50 := by
    rcases le_total (θ*z/2+θ^2/6-9/20*z^2) 0 with hm|hm
    · linarith only [mul_nonpos_of_nonpos_of_nonneg hm hy,(tiers ht).1]
    linarith only [hh,mul_le_mul_of_nonneg_left (hy'.trans hu) hm]
  have hp := u_taylor hz hy (by linarith only [hy',hu]) hu θ u
  linarith only [hp,mul_le_mul_of_nonneg_right (rho1 z) hy,mul_le_mul_of_nonneg_right hc hy]

theorem u_low_top (hv : v.b 0 = 0) (hz : 0 < z) (hu : z ≤ 49/120)
    (hy : 0 ≤ y) (hy' : y ≤ z) (h0 : 0 ≤ u) (h1 : u ≤ 1)
    (ht : strongTiers θ j) (e : ℝ) :
    uConst z y θ u - uLin z y θ u * e + uQuad z θ u * e^2 + bonus v θ +
        7/25*e^2+49/200*max 0 e ≤ Fund.M z 0 y e + 27/10*e^2 := by
  obtain ⟨hl,hx,hx',hk⟩ := u_lin hz hu hy (by linarith only [hy',hu]) h0 h1 ht
  have hp := u_low_templ hz hu hy hy' ht u
  obtain ⟨hθ,hθ',_⟩ := tiers ht
  rw [show bonus v θ = 0 by simp [bonus,hv],Fund.M_low]
  unfold Fund.templ
  have hq := mul_le_mul_of_nonneg_right hk (sq_nonneg e)
  have hm := le_max_left (0:ℝ) (y/2-(y+e))
  rcases le_total 0 e with he|he
  · rw [max_eq_right he,abs_of_nonneg he]
    linarith only [hq,hm,he,hp,mul_nonneg hl he,mul_nonneg hy (sub_nonneg.mpr hθ)]
  · rw [max_eq_left he,abs_of_nonpos he]
    have hm' := le_max_right (0:ℝ) (y/2-(y+e))
    linarith only [hq,hp,mul_le_mul_of_nonpos_right (hx.trans hx') he,
      mul_le_mul_of_nonneg_left hm' (sub_nonneg.mpr hθ),
      mul_le_mul_of_nonneg_right (show θ-1/2 ≤ 3/2 by linarith only [hθ']) hm]

theorem u_top (hz : 0 < z) (hu : z ≤ Fund.q) (hv : tight v)
    (h0 : 0 ≤ u) (h1 : u ≤ 1) (ht : strongTiers θ j) (he : v.b 0 = 0 ∨ θ ≤ 1) :
    -3/2*u^2 - θ*(1-u)*v.b z + θ*(1-u)*z/2*v.b z^2 +
      3/10*θ*v.x z + bonus v θ + 7/25*v.e z^2 + 49/200*max 0 (v.e z) ≤
    v.M z + 27/10*v.e z^2 := by
  have hp : uConst z (v.x z) θ u-uLin z (v.x z) θ u*v.e z+uQuad z θ u*v.e z^2+
      bonus v θ + 7/25*v.e z^2 + 49/200*max 0 (v.e z) ≤
      v.M z + 27/10*v.e z^2 := by
    unfold Entry.M
    rcases hv with hv|hv
    · have hy := tight.low (Or.inl hv) hv.1 hz.le
      rw [hv.1]
      exact u_low_top hv.1 hz hu hy.1 hy.2 h0 h1 ht (v.e z)
    · have hy := tight.high (Or.inr hv) hv.1 hz.le
      have hθ := he.resolve_left (by rw [hv.1]; norm_num)
      obtain ⟨p,hp,hp',hs,htm⟩ := u_high_templ hv.1 hz hu hy.1 hy.2 ht hθ u
      have hhy : 0 ≤ v.x z := by linarith only [high_base hy.1 hu]
      obtain ⟨hd,hd',_,hk⟩ := u_lin hz hu hhy hy.2 h0 h1 ht
      rw [hv.1]
      exact point_top hhy hd (hd'.trans hs) hp hp' hk htm
  unfold uConst uLin uQuad uGain at hp
  unfold Entry.e at hp ⊢
  linarith only [hp]

end Arbor.Reflect
end
end

section
noncomputable section
namespace Arbor.Reflect
open GlobalTree

def uTake (w : Entry) (k z : ℝ) := k*z^2*w.b z^2 - linW z*|w.e z|

variable {v w : Entry} {z x e θ j k r a : ℝ}

theorem uLog (ha : 0 ≤ a) :
    Real.log (1+a) ≤ a - (uRatio a)^2/2 := by
  have h0 : 0 < 1+a := by positivity
  have hx := Real.log_le_sub_one_of_pos (inv_pos.mpr h0)
  rw [Real.log_inv] at hx
  have hu : uRatio a ≤ Real.log (1+a) := by
    have he : (1+a)⁻¹ + uRatio a = 1 := by unfold uRatio;field_simp
    linarith only [hx,he]
  have ht := BernsteinCert.exp_ge_D2 ((ratio_range ha).1.trans hu)
  rw [Real.exp_log h0] at ht
  linarith only [ht,pow_le_pow_left₀ (ratio_range ha).1 hu 2]

theorem uLog_full (ha : 0 ≤ a) :
    Real.log (1+a) ≤ (33/20)*a - (13/20)*uRatio a - (23/20)*(uRatio a)^2 := by
  have he : uRatio a ≤ a := by linarith only [ratio_id ha,mul_nonneg (ratio_range ha).1 ha]
  linarith only [uLog ha,ratio_id ha,mul_le_mul_of_nonneg_left he (ratio_range ha).1]

theorem uTake_algebra (hz : 0 < z) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hk : 0 ≤ k) (hk' : k ≤ 19/20) (h0 : k*z^2 ≤ r) (h1 : k*z^2 ≤ 7/25) (e : ℝ) :
    k*z^2*(x+e)^2-linW z*|e| ≤ r*x + 7/25*e^2 := by
  have hw : 2*k*z^2*x ≤ linW z := by
    unfold linW
    linarith only [hz,mul_le_mul_of_nonneg_left hx1 (mul_nonneg hk (sq_nonneg z)),
      mul_le_mul_of_nonneg_right hk' (sq_nonneg z), sq_nonneg z]
  have hr := mul_le_mul_of_nonneg_left hx1 hx
  have he : 2*k*z^2*x*e ≤ linW z*|e| := by
    have hq := mul_le_mul_of_nonneg_left (le_abs_self e)
      (show 0 ≤ 2*k*z^2*x by positivity)
    exact hq.trans (mul_le_mul_of_nonneg_right hw (abs_nonneg e))
  linarith only [he,mul_le_mul_of_nonneg_right h0 hx,mul_le_mul_of_nonneg_right h1 (sq_nonneg e),
    mul_le_mul_of_nonneg_left hr (mul_nonneg hk (sq_nonneg z))]

theorem uTake_le (hw : Chart.cond w) (hz : 0 < z) (hu : z ≤ Fund.q)
    (ht : (θ=1/2 ∧ k=9/20) ∨ (θ=33/20 ∧ k=19/20)) :
    uTake w k z ≤ rates w θ 0 z := by
  obtain ⟨_,hx,hx',he⟩ := EvenRow.line_ok hw hz hu
  have hq := pow_le_pow_left₀ hz.le (show z ≤ 49/120 from hu) 2
  have hh : 0 ≤ k ∧ k ≤ 19/20 ∧ k*z^2 ≤ 3/10*θ ∧ k*z^2 ≤ 7/25 := by
    rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      refine ⟨by norm_num,by norm_num,by linarith only [hq],by linarith only [hq]⟩
  have h := uTake_algebra hz hx hx' hh.1 hh.2.1 hh.2.2.1 hh.2.2.2 (w.e z)
  rw [he] at h
  unfold uTake rates
  linarith only [h]

theorem uTake_even (w : Entry) (k : ℝ) (hz : 0 < z) :
    uTake w k z ≤ EvenRow.parentU w k z :=
  sub_le_self _ (mul_nonneg (linW_nonneg hz.le) (abs_nonneg _))

variable {W : Type*} [Fintype W] {A : W → W → Prop} {sp : SpeSplit A (bias A)} {m l cap : ℝ}

theorem u_pos_rates (ha : v.a = fun z => 1-z*w.b z) (hv : tight v) (hl : 0 ≤ l)
    (hp : Pay sp m l cap (1/2) (uTake w (9/20))) :
    Rates sp v (uM m l) (uL sp.moment v l) (cap + sp.moment (bank v w)) := by
  intro θ j ht
  have h : sp.moment (fun z => claim v θ j z - θ*v.b z) ≤
      sp.moment (fun z => bank v w z+uTake w (9/20) z) := by
    apply Fund.moment_mono_pos
    intro z hz hu
    have h1 := u_pos_top ht hv hz hu
    have h2 := mul_le_mul_of_nonneg_right (tiers ht).2.2.2.1 (mul_nonneg (sq_nonneg z) (sq_nonneg (w.b z)))
    unfold claim rates outNeg bank uTake
    rw [row_J ha]
    linarith only [h1,h2,sq_nonneg (v.F z)]
  rw [sp.moment_sub,sp.moment_smul,sp.moment_add] at h
  unfold Pay at hp ⊢
  rw [uM,uL,ite_eq_left hl,ite_eq_left hl]
  linarith only [h,hp]

theorem u_slope (ht : strongTiers θ j) (hu : 0 ≤ x) :
    θ*(1-x)/2+j ≤ 19/20 := by
  have hh : 0 ≤ θ := by linarith only [(tiers ht).1]
  have hq : θ/2+j ≤ 19/20 := by
    rcases ht with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩ <;> norm_num
  linarith only [hq,mul_nonneg hu hh]

theorem u_low_bill [Nonempty W] (ha : v.a = fun z => 1-z*w.b z) (hv : tight v)
    (ht : strongTiers θ j) (he : v.b 0 = 0 ∨ θ ≤ 1) (hl : l < 0)
    {τ : ℝ} (hτ : 1+θ/2 ≤ τ)
    (hp : Pay sp m l cap τ (uTake w (19/20))) :
    Pay sp (uM m l) (uL sp.moment v l) (cap + sp.moment (bank v w)) θ (claim v θ j) := by
  let u := uRatio (-l)
  have hn : 0 ≤ -l := by linarith only [hl]
  have hθ : 0 ≤ θ := by linarith only [(tiers ht).1]
  have hu0 : 0 ≤ u := (ratio_range hn).1
  have hu1 : u ≤ 1 := (ratio_range hn).2
  have h : sp.moment (fun z => claim v θ j z - θ*(1-u)*v.b z + (θ*(1-u)/2)*uH v z) ≤
      sp.moment (fun z => bank v w z + uTake w (19/20) z + 3/2*u^2) := by
    apply Fund.moment_mono_pos
    intro z hz hzq
    have h1 := u_top hz hzq hv hu0 hu1 ht he
    have h2 := mul_le_mul_of_nonneg_right (u_slope ht hu0)
      (mul_nonneg (sq_nonneg z) (sq_nonneg (w.b z)))
    unfold claim rates outNeg bank uTake uH
    rw [row_J ha,ha]
    linarith only [h1,h2,sq_nonneg (v.F z)]
  rw [sp.moment_add,sp.moment_sub,sp.moment_smul,sp.moment_smul,sp.moment_add,
    sp.moment_add,sp.moment_const] at h
  have h3 : dot (bias A) (bias A) ≤ 1/3 := by rw [dot_self];exact skew_bias_sq_le A
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg u)
  have h5 : (1-u)*(sp.moment v.b - sp.moment (uH v)/2)-(-l)/2 ≤ uL sp.moment v l := by
    rw [uL,ite_eq_right (not_le.mpr hl)]
    exact le_max_left _ _
  have hu : Real.log (1+(-l)) ≤ -l-u^2/2 := uLog hn
  unfold Pay at hp ⊢
  rw [uM,ite_eq_right (not_le.mpr hl)]
  linarith only [h,h4,hp,mul_le_mul_of_nonneg_left h5 hθ,hu,
    mul_le_mul_of_nonneg_right hτ hn]

end Arbor.Reflect
end
end

section
noncomputable section
namespace Arbor.Reflect
open GlobalTree BridgeLemmas

variable {z x y u : ℝ}

theorem kquad (hz : 0 < z) (hq : z ≤ 49/120) (h1 : u ≤ 1) :
    131/125*u*z^2 ≤ (175/1000:ℝ) := by
  linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg z),pow_le_pow_left₀ hz.le hq 2]

theorem kwedge (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) (z : ℝ) (hz : 0 < z) :
    262/125*u*z-linW z ≤ (292/1000:ℝ)*u := by
  have h : 262/125*z-linW z ≤ (292/1000:ℝ) := by
    unfold linW
    linarith only [sq_nonneg (2000*z-661)]
  linarith only [mul_le_mul_of_nonneg_left h h0,mul_le_mul_of_nonneg_right h1 (linW_nonneg hz.le)]

theorem u_wide_B (hz : 0 < z) (hq : z ≤ 49/120) (h0 : 0 ≤ u) (h1 : u ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (B : ℝ) :
    (131/125)*u*(z^2*B^2-2*z*B) ≤ 21/100*u^2 + 7/25*(B-x)^2 + linW z*|B-x| := by
  have hq0 := kquad hz hq h1
  rcases le_total 0 B with hb|hb
  · have h : z^2*B^2-2*z*B ≤ z^2*(B-x)^2 := by
      have hm : z*x ≤ 1 := by linarith only [mul_le_mul_of_nonneg_left hx' hz.le,hq]
      linarith only [mul_le_mul_of_nonneg_left hm (mul_nonneg hz.le hb),
        mul_nonneg (sq_nonneg z) (sq_nonneg x)]
    linarith only [mul_le_mul_of_nonneg_left h h0,mul_le_mul_of_nonneg_right hq0 (sq_nonneg (B-x)),
      sq_nonneg u,sq_nonneg (B-x),mul_nonneg (linW_nonneg hz.le) (abs_nonneg (B-x))]
  · have he : B-x ≤ 0 := by linarith only [hb,hx]
    rw [abs_of_nonpos he]
    have hh := pay_cross (neg_nonneg.mpr hb) (kwedge u h0 h1 z hz)
      (by norm_num : (0:ℝ) < 105/1000)
      (show ((292/1000:ℝ)*u)^2 ≤ 4*(105/1000)*(21/100*u^2) by linarith only [sq_nonneg u])
    linarith only [hh,mul_le_mul_of_nonneg_right hq0 (sq_nonneg B),
      mul_nonpos_of_nonpos_of_nonneg hb hx,sq_nonneg x,mul_nonneg (linW_nonneg hz.le) hx]

theorem u_wide_y (hy : 71/120 ≤ y) (hy' : y ≤ 1) (h0 : 0 ≤ u) :
    -318/100*u^2 + u*(131/125+165/100*y+428/1000*y^2) - 895/1000*y +
      7/25*y*max 0 (115/100-165/100*u) ≤ 0 := by
  have hq : y^2 ≤ y := by linarith only [mul_nonneg (show 0 ≤ y by linarith) (sub_nonneg.mpr hy')]
  have hs := mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hy')
  have hu := mul_le_mul_of_nonneg_left hq h0
  rcases le_total 0 (115/100-165/100*u) with hx|hx
  · rw [max_eq_right hx]
    have hh : (131/125+1616/1000*y)^2 ≤ 4*(318/100)*(573/1000*y) := by
      linarith only [hy,hy',hs]
    linarith only [hh,hu,sq_nonneg (2*(318/100)*u-(131/125+1616/1000*y))]
  · rw [max_eq_left hx]
    have hh : (131/125+2078/1000*y)^2 ≤ 4*(318/100)*(895/1000*y) := by
      linarith only [hy,hy',hs]
    linarith only [hh,hu,sq_nonneg (2*(318/100)*u-(131/125+2078/1000*y))]

theorem u_wide_E (hz : 0 < z) (hq : z ≤ 49/120) (h0 : 0 ≤ u) (h1 : u ≤ 1)
    (hy : 71/120 ≤ y) (hy' : y ≤ 1) (e : ℝ) :
    (-33/20*(1-u)+262/125*u*z*y)*e + 49/200*max 0 e ≤
      1/2*|e| + 3/2*max 0 ((1/2+11/50*1)*y-(y+e)) + 19/10*e^2 + 48/1000*u^2 +
      7/25*y*max 0 (115/100-165/100*u) := by
  have hb : 0 ≤ y := by linarith only [hy]
  have hm := le_max_left (0:ℝ) ((1/2+11/50*1)*y-(y+e))
  have hp := le_max_left (0:ℝ) (115/100-165/100*u)
  rcases le_total 0 e with he|he
  · rw [abs_of_nonneg he, max_eq_right he]
    have hl : -33/20*(1-u)+262/125*u*z*y+49/200-1/2 ≤ 601/1000*u := by
      have ht : z*y ≤ 49/120 := (mul_le_of_le_one_right hz.le hy').trans hq
      linarith only [mul_le_mul_of_nonneg_left ht h0,h1,h0]
    have hh := pay_cross he hl (by norm_num : (0:ℝ)<19/10)
      (show (601/1000*u)^2 ≤ 4*(19/10)*(48/1000*u^2) by linarith only [sq_nonneg u])
    linarith only [hh,hm,mul_nonneg hb hp]
  · rw [abs_of_nonpos he,max_eq_left he]
    have hL := le_max_right (0:ℝ) (115/100-165/100*u)
    have hU : max 0 (115/100-165/100*u) ≤ 3/2 := max_le (by norm_num) (by linarith only [h0])
    have hd := le_max_right (0:ℝ) ((1/2+11/50*1)*y-(y+e))
    linarith only [mul_le_mul_of_nonpos_right hL he,mul_le_mul_of_nonneg_left hd hp,
      mul_le_mul_of_nonneg_right hU hm,sq_nonneg u,sq_nonneg e,
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg h0 hz.le) hb) he]

end Arbor.Reflect
end
end

section
noncomputable section
namespace Arbor.Reflect
open GlobalTree BridgeLemmas

variable {z x y u : ℝ} {v w : Entry}

theorem u_wide_top (hz : 0 < z) (hq : z ≤ 49/120) (h0 : 0 ≤ u) (h1 : u ≤ 1)
    (hy : 71/120 ≤ y) (hy' : y ≤ 1) (e : ℝ) :
    -69/20*u^2 + 21/100*u^2 - 33/20*(1-u)*(y+e) + 131/125*u*(1+z*(y+e)^2) +
      (3/10*(33/20)*y + 7/25*e^2 + 49/200*max 0 e) ≤
      Fund.M z 1 y e + 27/10*e^2 := by
  have hq1 : 131/125*z ≤ 428/1000 := by linarith only [hq]
  have hq2 : 131/125*u*z ≤ 428/1000 := by linarith only [hq1,mul_le_mul_of_nonneg_right h1 hz.le]
  have hA := u_wide_y hy hy' h0
  have hB := u_wide_E hz hq h0 h1 hy hy' e
  unfold Fund.M Fund.r Fund.templ
  linarith only [hA,hB,mul_le_mul_of_nonneg_right hq1 (mul_nonneg h0 (sq_nonneg y)),
    mul_le_mul_of_nonneg_right hq2 (sq_nonneg e), Fund.T_lower z,
    mul_le_mul_of_nonneg_right (rho1 z) (show 0 ≤ y by linarith only [hy]),
    mul_nonneg (sq_nonneg z) (sq_nonneg y), sq_nonneg e,sq_nonneg u]

theorem u_wide_point (hz : 0 < z) (hq : z ≤ Fund.q) (h0 : 0 ≤ u) (h1 : u ≤ 1)
    (hv : tight v) (hb : v.b 0 = 1) (hw : Chart.cond w) (ha : v.a = fun z => 1-z*w.b z) :
    claim v (33/20) 0 z - 33/20*(1-u)*v.b z + (131/125*u)*uN v z ≤
      bank v w z + rates w (33/20) 0 z + 69/20*u^2 := by
  obtain ⟨hy,hy'⟩ := hv.high hb hz.le
  have ht := u_wide_top hz hq h0 h1 (high_base hy hq) hy' (v.e z)
  rw [show v.x z + v.e z = v.b z by unfold Entry.e; ring] at ht
  obtain ⟨_,hx,hx',he⟩ := EvenRow.line_ok hw hz hq
  have hB := u_wide_B hz hq h0 h1 hx hx' (w.b z)
  rw [show w.b z - w.x z = w.e z by rfl] at hB
  unfold claim outNeg rates bank uN Entry.M
  rw [hb,ha,show bonus v (33/20) = 0 by norm_num [bonus]]
  linarith only [ht,hB,hx,sq_nonneg (v.F z)]

theorem u_root_young {N : ℝ} (hN : 0 ≤ N) (h0 : 0 ≤ u) :
    33/20*u*Real.sqrt N ≤ 13/20*u + 131/125*u*N := by
  have h : 33/20*Real.sqrt N ≤ 13/20+131/125*N := by
    linarith only [sq_nonneg (2*(131/125)*Real.sqrt N-33/20),Real.sq_sqrt hN]
  linarith only [mul_le_mul_of_nonneg_left h h0]

variable {W : Type*} [Fintype W] [Nonempty W] {A : W → W → Prop}
  {sp : SpeSplit A (bias A)} {m l cap : ℝ}

theorem u_wide_bill (hv : tight v) (hb : v.b 0 = 1) (hw : Chart.cond w)
    (ha : v.a = fun z => 1-z*w.b z) (hl : l < 0)
    (hp : Pay sp m l cap (33/20) (rates w (33/20) 0)) :
    Pay sp (uM m l) (uL sp.moment v l) (cap + sp.moment (bank v w)) (33/20) (claim v (33/20) 0) := by
  let u := uRatio (-l)
  have h0 : 0 ≤ -l := neg_nonneg.mpr hl.le
  have hu : 0 ≤ u ∧ u ≤ 1 := ratio_range h0
  have h : sp.moment (fun z => claim v (33/20) 0 z - 33/20*(1-u)*v.b z + (131/125*u)*uN v z) ≤
      sp.moment (fun z => bank v w z + rates w (33/20) 0 z + 69/20*u^2) :=
    Fund.moment_mono_pos sp (fun _ hz hq => u_wide_point hz hq hu.1 hu.2 hv hb hw ha)
  rw [sp.moment_add,sp.moment_sub,sp.moment_smul,sp.moment_smul,
    sp.moment_add,sp.moment_add,sp.moment_const] at h
  have h3 : dot (bias A) (bias A) ≤ 1/3 := by rw [dot_self]; exact skew_bias_sq_le A
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg u)
  have h5 : (1-u)*sp.moment v.b-u*Real.sqrt (sp.moment (uN v)) ≤ uL sp.moment v l := by
    rw [uL,ite_eq_right (not_le.mpr hl)]
    exact le_max_right _ _
  have h6 : 0 ≤ sp.moment (uN v) := (uN_dot sp v) ▸ dot_nn _
  have h7 : Real.log (1+(-l)) ≤ (33/20)*(-l)-(13/20)*u-(23/20)*u^2 := uLog_full h0
  unfold Pay at hp ⊢
  rw [uM,ite_eq_right (not_le.mpr hl)]
  linarith only [h,h4,h5,h7,u_root_young h6 hu.1,hp]

theorem u_rates (hv : tight v) (hb : v.b 0 = 1) (hw : Chart.cond w)
    (ha : v.a = fun z => 1-z*w.b z)
    (hp : Pay sp m l cap (1/2) (rates w (1/2) 0))
    (hn : Pay sp m l cap (33/20) (rates w (33/20) 0)) :
    Rates sp v (uM m l) (uL sp.moment v l) (cap + sp.moment (bank v w)) := by
  rcases le_or_gt 0 l with hl|hl
  · exact u_pos_rates ha hv hl (hp.weaken (fun _ hz hu => uTake_le hw hz hu (Or.inl ⟨rfl,rfl⟩)))
  intro θ j ht
  rcases le_or_gt θ 1 with hθ|hθ
  · exact u_low_bill ha hv ht (Or.inr hθ) hl (by linarith only [hθ] : 1+θ/2 ≤ 33/20)
      (hn.weaken (fun _ hz hu => uTake_le hw hz hu (Or.inr ⟨rfl,rfl⟩)))
  obtain ⟨rfl,rfl⟩ : θ = 33/20 ∧ j = 0 := by
    rcases ht with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩ <;> norm_num at hθ
    norm_num
  exact u_wide_bill hv hb hw ha hl hn

theorem ue_rates (hv : tight v) (hb : v.b 0 = 0) (ha : v.a = fun z => 1-z*w.b z)
    (hp : Pay sp m l cap (1/2) (EvenRow.parentU w (9/20)))
    (hn : Pay sp m l cap 2 (EvenRow.parentU w (19/20))) :
    Rates sp v (uM m l) (uL sp.moment v l) (cap + sp.moment (bank v w)) := by
  rcases le_or_gt 0 l with hl|hl
  · exact u_pos_rates ha hv hl (hp.weaken (fun _ hz _ => uTake_even _ _ hz))
  intro θ j ht
  exact u_low_bill ha hv ht (Or.inl hb) hl (by linarith only [(tiers ht).2.1] : 1+θ/2 ≤ 2)
    (hn.weaken (fun _ hz _ => uTake_even _ _ hz))

end Arbor.Reflect
end
end

section
noncomputable section
namespace Arbor.Reflect
open GlobalTree

def leafM (r : ℝ) := if r ≤ 1/20 then -r/2 else -(447/1000)*r
def leafL (r : ℝ) := if r ≤ 1/20 then -(2/5)*r^2 else 0
def leafRate (r : ℝ) := (2-Real.sqrt (5/4))*r

theorem leaf_rate {r : ℝ} (hr : 0 ≤ r) : 22/25*r ≤ leafRate r := by
  have hs : Real.sqrt (5/4) ≤ 28/25 := by
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5/4),sq_nonneg (Real.sqrt (5/4)-28/25)]
  unfold leafRate
  linarith only [mul_le_mul_of_nonneg_right hs hr]

theorem leaf_rate_nn {r : ℝ} (hr : 0 ≤ r) : 0 ≤ leafRate r := by
  linarith only [hr,leaf_rate hr]

theorem leafL_nonpos (r : ℝ) : leafL r ≤ 0 := by
  unfold leafL
  split <;> linarith only [sq_nonneg r]

theorem leaf_expense {r θ j : ℝ} (hr : 0 ≤ r) (ht : strongTiers θ j) :
    leafM r - θ * leafL r ≤ -(447/1000)*r := by
  unfold leafM leafL
  split
  next h => linarith only [mul_le_mul_of_nonneg_right (tiers ht).2.1 (sq_nonneg r),
    mul_le_mul_of_nonneg_left h hr,hr]
  ring_nf
  exact le_rfl

theorem small_num {r t y : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hy : y^2 ≤ 2*t*r) :
    y/2 ≤ 19/50*t + r/3 := by
  have hx : (y/2)^2 ≤ (19/50*t + r/3)^2 := by
    linarith only [hy,sq_nonneg (19/50*t-r/3),mul_nonneg ht hr]
  have h := sq_le_sq.mp hx
  rw [abs_of_nonneg (show 0 ≤ 19/50*t+r/3 by positivity)] at h
  exact (abs_le.mp h).2

theorem small_exp {r t y : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1/20) (ht : 0 ≤ t)
    (hy : y^2 ≤ 2*t*r) (hx : 0 ≤ t+y) :
    (t+y)-leafRate r*t ≤ Real.exp (leafM r)*((t+y)-leafL r) := by
  rw [leafM,leafL,ite_eq_left hu,ite_eq_left hu]
  have h0 : 0 ≤ (t+y)-(-(2/5)*r^2) := by linarith only [hx,sq_nonneg r]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-r/2)) h0)
  linarith only [mul_le_mul_of_nonneg_right (leaf_rate hr) ht,
    mul_le_mul_of_nonneg_left (small_num hr ht hy) hr,
    mul_le_mul_of_nonneg_right hu (sq_nonneg r),sq_nonneg r]

theorem large_exp {r y : ℝ} (hr : 0 ≤ r) (hu : 1/20 < r) (hy : |y| ≤ 1-leafRate r) :
    1+y-leafRate r ≤ Real.exp (leafM r)*(1+y) := by
  rw [leafM,ite_eq_right (not_le.mpr hu)]
  have h0 : 0 ≤ 1+y := by linarith only [(abs_le.mp hy).1,leaf_rate_nn hr]
  have h1 : 1+y ≤ 1956/1000 := by linarith only [(abs_le.mp hy).2,leaf_rate hr,hu]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(447/1000)*r)) h0)
  linarith only [leaf_rate hr,mul_le_mul_of_nonneg_left h1 hr,hr]

variable {W : Type*} [Fintype W] [Nonempty W] {A : W → W → Prop} {sp : SpeSplit A (bias A)}
  {v w : Entry} {n : ℕ} {s t : Fin n → Bool} {c : Fin n → Chart} {i : Fin n}

omit [Nonempty W] in
theorem leaf_sq (sp : SpeSplit A (bias A)) (ha : v.a = fun z => 1-z)
    (hb : v.b = fun _ => 0) :
    dot (sp.pair v.a v.b) (sp.pair v.a v.b) ≤ sp.moment (fun _ => 1) := by
  rw [uN_dot]
  apply Fund.moment_mono_pos
  intro z hz hu
  unfold uN
  rw [ha,hb]
  have h1 : z ≤ 1 := hu.trans Fund.q_lt.le
  linarith only [mul_le_mul_of_nonneg_left h1 hz.le,hz]

omit [Nonempty W] in
theorem wgt_sq (A : W → W → Prop) (b : Bool) (x : W) :
    dot (wgt A b x) (wgt A b x) ≤ 2*mass A b x := by
  rw [dot_self,mass,← spe_avg_smul]
  apply spe_avg_mono
  intro y
  have h : 0 ≤ wgt A b x y ∧ wgt A b x y ≤ 2 := kernel_range A b x y
  linarith only [mul_le_mul_of_nonneg_right h.2 h.1]

theorem leaf_row_small {f L : W → ℝ} {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1/20)
    (hL : dot L L ≤ r) (hE : avg L = 0)
    (h1 : ∀ x, f x ≤ 1+L x-leafRate r) (h2 : ∀ x, |L x| ≤ 1-leafRate r) :
    Bound A f (leafM r) L (leafL r) := by
  intro b x
  have hx (y : W) : 0 ≤ 1+L y := by linarith only [(abs_le.mp (h2 y)).1,leaf_rate_nn hr]
  have hh := step_positive A b hx x
  rw [row_add,row_const,one_mul] at hh
  have hy : (step (skew A) b L x)^2 ≤ 2*mass A b x*r := by
    exact (dot_cauchy (wgt A b x) L).trans (mul_le_mul (wgt_sq A b x) hL (dot_nn L)
      (mul_nonneg (by norm_num) (mass_nn A b x)))
  have he := small_exp hr hu (mass_nn A b x) hy hh
  have ht := response_linear A b L x
  rw [row_add,row_const,one_mul,hE,add_zero] at ht
  refine (step_order A b h1 x).trans ?_
  rw [row_sub,row_add,row_const,row_const,one_mul,ht]
  rw [ht] at he
  exact he

theorem Unary.ue_leaf_bound (h : Unary s t c v i)
    (ha : v.a = fun z => 1-z) (hb : v.b = fun _ => 0)
    (hi : Duo sp (c i) 0 (leafRate (sp.moment (fun _ => 1)))) :
    let r := sp.moment (fun _ => 1)
    Bound A (msg (skew A) (Chart.node n s t c v).signed)
      (leafM r) (sp.pair v.a v.b) (leafL r) := by
  intro r
  have hr : 0 ≤ r := sp.moment_nonneg (fun _ _ => zero_le_one)
  have hE : avg (sp.pair v.a v.b) = 0 := by
    rw [sp.avg_pair,hb,sp.moment_const,zero_mul,neg_zero]
  have h1 (x : W) : msg (skew A) (Chart.node n s t c v).signed x ≤
      1+sp.pair v.a v.b x-leafRate r := by
    have he := (h.major hi x).1
    rwa [Real.exp_zero,one_mul] at he
  have h2 := fun x => (h.major hi x).2
  rcases le_or_gt r (1/20) with hu|hu
  · exact leaf_row_small hr hu (leaf_sq sp ha hb) hE h1 h2
  have hp := linear_bound (A := A) (fun x => (h1 x).trans (large_exp hr hu (h2 x)))
  rw [hE,neg_zero] at hp
  rw [leafL,ite_eq_right (not_le.mpr hu)]
  exact hp

end Arbor.Reflect
end
end

section
noncomputable section
namespace Arbor.Reflect
open GlobalTree

variable {W : Type*} [Fintype W] {A : W → W → Prop} {sp : SpeSplit A (bias A)}
  {v w : Entry} {cap γ : ℝ} {n : ℕ} {s t : Fin n → Bool}
  {c : Fin n → Chart} {i : Fin n}

theorem ue_leaf_rates (ha : v.a = fun z => 1-z) (hb : v.b = fun _ => 0)
    (hw : w.b = fun _ => 1) (hc : sp.moment leafCap ≤ cap) :
    let r := sp.moment (fun _ => 1)
    Rates sp v (leafM r) (leafL r) (cap+sp.moment (bank v w)) := by
  intro r θ j ht
  have hr : 0 ≤ r := sp.moment_nonneg (fun _ _ => zero_le_one)
  have h0 := leaf_expense hr ht
  have h1 : sp.moment (fun z => -(447/1000)*1 + claim v θ j z) ≤
      sp.moment (fun z => leafCap z + bank v w z) := by
    apply Fund.moment_mono_pos
    intro z _ _
    obtain ⟨hx,hy⟩ := zero_bill hb ha hw θ j z
    rw [hx,hy,leafCap]
    linarith only [muStar_cap z,mul_le_mul_of_nonneg_right (tiers ht).2.2.2.1 (sq_nonneg z)]
  rw [sp.moment_add,sp.moment_smul,sp.moment_add] at h1
  unfold Pay r
  unfold r at h0
  linarith only [h0,h1,hc]

theorem uh_leaf_price (hw : w.b = fun _ => 1) (hc : sp.moment leafCap ≤ cap) :
    Pay sp 0 (sp.moment (fun _ => 1)) cap (1/2) (uTake w (9/20)) := by
  have h : sp.moment (fun z => 0 - (1/2:ℝ)*1 + uTake w (9/20) z) ≤
      sp.moment leafCap := by
    apply Fund.moment_mono_pos
    intro z hz _
    unfold uTake leafCap
    rw [hw]
    linarith only [muStar_cap z,mul_nonneg (linW_nonneg hz.le) (abs_nonneg (w.e z))]
  rw [sp.moment_add,sp.moment_sub,sp.moment_smul,sp.moment_const,zero_mul] at h
  exact h.trans hc

variable [Nonempty W]

theorem Unary.ue_leaf_duo (h : Unary s t c v i)
    (ha : v.a = fun z => 1-z) (hb : v.b = fun _ => 0)
    (hi : Duo sp (c i) 0 (leafRate (sp.moment (fun _ => 1)))) :
    let r := sp.moment (fun _ => 1)
    Duo sp (Chart.node n s t c v) (leafM r) (leafL r) := by
  intro r
  refine ⟨h.ue_leaf_bound ha hb hi,?_⟩
  have he := h.ue_leaf_bound (sp := sp.opposite) ha hb (by rw [sp.opposite_moment]; exact hi.swap)
  dsimp only at he
  rw [sp.opposite_moment] at he
  exact he

theorem Unary.ue_ready (h : Unary s t c v i) (hv : tight v)
    (hw : (c i).ValidTree) (hpr : (c i).shape.Pruned) (hc : (c i).entry.a 0 = 0)
    (hi : Serves request sp (c i) γ cap) (hlive : (c i).shape.Active) (hγ : 2 ≤ γ) :
    Provided sp (Chart.node n s t c v) (c i).entry cap := by
  have hb : v.b 0 = 0 := by rw [h.col_eq,hc]
  by_cases hh : LiveLeaf (c i)
  · obtain ⟨ha1,hb1⟩ := live_data hw hpr hh
    rw [hc] at ha1
    have h1 : v.b = fun _ => 0 := h.col_eq.trans ha1
    have h2 : v.a = fun z => 1-z := by rw [h.row_eq,hb1];simp
    obtain ⟨hd,hl⟩ := (hi.even hc hh).live
    have hu : leafL (sp.moment (fun _ => 1)) ≤ sp.moment v.b := by
      rw [h1,sp.moment_const 0,zero_mul]; exact leafL_nonpos _
    exact ⟨_,_,h.ue_leaf_duo h2 h1 hd,hu,ue_leaf_rates h2 h1 hb1 hl⟩
  obtain ⟨a,b,hd,_,hp,hn⟩ := EvenRow.take_u (EvenRow.u_from hi hw hc hlive hh hγ)
  exact ⟨_,_,h.u_duo hd,uL_le sp v b,ue_rates hv hb h.row_eq hp hn⟩

theorem Unary.uh_ready (h : Unary s t c v i) (hv : tight v)
    (hw : (c i).ValidTree) (hpr : (c i).shape.Pruned) (hc : (c i).entry.a 0 = 1)
    (hi : Serves request sp (c i) γ cap) :
    Provided sp (Chart.node n s t c v) (c i).entry cap := by
  have hb : v.b 0 = 1 := by rw [h.col_eq,hc]
  by_cases hh : LiveLeaf (c i)
  · have hb1 := (live_high_data hw hpr hc hh).2
    obtain ⟨hd,hl⟩ := (hi.high hc hh).live
    have hn := sp.moment_nonneg (R := fun _ => 1) (fun _ _ => zero_le_one)
    exact ⟨_,_,h.u_duo hd,uL_le sp v _,u_pos_rates h.row_eq hv hn (uh_leaf_price hb1 hl)⟩
  obtain ⟨a,b,hd,_,hp,hn⟩ := take_pair (hi.plus hc hh)
  exact ⟨_,_,h.u_duo hd,uL_le sp v _,u_rates hv hb hw.cond_at h.row_eq hp hn⟩

end Arbor.Reflect
end
end

section
noncomputable section
namespace Arbor.Reflect
open GlobalTree OrientSign Finset
open scoped Classical

variable {n : ℕ} {r : Frame n} {d : Fin n → Bool} {g ω : ℝ}
  {W : Type*} [Fintype W] [Nonempty W] {A : W → W → Prop}
  {sp : SpeSplit A (bias A)} {cap : Fin n → ℝ}

theorem unary_frame (hr : r.Legal) (hf : GlobalTree.Fits plan r)
    (hs : Seal r.stage d g ω) (hp : plan.permit r.stage d ω)
    (hn : n = 1) (hm : (Shape.live (nodes r.x)).card = 1)
    (hkids : ∀ i, Serves request sp (r.kids i) (r.ω i) (cap i)) :
    Serves request sp (r.tree d g) ω
      ((∑ i, cap i) + sp.moment ((r.tree d g).charge r.χ ω)) := by
  subst n
  have hrule : Rule r := hf.row
  have hpp : Permit r.stage d ω := hp
  obtain ⟨hχ,ht,hq,_⟩ := hrule.mirror (Or.inl rfl) hm
  have hw : (r.kids 0).ValidTree := hr.seed.tree (0 : Fin 1)
  have hi : (r.kids 0).shape.Active := by
    obtain ⟨i,hh⟩ := Finset.card_pos.mp (hm.symm ▸ Nat.zero_lt_one : 0 < (Shape.live (nodes r.x)).card)
    rw [Subsingleton.elim i (0 : Fin 1)] at hh
    exact Shape.mem_live.mp hh
  have hω : 27/10 ≤ ω := hpp.single odd_one hm.le
  have hd : d 0 = true := hpp.flags.main odd_one hm hi
  have he : r.t 0 = true := (ht 0).trans (decide_eq_true (Or.inr rfl))
  have h : Unary d r.t r.kids (r.tree d g).entry 0 :=
    ⟨by ext i;simp [Subsingleton.elim i (0 : Fin 1)],hd,he,rfl,rfl⟩
  have hv : (r.tree d g).ValidTree := hr.seed.close_valid hs.inside
  have hT : tight (r.tree d g).entry := by
    apply tight_of_range hv.cond_at
    rw [h.col_eq]
    exact child_low hr (hq 0)
  have hrdy : Provided sp (r.tree d g) (r.kids 0).entry (cap 0) := by
    rcases hw.cond_at.1.2.1 with h0|h1
    · exact h.ue_ready hT hw (hr.children 0).pruned h0 (hkids 0) hi (cap_even hr hf h0)
    exact h.uh_ready hT hw (hr.children 0).pruned h1 (hkids 0)
  exact Provided.give (c := r.kids) (i := 0) (s := d) (t := r.t) (v := (r.tree d g).entry)
    hrdy hv hi (row_N h.row_eq) hT hχ hω (by rw [Fin.sum_univ_one])

theorem frame_serves (hr : r.Legal) (hf : GlobalTree.Fits plan r)
    (hs : Seal r.stage d g ω) (hp : plan.permit r.stage d ω)
    (_ha : r.stage.shape.Active) (hn : n = 1 ∨ n = 3)
    (hm : (Shape.live (nodes r.x)).card = 1)
    (hkids : ∀ i, Serves request sp (r.kids i) (r.ω i) (cap i)) :
    Serves request sp (r.tree d g) ω
      ((∑ i, cap i) + sp.moment ((r.tree d g).charge r.χ ω)) := by
  rcases hn with hu|hR
  · exact unary_frame hr hf hs hp hu hm hkids
  exact mirror_frame hr hf hs hp hR hm hkids

end Arbor.Reflect
end
end

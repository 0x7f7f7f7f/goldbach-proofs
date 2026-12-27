import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Book
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Even
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Single

section
noncomputable section
namespace Arbor.LowRow
open Fund GlobalTree EvenRow

variable {W : Type*} [Fintype W] {A : W → W → Prop}
  {sp : SpeSplit A (bias A)} {r : Base} {cap : Fin 3 → ℝ}

theorem Book.oe_leaf_buy (x : Book sp r cap) {k : Fin 3} (h : x.leaf k) (θ : ℝ) :
    x.buys k θ (fun z => leafCap z + θ * leafCoef) := by
  obtain ⟨hm,hl,hc,_⟩ := h
  change x.m k - θ*x.l k + sp.moment (fun z => leafCap z + θ * leafCoef) ≤ cap k
  rw [hm,hl,sp.moment_add]
  have hh := sp.moment_smul (θ * leafCoef) (fun _ => 1)
  simp only [mul_one] at hh
  unfold leafCoef at *
  linarith only [hh,hc]

theorem oe_yield_pos {p : Chart} {w θ z : ℝ} (hv : p.ValidTree)
    (ha : p.entry.a 0 = 0) (hw : 10/3 ≤ w)
    (hn : ¬LiveLeaf p) (hl : p.shape.Active) (hz : 0 < z) (hu : z ≤ q)
    (ht : 3/4 ≤ θ) (ht' : θ ≤ 33/20) : posFee p.entry 0 θ z ≤ raw p 1 w θ z := by
  have hh := normal_yield hv.cond_at ha hz hu le_rfl
    (show 5/2 ≤ w by linarith) ht (show θ ≤ 2 by linarith)
  have h1 : posFee p.entry 0 θ z ≤ normal p.entry θ z := by
    have h2 : 0 ≤ 4/3 - 2*θ/3 := by linarith
    have h3 : 0 ≤ p.entry.J z := sq_nonneg _
    unfold posFee normal rates
    linarith only [mul_nonneg h2 h3,le_max_left (0:ℝ) (p.entry.e z),sq_nonneg (p.entry.F z)]
  apply (h1.trans hh).trans
  cases p with
  | node _ _ _ _ _ => exact standard_yield hv ha (act_le_sum hl hn) 1 w θ hz hu

theorem Book.oe_plus (x : Book sp r cap)
    (h : x.leaf r.i ∨ (∃ w, 10/3 ≤ w ∧ x.raw r.i w ∧ ¬LiveLeaf (r.c r.i)
      ∧ (r.c r.i).shape.Active)) (ha : (r.c r.i).entry.a 0 = 0) :
    x.plus r.i 0 := by
  intro θ hθ
  have ht : 3/4 ≤ θ := by rcases hθ with rfl|rfl <;> norm_num
  have ht' : θ ≤ 33/20 := by rcases hθ with rfl|rfl <;> norm_num
  rcases h with h|⟨w,hw,hr,hn,hl⟩
  · apply Pay.weaken (x.oe_leaf_buy h θ)
    intro z hz hu
    obtain ⟨hx,he,_⟩ := leaf_data h.2.2.2.1 h.2.2.2.2 z
    simpa only [posFee,hx,he,mul_one,sq,
      mul_zero,zero_mul,add_zero] using normal_leaf hz hu ht
  exact Pay.weaken (hr θ) fun _ hz hu => oe_yield_pos (r.tree _) ha hw hn hl hz hu ht ht'

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowOE
open Fund GlobalTree EvenRow Finset BridgeLemmas

def sigma (z : ℝ) := if z ≤ 5/16 then (1:ℝ)/2 else 23/100

theorem recover_coeff {z : ℝ} (hz : 0 < z) (hu : z ≤ 5/16) :
    8/5 * c z * z ≤ 3/10 := by
  have hh : c z ≤ 7/12 := by unfold c; linarith
  linarith only [mul_le_mul hh hu hz.le (by norm_num)]

theorem recover_edge {v : Entry} (hv : Chart.cond v) {z : ℝ} (hz : 0 < z)
    (hs : z ≤ 5/16) (hu : z ≤ q) (s : Bool) :
    8/5 * c z * z * |bandSign s * v.b z| ≤ 3/10 * v.x z + v.G z := by
  have hx := (range_line hv.2 hz.le hu).1
  have hb : 0 ≤ v.b 0 := (line_ok hv hz hu).1
  have hc := c_pos hz.le
  rw [abs_mul,abs_bandSign,one_mul,Entry.G,Fund.G]
  have h : |v.b z| ≤ v.x z + |v.e z| := by
    have he := abs_add_le (v.x z) (v.e z)
    rwa [(line_ok hv hz hu).2.2.2,abs_of_nonneg hx] at he
  apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
  linarith only [mul_le_mul_of_nonneg_right (recover_coeff hz hs) hx,
    mul_nonneg (eps_nonneg hu) hb,mul_nonneg (mul_nonneg hc.le hz.le) (abs_nonneg (v.e z))]

theorem recover_square {D z : ℝ} (hz : 0 < z) (hd : 0 ≤ D) (hd' : D ≤ 1) (A : ℝ) :
    6/5*A^2 ≤ 8/5*z*|A| + 5/3*(A-z*D)^2 := by
  have he := sq_abs A
  rcases le_total |A| z with h|h
  · linarith only [mul_le_mul_of_nonneg_right h (abs_nonneg A),he,
      sq_nonneg (A-z*D),sq_nonneg A]
  have h1 : |A| - z ≤ |A-z*D| := by
    have hh := abs_add_le (A-z*D) (z*D)
    rw [sub_add_cancel,abs_of_nonneg (mul_nonneg hz.le hd)] at hh
    linarith only [hh,mul_le_of_le_one_right hz.le hd']
  have h2 := pow_le_pow_left₀ (sub_nonneg.mpr h) h1 2
  rw [sq_abs] at h2
  linarith only [he,h2,sq_nonneg (7*|A|-13*z),sq_nonneg z]

variable {n : ℕ} {s t : Fin n → Bool} {k : Fin n → Chart} {v : Entry}

theorem sigma_reserve (hv : (Chart.node n s t k v).ValidTree) (ha : v.a 0 = 0)
    {θ ω z : ℝ} (ht : θ ≤ 33 / 20) (hw : 10 / 3 ≤ ω) (hz : 0 < z) (hu : z ≤ q) :
    c z * v.a z ^ 2 / z - (4/3-2*θ/3) * (v.a z)^2 + sigma z * (v.a z)^2 ≤
      ω * K z * v.F z ^ 2 + ∑ i, ((3/10)*(k i).entry.x z + (k i).entry.G z) := by
  have hω := mul_le_mul_of_nonneg_right hw (mul_nonneg (K_pos hz.le).le (sq_nonneg (v.F z)))
  unfold sigma
  by_cases hs : z ≤ 5/16
  swap
  · rw [ite_eq_right hs]
    linarith only [signed hv ha hz hu, mul_le_mul_of_nonneg_right ht (sq_nonneg (v.a z)),
      hω, mul_nonneg (K_pos hz.le).le (sq_nonneg (v.F z)),sq_nonneg (v.a z)]
  rw [ite_eq_left hs]
  have he : v.a z = -z * ∑ i, bandSign (s i) * (k i).entry.b z := by
    have ha0 := ha
    rw [hv.2.2.1,Chart.row] at ha0 ⊢
    simp only [zero_mul,sub_zero,mul_one] at ha0
    simp only [mul_sub,mul_one,sum_sub_distrib,ha0,zero_sub]
    rw [neg_mul,mul_sum]
    exact congrArg Neg.neg (sum_congr rfl fun _ _ => by ring)
  have hc := c_pos hz.le
  have h1 : 8/5 * c z * |v.a z| ≤
      ∑ i, ((3/10)*(k i).entry.x z + (k i).entry.G z) := by
    rw [he,abs_mul,abs_neg,abs_of_pos hz,← mul_assoc]
    apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans
    rw [mul_sum]
    exact sum_le_sum fun i _ => recover_edge (hv.1 i).cond_at hz hs hu (s i)
  have hD : 0 ≤ Jet.slope v.a := by
    simpa only [ha,mul_zero] using hv.2.1.1.slope_lower
  have hD' : Jet.slope v.a ≤ 1 := by
    simpa [ha] using hv.2.1.1.slope_upper
  have hsq := recover_square hz hD hD' (v.a z)
  rw [show v.a z - z*Jet.slope v.a = v.F z by rw [Entry.F, Jet.line,ha,zero_add]] at hsq
  have hscale : c z - z*(4/3-2*θ/3) + z/2 ≤ 6/5*c z := by
    unfold c
    linarith only [mul_le_mul_of_nonneg_left ht hz.le]
  apply le_of_mul_le_mul_left _ hz
  have hzK : c z ≤ 2 * K z * z := by
    linarith only [(div_le_iff₀ (show 0 < 2*z by positivity)).mp (K_c hz)]
  rw [mul_add z (c z * v.a z ^ 2 / z - _) _,mul_sub,mul_div_cancel₀ _ hz.ne']
  linarith only [mul_le_mul_of_nonneg_right hscale (sq_nonneg (v.a z)),
    mul_le_mul_of_nonneg_left hsq hc.le,mul_le_mul_of_nonneg_left h1 hz.le,
    mul_le_mul_of_nonneg_right hzK (sq_nonneg (v.F z)), mul_le_mul_of_nonneg_left hω hz.le]

def gain (z φ X Y : ℝ) :=
  -rho0 z * X + 9/20*z^2*X^2 + 1/2*|Y| + 3/2*max 0 (-X/2-Y) + K z*Y^2 +
    φ*(X+Y) - (1/6+2*φ*z/3)*(X+Y)^2

theorem grant (p : Chart) (hv : p.ValidTree) (ha : p.entry.a 0 = 0)
    (hact : p.shape.Active) (hn : ¬LiveLeaf p)
    {θ ω z : ℝ} (ht : θ ≤ 33 / 20) (hw : 10 / 3 ≤ ω) (hz : 0 < z) (hu : z ≤ q) :
    sigma z * (p.entry.a z)^2 + gain z θ (p.entry.x z) (p.entry.e z) ≤ raw p 1 ω θ z := by
  cases p with
  | node n s t k v =>
    have hact' := mul_nonneg (show 0 ≤ C z by linarith only [C_lower hz.le])
      (sub_nonneg.mpr (act_le_sum hact hn))
    have h := sigma_reserve hv ha ht hw hz hu
    rw [sum_add_distrib] at h
    obtain ⟨hb,hx,_,he⟩ := line_ok hv.cond_at hz hu
    change v.x z + v.e z = v.b z at he
    change 0 ≤ v.x z at hx
    change 0 ≤ v.b 0 at hb
    have hh : max 0 (-v.x z/2-v.e z) ≤ max 0 (Fund.r (v.b 0) * v.x z - (v.x z+v.e z)) := by
      apply max_le_max le_rfl
      unfold Fund.r
      linarith only [mul_nonneg hb hx]
    have htb : 0 ≤ Fund.T z * v.b 0 := mul_nonneg
      (le_trans (by norm_num) (T_lower z)) hb
    rw [raw, Chart.charge, childCenter, rowFee, Chart.entry]
    unfold gain Entry.M Fund.M templ
    rw [he] at hh ⊢
    linarith only [hh,h,hact',htb]

end Arbor.LowOE
end
end

section
noncomputable section
namespace Arbor.LowOE

open Fund BridgeLemmas

def mu : ℝ := 0.13035

def clip : ℝ := 0.52899

def ia (z : ℝ) := 1/24 + clip/4 + mu*z*1.85^2
def ib (z : ℝ) := 1/24 + mu*z*1.85*2.45
def ic (z : ℝ) := 1/24 + mu*z*2.45^2
def idd (z : ℝ) := 1/24 + mu*z*1.85*0.85
def ie (z : ℝ) := 1/24 + mu*z*2.45*0.85
def iff0 (z : ℝ) := mu + 1/24 + mu*z*0.85^2

def imagCore (z σ δ Y t : ℝ) :=
  ia z*Y^2 + 2*ib z*Y*t + ic z*t^2 + 2*idd z*Y + 2*ie z*δ*t + iff0 z
    - σ*(Y-t)^2 - (0.45+0.4*δ)*t^2

def disc (z σ δ : ℝ) := σ+0.45+0.4*δ-ic z
def px (z σ δ p : ℝ) := disc z σ δ * (p+σ-ia z) - (ib z+σ)^2
def lin (z σ δ : ℝ) := 2*(disc z σ δ*idd z + ie z*δ*(ib z+σ))
def off (z σ δ H : ℝ) := disc z σ δ * (H-iff0 z) - (ie z*δ)^2

structure Grid (z σ δ H p L : ℝ) : Prop where
  dp : 0 < disc z σ δ
  b0 : 0 ≤ lin z σ δ
  b1 : lin z σ δ ≤ disc z σ δ * L
  p0 : 0 ≤ px z σ δ p
  c0 : 0 ≤ off z σ δ H
  p1 : 0 < px z σ δ 1.5
  ds : (0.35 * disc z σ δ - lin z σ δ)^2 ≤ 4 * px z σ δ 1.5 * off z σ δ H

theorem imag_id (z σ δ H p L Y t : ℝ) :
    disc z σ δ * (H + p*Y^2 + L*|Y| - imagCore z σ δ Y t) =
      (disc z σ δ*t - ((ib z+σ)*Y+ie z*δ))^2 +
      px z σ δ p * Y^2 + off z σ δ H + disc z σ δ*L*|Y| - lin z σ δ*Y := by
  unfold px off lin imagCore disc
  ring

def Cap (z σ δ H p L : ℝ) : Prop :=
  ∀ Y t, imagCore z σ δ Y t ≤ H + p*Y^2 + L*|Y| ∧
    imagCore z σ δ Y t ≤ H + 1.5*Y^2 + 0.35*|Y|

theorem Grid.cap {z σ δ H p L : ℝ} (h : Grid z σ δ H p L) : Cap z σ δ H p L := by
  intro Y t
  have hs := sq_nonneg (disc z σ δ*t - ((ib z+σ)*Y+ie z*δ))
  have hy := mul_le_mul_of_nonneg_left (le_abs_self Y) h.b0
  constructor
  · rw [← sub_nonneg]
    apply nonneg_of_mul_nonneg_right _ h.dp
    rw [imag_id]
    linarith only [hs,hy,h.c0,mul_nonneg h.p0 (sq_nonneg Y),
      mul_le_mul_of_nonneg_right h.b1 (abs_nonneg Y)]
  rw [← sub_nonneg]
  apply nonneg_of_mul_nonneg_right _ h.dp
  rw [imag_id]
  have hq : 0 ≤ px z σ δ 1.5 * Y^2 + off z σ δ H +
      (0.35*disc z σ δ-lin z σ δ)*|Y| := by
    apply nonneg_of_mul_nonneg_right _ h.p1
    have hx := sq_nonneg (2*px z σ δ 1.5 * |Y| + (0.35*disc z σ δ-lin z σ δ))
    rw [← sq_abs Y]
    linarith only [hx,h.ds]
  linarith only [hs,hy,hq]

theorem cap_interp {z a b σ δ A B p L H : ℝ} (ha : a ≤ z) (hb : z ≤ b) (hab : a < b)
    (hA : Cap a σ δ A p L) (hB : Cap b σ δ B p L)
    (hh : (b-z)*A+(z-a)*B ≤ (b-a)*H) : Cap z σ δ H p L := by
  intro X t
  have he : (b-z)*imagCore a σ δ X t + (z-a)*imagCore b σ δ X t =
      (b-a)*imagCore z σ δ X t := by
    unfold imagCore ia ib ic idd ie iff0
    ring
  constructor
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
    linarith only [he,hh,mul_le_mul_of_nonneg_left (hA X t).1 (sub_nonneg.mpr hb),
      mul_le_mul_of_nonneg_left (hB X t).1 (sub_nonneg.mpr ha)]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  linarith only [he,hh,mul_le_mul_of_nonneg_left (hA X t).2 (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_left (hB X t).2 (sub_nonneg.mpr ha)]

end Arbor.LowOE
end
end

section
noncomputable section
namespace Arbor.LowOE

open Fund BridgeLemmas

theorem grid_0_0 : Grid 0 (1/2) 0 (0.211) 0.96 0.252 := by
  constructor <;> norm_num [px, off, lin, disc, ia, ib, ic, idd, ie, iff0, mu, clip, q]

theorem grid_0_1 : Grid 0.276 (1/2) 0 (0.211) 0.96 0.252 := by
  constructor <;> norm_num [px, off, lin, disc, ia, ib, ic, idd, ie, iff0, mu, clip, q]

theorem grid_0_2 : Grid (5/16) (1/2) 0 (0.119+(5/16)/3) 0.96 0.252 := by
  constructor <;> norm_num [px, off, lin, disc, ia, ib, ic, idd, ie, iff0, mu, clip, q]

theorem grid_0_3 : Grid (5/16) (0.23) 0 (0.119+(5/16)/3) 0.96 0.252 := by
  constructor <;> norm_num [px, off, lin, disc, ia, ib, ic, idd, ie, iff0, mu, clip, q]

theorem grid_0_4 : Grid q (0.23) 0 (0.119+q/3) 0.96 0.252 := by
  constructor <;> norm_num [px, off, lin, disc, ia, ib, ic, idd, ie, iff0, mu, clip, q]

theorem grid_1_0 : Grid 0 (1/2) 1 (0.211) 0.5 0.47 := by
  constructor <;> norm_num [px, off, lin, disc, ia, ib, ic, idd, ie, iff0, mu, clip, q]

theorem grid_1_1 : Grid 0.276 (1/2) 1 (0.211) 0.5 0.47 := by
  constructor <;> norm_num [px, off, lin, disc, ia, ib, ic, idd, ie, iff0, mu, clip, q]

theorem grid_1_2 : Grid (5/16) (1/2) 1 (0.119+(5/16)/3) 0.5 0.47 := by
  constructor <;> norm_num [px, off, lin, disc, ia, ib, ic, idd, ie, iff0, mu, clip, q]

theorem grid_1_3 : Grid (5/16) (0.23) 1 (0.119+(5/16)/3) 0.5 0.47 := by
  constructor <;> norm_num [px, off, lin, disc, ia, ib, ic, idd, ie, iff0, mu, clip, q]

theorem grid_1_4 : Grid q (0.23) 1 (0.119+q/3) 0.5 0.47 := by
  constructor <;> norm_num [px, off, lin, disc, ia, ib, ic, idd, ie, iff0, mu, clip, q]

end Arbor.LowOE
end
end

section
noncomputable section
namespace Arbor.LowOE
open Fund BridgeLemmas

variable {z δ p L x B S F ε ξ : ℝ}

theorem grid_cap (hz : 0 < z) (hu : z ≤ q)
    (g₀ : Grid 0 (1/2) δ 0.211 p L) (g₁ : Grid 0.276 (1/2) δ 0.211 p L)
    (g₂ : Grid (5/16) (1/2) δ (0.119+(5/16)/3) p L)
    (g₃ : Grid (5/16) 0.23 δ (0.119+(5/16)/3) p L)
    (g₄ : Grid q 0.23 δ (0.119+q/3) p L) :
    Cap z (sigma z) δ (C z) p L := by
  have hh := LowRow.c_line hz.le
  rw [sigma]
  split
  · rename_i hs
    rcases le_total z 0.276 with h|h
    · exact cap_interp hz.le h (by norm_num) g₀.cap g₁.cap (by linarith only [C_lower hz.le])
    exact cap_interp h hs (by norm_num) g₁.cap g₂.cap (by linarith only [hh])
  rename_i hs
  rw [show (23:ℝ)/100 = 0.23 by norm_num]
  refine cap_interp (le_of_not_ge hs) hu (by norm_num [q]) g₃.cap g₄.cap ?_
  unfold q
  linarith only [hh]

def vIm (z ξ B ε S F : ℝ) :=
  mu + (B+ε*S+ε)^2/24 + mu*z*(1.85*B+2.45*(ε*S)+0.85*ε)^2 + ξ/4*B^2 -
  0.45*S^2 - 0.4*F^2 - sigma z*(B-ε*S)^2

def imBudget (z x B : ℝ) :=
  C z + Fund.M z 0 x (B-x) + (2*K z - 0.28)*(B-x)^2

theorem base_compare (hε : ε = 1 ∨ ε = -1) (hξ : ξ ≤ clip) (z B S F : ℝ) :
    vIm z ξ B ε S F ≤ imagCore z (sigma z) 1 (ε*B) S + 0.4*(S^2-F^2) := by
  have h := mul_le_mul_of_nonneg_right hξ (sq_nonneg B)
  unfold vIm imagCore ia ib ic idd ie iff0
  rcases hε with rfl|rfl <;> linarith only [h]

theorem compare_im (hz : 0 < z) (hu : z ≤ q) (hε : ε = 1 ∨ ε = -1)
    (hξ : ξ ≤ clip) (hF : S ≤ F) (B : ℝ) :
    (vIm z ξ B ε S F ≤ C z + 1.5*B^2 + 0.35*|B|) ∧
    (vIm z ξ B ε S F ≤ C z + 0.5*B^2 + 0.47*|B| ∨
     vIm z ξ B ε S F ≤ C z + 0.96*B^2 + 0.252*|B|) := by
  have hb := base_compare hε hξ z B S F
  rcases le_total 0 S with hs|hs
  · have h : vIm z ξ B ε S F ≤ imagCore z (sigma z) 1 (ε*B) S := by
      linarith only [hb,pow_le_pow_left₀ hs hF 2]
    obtain ⟨h1,h2⟩ := grid_cap hz hu grid_1_0 grid_1_1 grid_1_2 grid_1_3 grid_1_4 (ε*B) S
    rcases hε with rfl|rfl <;> simp only [one_mul,neg_one_mul,abs_neg,neg_sq] at * <;>
      exact ⟨h.trans h2, Or.inl (h.trans h1)⟩
  have h : vIm z ξ B ε S F ≤ imagCore z (sigma z) 0 (ε*B) S := by
    have he : 0 ≤ ie z := by unfold ie mu; positivity
    unfold imagCore at hb ⊢
    linarith only [hb,mul_nonpos_of_nonneg_of_nonpos he hs,sq_nonneg F]
  obtain ⟨h1,h2⟩ := grid_cap hz hu grid_0_0 grid_0_1 grid_0_2 grid_0_3 grid_0_4 (ε*B) S
  rcases hε with rfl|rfl <;> simp only [one_mul,neg_one_mul,abs_neg,neg_sq] at * <;>
    exact ⟨h.trans h2, Or.inr (h.trans h1)⟩

theorem rho_lo (hu : z ≤ q) : 0.005 ≤ rho0 z := by
  unfold q at hu
  unfold rho0
  apply le_min (by norm_num)
  apply le_min <;> linarith only [hu]

theorem rho_hi (z : ℝ) : rho0 z ≤ 0.26 := by
  apply le_trans (min_le_left _ _)
  norm_num

theorem budget_bound (hz : 0 < z) (x B : ℝ) :
    C z - rho0 z*x + 0.5*|B-x| + 1.5*max 0 (x/2-B) + 1.5*(B-x)^2 ≤ imBudget z x B := by
  have h := mul_le_mul_of_nonneg_right (K_lower hz) (sq_nonneg (B-x))
  rw [imBudget,Fund.M,Fund.r,templ]
  rw [show (1/2+11/50*0)*x-(x+(B-x)) = x/2-B by ring]
  linarith only [h,sq_nonneg (B-x),mul_nonneg (sq_nonneg z) (sq_nonneg x)]

theorem im_positive (hz : 0 < z) (hu : z ≤ q) (hx : 0 ≤ x) (hxz : x ≤ z)
    (hb : 0 ≤ B) (hp : 0 ≤ p) (hp' : p ≤ 1) (hl : p*z+L ≤ 1.16-2*rho0 z) :
    C z + p*B^2 + L*|B| - 1.65*B + 0.495*x ≤ imBudget z x B := by
  apply le_trans _ (budget_bound hz x B)
  rw [abs_of_nonneg hb]
  have he := mul_le_mul_of_nonneg_right hl hb
  have h0 := rho_lo hu
  rcases le_total B x with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have hk : 0 ≤ 2*rho0 z-0.01 := by linarith only [h0]
    have hK : 2*rho0 z-0.01 ≤ 1.5 := by linarith only [rho_hi z]
    linarith only [he,mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (h.trans hxz) hb) hp,
      mul_le_mul_of_nonneg_left (le_max_right 0 (x/2-B)) hk,
      mul_le_mul_of_nonneg_right hK (le_max_left 0 (x/2-B)),sq_nonneg (B-x)]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  have hq : z ≤ 1/2 := by unfold q at hu; linarith only [hu]
  have hee := sub_nonneg.mpr h
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hxz hee) hp
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxz hb) hp
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul hp' hq hz.le zero_le_one) hee
  linarith only [he,hh,h1,h2,mul_le_mul_of_nonneg_right hp' (sq_nonneg (B-x)),
    mul_le_mul_of_nonneg_right h0 hx,mul_le_mul_of_nonneg_right h0 hee,
    sq_nonneg (B-x),le_max_left 0 (x/2-B),hee]

theorem v_imag (hz : 0 < z) (hu : z ≤ q) (hx : 0 ≤ x) (hxz : x ≤ z)
    (hε : ε = 1 ∨ ε = -1) (hξ : ξ ≤ clip) (hF : S ≤ F) (B : ℝ) :
    vIm z ξ B ε S F - 1.65*B + 0.495*x ≤ imBudget z x B := by
  obtain ⟨hn,hp⟩ := compare_im hz hu hε hξ hF B
  rcases le_total 0 B with hb|hb
  · have hr : rho0 z ≤ (1-z)/3 := (min_le_right _ _).trans (min_le_right _ _)
    unfold q at hu
    rcases hp with hp|hp
    · exact le_trans (by linarith only [hp])
        (im_positive (p:=0.5) (L:=0.47) hz hu hx hxz hb (by norm_num) (by norm_num)
          (by linarith only [hr,hz]))
    exact le_trans (by linarith only [hp])
      (im_positive (p:=0.96) (L:=0.252) hz hu hx hxz hb (by norm_num) (by norm_num)
        (by linarith only [hr,hu]))
  apply le_trans _ (budget_bound hz x B)
  rw [abs_of_nonpos hb] at hn
  rw [abs_of_nonpos (sub_nonpos.mpr (hb.trans hx))]
  linarith only [hn,mul_le_mul_of_nonneg_right (rho_hi z) hx,
    le_max_right 0 (x/2-B),mul_nonpos_of_nonpos_of_nonneg hb hx,sq_nonneg x,hx]

end Arbor.LowOE
end
end

section
noncomputable section
namespace Arbor.LowOE
open Fund BridgeLemmas

def tc : ℝ := 1.22

def uIm (z f B ε S : ℝ) :=
  (B+ε*S+ε)^2/24 + tc*z*B^2 + 1.2*mu*f*(1.85*B+2.45*(ε*S)+0.85*ε)-0.45*S^2

theorem u_im_cap {z f ε : ℝ} (hu : z ≤ q) (hε : ε = 1 ∨ ε = -1)
    (hf : 0 ≤ f) (hf' : f ≤ 1) (B S : ℝ) :
    uIm z f B ε S ≤ 0.56*B^2+0.44*|B|+0.32 := by
  have h1 : |B+ε*S+ε| ≤ |B|+|S|+1 := by
    have h := (abs_add_le (B+ε*S) ε).trans (add_le_add_left (abs_add_le B (ε*S)) |ε|)
    rcases hε with rfl|rfl <;> simpa using h
  have h2 : f*(1.85*B+2.45*(ε*S)+0.85*ε) ≤ 1.85*|B| + 2.45*|S| + 0.85 := by
    have ha : 1.85*B+2.45*(ε*S)+0.85*ε ≤ 1.85*|B| + 2.45*|S| + 0.85 := by
      rcases hε with rfl|rfl <;> linarith only [le_abs_self B,le_abs_self S,neg_le_abs S]
    exact (mul_le_mul_of_nonneg_left ha hf).trans
      (mul_le_of_le_one_left (by positivity) hf')
  have hs := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at hs
  have hb := mul_le_mul_of_nonneg_right hu (sq_nonneg B)
  unfold q at hb
  have hc := sq_nonneg (|S| - 5/49*|B| - 0.572)
  unfold uIm tc mu
  linarith only [h2,hs,hb,hc,sq_abs B,sq_abs S,abs_nonneg B,abs_nonneg S,
    mul_nonneg (abs_nonneg B) (abs_nonneg S),sq_nonneg S,sq_nonneg B]

theorem u_imag {z f x ε : ℝ} (hz : 0 < z) (hu : z ≤ q) (hx : 0 ≤ x) (hxz : x ≤ z)
    (hε : ε = 1 ∨ ε = -1) (hf : 0 ≤ f) (hf' : f ≤ 1) (B S : ℝ) :
    uIm z f B ε S + 0.495*x ≤ imBudget z x B - C z + 0.95 := by
  have h0 := budget_bound hz x B
  have h1 := u_im_cap hu hε hf hf' B S
  have hxq := hxz.trans hu
  unfold q at hxq
  have h2 := abs_add_le (B-x) x
  rw [sub_add_cancel,abs_of_nonneg hx] at h2
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [sq_abs] at h3
  have hs := sq_nonneg (|B-x| - 0.212)
  have he := sq_abs (B-x)
  linarith only [h0,h1,h2,h3,hxq,pow_le_pow_left₀ hx hxq 2,
    mul_le_mul_of_nonneg_right hxq (abs_nonneg (B-x)),
    hs, he, sq_nonneg (B-x), abs_nonneg (B-x),
    mul_le_mul_of_nonneg_right (rho_hi z) hx,le_max_left (0:ℝ) (x/2-B)]

end Arbor.LowOE
end
end

section
noncomputable section
namespace Arbor.LowOE
open Fund GlobalTree EvenRow LowKernel LowRow

variable {W : Type*} [Fintype W] {A : W → W → Prop} {sp : SpeSplit A (bias A)}
  {r : Base} {cap : Fin 3 → ℝ}

def tipMax : ℝ := 0.19*clip

def Mode (φ ξ ν νj : ℝ) : Prop :=
  (φ = 3/4 ∧ ξ = 0 ∧ ν = 0 ∧ νj = 0) ∨
  (φ = 3/4 ∧ ξ = clip ∧ ν = tipMax ∧ νj = tipMax) ∨
  (φ = 33/20 ∧ ξ = clip ∧ ν = 0 ∧ (νj = 0 ∨ νj = tipMax))

def PaysAt (z φ X Y A p : ℝ) : Prop :=
  (X = 1 ∧ Y = 0 ∧ A = 0 ∧ p = leafCap z + φ*leafCoef) ∨
  sigma z*A^2 + gain z φ X Y ≤ p

def Provides (r : Base) (P : ℝ → Spec) : Prop :=
  ∀ φ : ℝ, φ ≤ 33/20 → ∀ z, 0 < z → z ≤ q →
    PaysAt z φ ((r.c r.i).entry.x z) ((r.c r.i).entry.e z) ((r.c r.i).entry.a z) (P φ z)

theorem obtain_fee (x : Book sp r cap)
    (he : x.leaf r.i ∨ (∃ w, 10/3 ≤ w ∧ x.raw r.i w ∧ ¬LiveLeaf (r.c r.i)
      ∧ (r.c r.i).shape.Active)) (hai : (r.c r.i).entry.a 0 = 0) :
    ∃ P : ℝ → Spec, (∀ φ, x.buys r.i φ (P φ)) ∧ Provides r P := by
  rcases he with he|⟨w,hw,hr,hn,ha⟩
  · refine ⟨_,x.oe_leaf_buy he,?_⟩
    intro φ _ z _ _
    obtain ⟨hx,he',_⟩ := leaf_data he.2.2.2.1 he.2.2.2.2 z
    exact .inl ⟨hx,he',congrFun he.2.2.2.1 z,rfl⟩
  exact ⟨_,hr,fun _ hφ _ hz hu => Or.inr (grant _ (r.tree r.i) hai ha hn hφ hw hz hu)⟩

def right (r : Base) (P : ℝ → Spec) (φ z : ℝ) :=
  r.p.charge r.χ r.ω z + P φ z + rates (r.c r.j).entry 1 (9/20) z + extraPay (r.c r.j).entry z

def aux (r : Base) (z : ℝ) :=
  ((yr (remA r.v) (r.c r.j).entry.b z)^2/z +
    (yi r.v.b (side (r.t r.j) (r.c r.j)) z)^2)/6

def qReal (r : Base) :=
  qr (remA r.v) (r.c r.j).entry.b (r.c r.i).entry.b (r.c r.l).entry.b oe.k oe.d

def qImag (r : Base) :=
  qi r.v.b (side (r.t r.j) (r.c r.j)) (side (r.t r.i) (r.c r.i))
    (side (r.t r.l) (r.c r.l)) oe.k oe.d

def VClause (r : Base) (P : ℝ → Spec) : Prop :=
  ∀ {φ ξ ν νj z : ℝ}, Mode φ ξ ν νj → 0 < z → z ≤ q →
    aux r z + mu * ((qReal r z)^2 + z*(qImag r z)^2) +
      ξ*(0.625*(remA r.v z)^2/z + (r.v.b z)^2/4) +
      νj*(r.c r.j).entry.b z - ν*(r.c r.i).entry.b z -
      (33/20)*r.v.b z + rates r.v (33/20) 0 z ≤ right r P φ z

def UClause (r : Base) (P : ℝ → Spec) : Prop :=
  ∀ {f z : ℝ}, 0 ≤ f → f ≤ 1 → 0 < z → z ≤ q →
    aux r z + tc*((1+remA r.v z)^2 + z*(r.v.b z)^2) +
      1.2 * mu * f * qImag r z + rates r.v (33/20) 0 z ≤ right r P (33/20) z + 2.08

def PointLaw (r : Base) : Prop :=
  ∀ {P : ℝ → Spec}, Provides r P → (r.c r.l).entry.b = (fun _ => 0) →
    (r.c r.l).entry.a = (fun _ => 1) → (r.c r.i).entry.a 0 = 0 →
    (r.c r.j).entry.a 0 = 1 → 2 ≤ r.χ → VClause r P ∧ UClause r P

end Arbor.LowOE
end
end

section
noncomputable section
namespace Arbor.LowOE
open Fund GlobalTree EvenRow BridgeLemmas

def Z (z : ℝ) := 2*c z*z
def ce (z φ : ℝ) := 1/6 + 2*φ*z/3
def tilt (z : ℝ) := max 0 (z-0.3171)
def yReserve (z : ℝ) := 0.313 + 3.9*tilt z
def price (z : ℝ) := if z ≤ 0.37 then (0.21:ℝ) else 0.245

variable {z φ X Y A p L ν νj ξ m : ℝ}

theorem Z_nn (hz : 0 < z) : 0 ≤ Z z := by
  unfold Z; have := c_pos hz.le; positivity

theorem Mode.val (h : Mode φ ξ ν νj) :
    3/4 ≤ φ ∧ φ ≤ 33/20 ∧ 0 ≤ ν ∧ ν ≤ νj ∧ νj ≤ 0.10051 ∧ ξ ≤ clip ∧
      φ + ν ≤ 33/20 ∧ (φ=3/4 ∧ ν=νj ∨ φ=33/20) := by
  rcases h with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl|rfl⟩ <;>
    norm_num [tipMax,clip]

theorem price_range (z : ℝ) : 0.21 ≤ price z ∧ price z ≤ 0.245 := by
  unfold price; split <;> norm_num

theorem ce_bound (hz : 0 < z) (hu : z ≤ q) (hl : 3/4 ≤ φ) (hh : φ ≤ 33/20) :
    0 ≤ ce z φ ∧ ce z φ ≤ 0.616 ∧ -0.106 ≤ φ-2*ce z φ ∧ yReserve z ≤ K z - ce z φ := by
  have hK := K_bridge hz
  have hK' : 0.9294 + 3.9*tilt z ≤ K z := by
    apply le_trans _ hK
    unfold KFork
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    unfold tilt
    rw [show (0.3171:ℝ) = 3171/10000 by norm_num, show (3.9:ℝ) = 39/10 by norm_num,
      show (0.9294:ℝ) = 9294/10000 by norm_num]
  unfold q at hu
  have hm := mul_le_mul hh hu hz.le (by norm_num)
  have hn := mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ φ)
  unfold ce yReserve
  have hφ : 0 < φ := by linarith
  refine ⟨by positivity,?_,?_,?_⟩ <;> linarith only [hm,hn,hK',hl]

theorem linear_penalty {Y X N c₀ b d : ℝ}
    (hx0 : 0 ≤ X) (h0 : 0 ≤ b) (h1 : b ≤ 1.5) (hd : 0 ≤ d)
    (hn : -c₀ ≤ N) (hp : N ≤ c₀+b+d) :
    -(b*X/2) - d*|Y| ≤ N*Y + c₀*|Y| + 1.5*max 0 (-X/2-Y) := by
  have hx := le_max_right (0:ℝ) (-X/2-Y)
  have hx' := le_max_left (0:ℝ) (-X/2-Y)
  rcases le_total 0 Y with h|h
  · rw [abs_of_nonneg h]
    linarith only [mul_nonneg h0 hx0,mul_le_mul_of_nonneg_right hn h,mul_nonneg hd h,hx',
      mul_le_mul_of_nonneg_left hx h0,mul_le_mul_of_nonneg_right h1 hx']
  rw [abs_of_nonpos h]
  linarith only [mul_le_mul_of_nonpos_right hp h,mul_le_mul_of_nonneg_left hx h0,
    mul_le_mul_of_nonneg_right h1 hx']

theorem price_raw (hz : 0 < z) (hu : z ≤ q) (hx : 0 ≤ X) (hx' : X ≤ 1)
    (hl : 3/4 ≤ φ) (hh : φ ≤ 33/20) (hn : 0 ≤ ν)
    {a d : ℝ} (hd : 0 ≤ d) (ht : φ+ν+a ≤ 2)
    (hL : -Z z ≤ L) (hL' : L ≤ Z z+a+d)
    (hM : m ≤ φ+ν-rho0 z-(ce z φ-0.45*z^2)*X)
    (hM' : m ≤ (φ+ν+0.5-a)/2-rho0 z+0.45*z^2*X) :
    m*X + (K z - ce z φ)*Y^2 - d*|Y| ≤
      gain z φ X Y + ν*(X+Y) + L*Y + Z z*|Y| := by
  obtain ⟨hc,_,hlo,_⟩ := ce_bound hz hu hl hh
  let b := max 0 (φ+ν-0.5+a-2*ce z φ*X)
  have h0 : 0 ≤ b := le_max_left _ _
  have h1 : b ≤ 1.5 := max_le (by norm_num) (by linarith only [ht,mul_nonneg hc hx])
  have h2 : -(0.5+Z z) ≤ L+φ+ν-2*ce z φ*X := by
    linarith only [hL,hn,hlo,mul_le_mul_of_nonneg_left hx' hc]
  have h3 : L+φ+ν-2*ce z φ*X ≤ 0.5+Z z+b+d := by
    unfold b
    linarith only [hL',le_max_right (0:ℝ) (φ+ν-0.5+a-2*ce z φ*X)]
  have h4 : m ≤ φ+ν-rho0 z-(ce z φ-0.45*z^2)*X-b/2 := by
    unfold b
    rcases le_total 0 (φ+ν-0.5+a-2*ce z φ*X) with h|h
    · rw [max_eq_right h]; linarith only [hM']
    rw [max_eq_left h]; linarith only [hM]
  have he := linear_penalty (X:=X) (Y:=Y) hx h0 h1 hd h2 h3
  have hf := mul_le_mul_of_nonneg_right h4 hx
  unfold gain
  unfold ce at he hf ⊢
  linarith only [he,hf]

theorem leaf_lower (_hz : 0 < z) (hl : 3/4 ≤ φ) :
    price z ≤ leafCap z + φ * leafCoef := by
  have h : muStar z ≤ 0.447 := by unfold muStar; split_ifs <;> norm_num
  unfold price leafCap
  have hh := mul_le_mul hl leaf_gt.le (by norm_num) (by linarith only [hl])
  split
  · linarith only [hh,h,sq_nonneg z]
  rename_i hs
  have hs' : 0.37 ≤ z := le_of_not_ge hs
  linarith only [hh,h,pow_le_pow_left₀ (by norm_num) hs' 2]

theorem p_at_zero (hz : 0 < z) (hu : z ≤ q) (hx : 0 ≤ X) (hx' : X ≤ 1)
    (hm : Mode φ ξ ν νj) :
    price z + νj ≤ φ+ν-rho0 z-(ce z φ-0.45*z^2)*X ∧
    (X ≤ z → 0.35 + νj/2 ≤ φ+ν-rho0 z-(ce z φ-0.45*z^2)*X) := by
  obtain ⟨hl,hh,hn,hn',hj,_,_,hcomb⟩ := hm.val
  have h0 : 0 ≤ νj := hn.trans hn'
  have hR : rho0 z ≤ (1-z)/3 := (min_le_right _ _).trans (min_le_right _ _)
  have ht := rho_hi z
  have hc := ce_bound hz hu hl hh
  have h1 := pow_le_pow_left₀ hz.le hu 2
  unfold q at hu h1
  rcases hcomb with ⟨rfl,rfl⟩ | rfl
  · have hcc : 0 ≤ ce z (3/4) - 0.45*z^2 := by
      unfold ce
      linarith only [h1,hz]
    have hcd : ce z (3/4) - 0.45*z^2 ≤ 0.30 := by
      unfold ce
      linarith only [sq_nonneg (z-49/120),hu]
    have hA := mul_le_mul_of_nonneg_left hx' hcc
    constructor
    · unfold price
      unfold ce at hA ⊢
      split
      · linarith only [hA,hR,sq_nonneg (z-5/27)]
      rename_i he
      linarith only [hA,hR,sq_nonneg (z-0.37),he]
    intro hs
    linarith only [ht,hu,h0,mul_le_mul_of_nonneg_right hcd hx,hs]
  have ha := mul_le_mul_of_nonneg_left hx' hc.1
  have hb := mul_nonneg (sq_nonneg z) hx
  constructor
  · linarith only [ha,hb,hc.2.1,ht,(price_range z).2,hn,hj]
  intro _
  linarith only [ha,hb,hc.2.1,ht,hn,hj]

end Arbor.LowOE
end
end

section
noncomputable section
namespace Arbor.LowOE
open Fund GlobalTree EvenRow BridgeLemmas

variable {z φ X Y A p L ν νj ξ m : ℝ}

theorem pay_v (hz : 0 < z) (hu : z ≤ q) (hx : 0 ≤ X) (hx' : X ≤ 1)
    (hm : Mode φ ξ ν νj) (hL : -Z z ≤ L) (hL' : L ≤ Z z + 0.03)
    (hp : PaysAt z φ X Y A p)
    (hchoice : m = price z + νj ∨ (X ≤ z ∧ m = 0.35 + νj/2)) :
    sigma z*A^2 + m*X + yReserve z*Y^2 ≤
      p + ν*(X+Y) + L*Y + Z z*|Y| := by
  obtain ⟨hl,hh,hn,hn',hj,_,hc,hcomb⟩ := hm.val
  have hM := p_at_zero hz hu hx hx' hm
  have hb : m ≤ 0.35+νj/2 := by
    rcases hchoice with h|h
    · linarith only [h,hj,(price_range z).2]
    exact h.2.le
  have hM₀ : m ≤ φ+ν-rho0 z-(ce z φ-0.45*z^2)*X := by
    rcases hchoice with h|h
    · exact h.le.trans hM.1
    exact hb.trans (hM.2 h.1)
  have hM₁ : m ≤ (φ+ν+0.5-0.03)/2-rho0 z+0.45*z^2*X := by
    have hs : 3/4 + νj ≤ φ + ν := by
      rcases hcomb with ⟨ha,he⟩ | ha
      · linarith only [ha,he]
      linarith only [ha,hn,hj]
    linarith only [hs,hb,rho_hi z,mul_nonneg (sq_nonneg z) hx]
  rcases hp with ⟨rfl,rfl,rfl,rfl⟩|hp
  · have ht : m = price z + νj := hchoice.resolve_right <|
      fun h => (not_le_of_gt q_lt) (h.1.trans hu)
    simp only [sq,mul_zero,abs_zero, add_zero,mul_one,zero_add]
    rcases hcomb with ⟨rfl,rfl⟩|h
    · linarith only [ht,leaf_lower hz hl]
    have hn' := leaf_lower hz (show 3/4 ≤ (3:ℝ)/4 by norm_num)
    rw [h]
    linarith only [ht,hn',leaf_gt,hj,hn]
  have hc1 := price_raw (a := 0.03) (d := 0) (Y:=Y) hz hu hx hx' hl hh hn le_rfl
    (by linarith only [hc]) hL (by linarith only [hL']) hM₀ hM₁
  linarith only [hp,hc1,mul_le_mul_of_nonneg_right (ce_bound hz hu hl hh).2.2.2 (sq_nonneg Y)]

theorem pay_u (hz : 0 < z) (hu : z ≤ q) (hx : 0 ≤ X) (hx' : X ≤ 1)
    (hL : -Z z ≤ L) (hL' : L ≤ Z z + 0.451) (hp : PaysAt z (33/20) X Y A p) :
    0.58*X + 0.313*Y^2 - 0.101*|Y| ≤ p + L*Y + Z z*|Y| := by
  have ht : (3:ℝ)/4 ≤ 33/20 := by norm_num
  obtain ⟨hc,hc',_,hk⟩ := ce_bound hz hu ht le_rfl
  rcases hp with ⟨rfl,rfl,rfl,rfl⟩|hp
  · have hh : muStar z ≤ 0.447 := by unfold muStar;split_ifs <;> norm_num
    simp only [abs_zero,sq,mul_zero,mul_one,sub_zero,add_zero]
    unfold leafCap
    linarith only [leaf_gt,hh,sq_nonneg z]
  have h0 : 0 ≤ sigma z := by unfold sigma;split <;> norm_num
  have h := price_raw (a := 0.35) (d := 0.101) (Y:=Y) (m := 0.58) (ν := 0)
    hz hu hx hx' ht le_rfl le_rfl (by norm_num) (by norm_num) hL
    (by linarith only [hL'])
    (by linarith only [rho_hi z,mul_nonneg (sq_nonneg z) hx,hc',
      mul_le_mul_of_nonneg_left hx' hc])
    (by linarith only [rho_hi z,mul_nonneg (sq_nonneg z) hx])
  have hb : 0.313 ≤ K z - ce z (33/20) := by
    unfold yReserve tilt at hk
    linarith only [hk,le_max_left (0:ℝ) (z-0.3171)]
  linarith only [hp,mul_nonneg h0 (sq_nonneg A),h,mul_le_mul_of_nonneg_right hb (sq_nonneg Y)]

end Arbor.LowOE
end
end

section
noncomputable section
namespace Arbor.LowOE
open Fund

structure Region (z D x X w : ℝ) : Prop where
  hz : 0 < z
  hu : z ≤ q
  hd : 0 ≤ D
  hd1 : D ≤ 1
  hx : 0 ≤ x
  hx1 : x ≤ 1
  hX : 0 ≤ X
  hX1 : X ≤ 1
  hw : 0 ≤ w
  gapL : -(1-z/q) ≤ D-(X-x)
  gapU : D-(X-x) ≤ 2*(1-z/q)
  flat : z < x → X-x ≤ D
  rev : X < x → X ≤ z ∧ 1-2*z ≤ x ∧ x ≤ 1-z/q+z ∧ x-X ≤ 1-z/q ∧
    (0.16 ≤ z → 0.026 ≤ w)

def room (z D x X w e y p : ℝ) :=
  20/9*K z*(z*(x+e-(X+y))+z*D)^2 + 0.30*x + 0.28*e^2 + 0.245*max 0 e +
  Z z*(|e|+|y|) + w + p

def UReal : Prop :=
  ∀ {z D x X w e y p A : ℝ}, Region z D x X w →
    PaysAt z (33/20) X y A p →
    let R := z*(x+e-(X+y))
    (R+z*(x+e))^2/(24*z) + tc*(1+R)^2 ≤ room z D x X w e y p + 1.341

def VReal : Prop :=
  ∀ {z D x X w e y p A φ ξ ν νj : ℝ}, Region z D x X w →
    PaysAt z φ X y A p → Mode φ ξ ν νj →
    let R := z*(x+e-(X+y))
    (R+z*(x+e))^2/(24*z) + mu*(1+1.85*R+2.45*z*(x+e))^2 +
    ξ*(0.625*R^2/z) + νj*(x+e)-ν*(X+y) + sigma z*A^2 ≤ room z D x X w e y p + mu

end Arbor.LowOE
end
end

section
noncomputable section
namespace Arbor.LowOE
open Fund

def smoothA (z : ℝ) := tc*z^2 + z/24
def smoothL (z D x : ℝ) := 2*tc*z + z*x/12 - 2*smoothA z*D
def smoothN (z D x : ℝ) := smoothL z D x + z*(x-D)/12

variable {z D x X w : ℝ}

theorem smooth_coef (h : Region z D x X w) :
    z ≤ smoothL z D x ∧ smoothL z D x ≤ 2.524*z ∧
    smoothL z D x ≤ Z z + 0.451 ∧
    0 ≤ smoothN z D x ∧ smoothN z D x ≤ Z z + 0.485 := by
  have hz := h.hz
  have hA : 0 ≤ smoothA z := by unfold smoothA tc; positivity
  have hx := mul_nonneg hz.le h.hx
  have hx1 := mul_le_mul_of_nonneg_left h.hx1 hz.le
  have hd := mul_nonneg hA h.hd
  have hd1 := mul_le_mul_of_nonneg_left h.hd1 hA
  have hu := mul_le_mul_of_nonneg_left h.hu hz.le
  unfold q at hu
  have hL : z ≤ smoothL z D x := by
    unfold smoothL
    unfold smoothA tc at hd1 ⊢
    linarith only [hd1,hx,hu,hz]
  have hU : smoothL z D x ≤ (2*1.22+1/12)*z := by
    unfold smoothL tc
    linarith only [hx1,hd]
  refine ⟨hL,by linarith only [hU,hz],?_,?_,?_⟩
  · unfold Z c
    linarith only [hU,sq_nonneg (z-657/1600)]
  · unfold smoothN
    linarith only [hL,hx,mul_le_mul_of_nonneg_left h.hd1 hz.le,hz]
  unfold smoothN Z c
  linarith only [hU,hx1,mul_nonneg hz.le h.hd,sq_nonneg (z-341/800)]

theorem smooth_template (h : Region z D x X w) :
    smoothL z D x * (x-X) - smoothA z * D^2 + z*x^2/24 ≤
      0.30*x + 0.58*X + 0.043 := by
  have hz := h.hz
  have hA : 0 ≤ smoothA z := by unfold smoothA tc; positivity
  have hl := smooth_coef h
  have hq : z ≤ 49/120 := h.hu
  have hxx : z*x^2/24 ≤ 0.018*x := by
    linarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg x),
      mul_le_mul_of_nonneg_left h.hx1 h.hx,h.hx]
  rcases le_or_gt x X with hx|hx
  · linarith only [hxx, mul_nonneg hA (sq_nonneg D), h.hx,h.hX,
      mul_nonpos_of_nonneg_of_nonpos (hz.le.trans hl.1) (sub_nonpos.mpr hx)]
  obtain ⟨_,h1,_,h2,_⟩ := h.rev hx
  have hm := mul_le_mul hl.2.1 h2 (sub_nonneg.mpr hx.le)
    (by positivity : 0 ≤ 2.524*z)
  unfold q at hm h2
  linarith only [hm,h1,h2,hxx,mul_nonneg hA (sq_nonneg D),sq_nonneg (z-5773/25240)]

theorem smooth_error (h : Region z D x X w) (e y : ℝ) :
    smoothN z D x*e + 0.101*|y| ≤
      0.245*max 0 e + Z z*|e| + 0.25*e^2 + 0.313*y^2 + 0.067 := by
  obtain ⟨_,_,_,hn,hn'⟩ := smooth_coef h
  have he : smoothN z D x * e ≤ Z z*|e| + 0.245*max 0 e + 0.24*|e| := by
    rcases le_total 0 e with h0|h0
    · rw [max_eq_right h0,abs_of_nonneg h0]
      linarith only [mul_le_mul_of_nonneg_right hn' h0]
    rw [max_eq_left h0]
    linarith only [mul_nonpos_of_nonneg_of_nonpos hn h0,
      mul_nonneg (Z_nn h.hz) (abs_nonneg e),abs_nonneg e]
  linarith only [he,sq_nonneg (|e|-0.48),sq_nonneg (|y|-101/626),sq_abs e,sq_abs y]

theorem smooth_gap (h : Region z D x X w) (r e : ℝ) :
    smoothA z * (r+D)^2 + z*(r+D)*e/12 + z*e^2/24 ≤
      20/9*K z*(z*r+z*D)^2 + 0.03*e^2 := by
  have hz := h.hz
  have hK := (div_le_iff₀ (by positivity : 0 < 2*z)).mp (K_c hz)
  have h1 := mul_le_mul_of_nonneg_right hK hz.le
  have hq : z ≤ 49/120 := h.hu
  have h2 : smoothA z + z^2/2 ≤ 20/9*K z*z^2 := by
    unfold c at h1
    unfold smoothA tc
    linarith only [h1,hz,mul_le_mul_of_nonneg_right hq hz.le]
  linarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg (r+D)),
    sq_nonneg (z*(r+D)-e/12),mul_le_mul_of_nonneg_right hq (sq_nonneg e),sq_nonneg e]

theorem smooth_expand (_hz : 0 < z) (D x X e y : ℝ) :
    let r := x+e-(X+y)
    (z*r+z*(x+e))^2/(24*z) + tc*(1+z*r)^2 =
      tc + (smoothA z * (r+D)^2 + z*(r+D)*e/12 + z*e^2/24) +
      (smoothL z D x * (x-X) - smoothA z*D^2 + z*x^2/24) +
      smoothN z D x*e - smoothL z D x*y := by
  dsimp only
  unfold smoothN smoothL smoothA
  field_simp
  ring

theorem u_real : UReal := by
  intro z D x X w e y p A h hp
  have hl := smooth_coef h
  have h1 := pay_u h.hz h.hu h.hX h.hX1 ((neg_nonpos.mpr (Z_nn h.hz)).trans
      (h.hz.le.trans hl.1)) hl.2.2.1 hp
  dsimp only
  rw [smooth_expand h.hz D]
  have hg := smooth_gap h (x+e-(X+y)) e
  have ht := smooth_template h
  have he := smooth_error h e y
  unfold room tc
  linarith only [h1,hg,ht,he,h.hw]

end Arbor.LowOE
end
end

section
noncomputable section
namespace Arbor.LowOE

open Fund GlobalTree LowRow LowKernel

structure Setup (r : Base) : Prop where
  lb : (r.c r.l).entry.b = (fun _ => 0)
  la : (r.c r.l).entry.a = (fun _ => 1)
  ia : (r.c r.i).entry.a 0 = 0
  ja : (r.c r.j).entry.a 0 = 1
  hc : 2 ≤ r.χ

def unsigned (r : Base) := (r.c r.i).entry
def negative (r : Base) := (r.c r.j).entry
def epsJ (r : Base) := bandSign (r.t r.j)
def diffJ (r : Base) (z : ℝ) := (negative r).a z - 1

open Classical in
def award (r : Base) (z : ℝ) :=
  if (negative r).b 0 = 1 then wStar z * |(negative r).d| else 0

def reRoom (r : Base) (p z : ℝ) := room z r.D (negative r |>.x z)
  ((unsigned r).x z) (award r z) ((negative r).e z) ((unsigned r).e z) p

def imRoom (r : Base) (z : ℝ) := imBudget z (r.v.x z) (r.v.b z)

theorem eps_sign (r : Base) : epsJ r = 1 ∨ epsJ r = -1 := by
  unfold epsJ
  cases r.t r.j <;> norm_num [bandSign]

namespace Setup

variable {r : Base} (h : Setup r)

include h

theorem opposite : bandSign (r.t r.l) = -epsJ r := by
  have hb := r.col_eq 0
  unfold side Entry.second at hb
  rw [r.low,h.la,h.ia,h.ja] at hb
  unfold epsJ
  linarith only [hb]

theorem split (z : ℝ) : r.v.b z = bandSign (r.t r.i) * (unsigned r).a z + epsJ r * diffJ r z := by
  rw [r.col_eq]
  unfold side Entry.second diffJ unsigned negative
  rw [h.la,h.opposite]
  unfold epsJ
  ring

theorem vanish (z : ℝ) : (r.v.b z - epsJ r * diffJ r z)^2 = (unsigned r).a z ^ 2 := by
  rw [h.split,add_sub_cancel_right,mul_pow]
  simp [bandSign]

theorem expandR (z : ℝ) : remA r.v z =
    z*((negative r).x z + (negative r).e z - ((unsigned r).x z + (unsigned r).e z)) := by
  rw [r.rem_eq,h.lb]
  unfold negative unsigned Entry.e
  ring

theorem real (z : ℝ) : qReal r z = 1 + 1.85*remA r.v z + 2.45*z*(negative r).b z := by
  unfold qReal qr yr negative
  rw [h.lb,r.rem_eq,h.lb]
  norm_num [oe]
  ring

theorem imag (z : ℝ) :
    qImag r z = 1.85*r.v.b z + 2.45*(epsJ r*diffJ r z) + 0.85*epsJ r := by
  unfold qImag qi yi
  rw [h.split]
  unfold side Entry.second diffJ negative unsigned
  rw [h.la,h.opposite]
  norm_num [oe,epsJ]
  ring

omit h in
theorem aux_eq_oe (z : ℝ) :
    aux r z = (remA r.v z + z*(negative r).b z)^2/(24*z) +
      (r.v.b z + epsJ r*diffJ r z + epsJ r)^2/24 := by
  unfold aux yr yi side Entry.second negative epsJ diffJ
  unfold negative
  rw [div_mul_eq_div_div_swap]
  ring

theorem order_F {z : ℝ} (hz : 0 < z) : diffJ r z ≤ (negative r).F z := by
  have hu : Jet.slope (negative r).a ≤ 1 - (negative r).a 0 :=
    (r.tree r.j).cond_at.1.slope_upper
  have ha : (negative r).a 0 = 1 := h.ja
  rw [ha] at hu
  unfold diffJ Entry.F Jet.line
  rw [ha]
  linarith only [mul_le_mul_of_nonneg_left hu hz.le]

theorem bill (P : ℝ → Spec) (φ : ℝ) {z : ℝ} (hz : 0 < z) (hu : z ≤ q) :
    reRoom r (P φ z) z + imRoom r z + 0.28*r.v.e z^2 + 0.45*diffJ r z^2 +
    0.4*(negative r).F z^2 ≤ right r P φ z := by
  have hc := r.charge_bound (n:=1) h.hc (by linarith only [r.lives]) hz hu
  unfold Base.minCharge at hc
  rw [Entry.M,r.low,r.F_eq,h.expandR] at hc
  have h0 := mul_nonneg (Z_nn hz) (abs_nonneg ((r.c r.l).entry.e z))
  unfold Z at h0
  unfold reRoom room imRoom imBudget right rates extraPay outNeg award diffJ Z
  unfold negative unsigned
  rw [Entry.J,h.ja]
  unfold negative unsigned at hc
  simp only [Entry.e] at hc h0 ⊢
  linarith only [hc,h0]

end Setup
end Arbor.LowOE
end
end

section
noncomputable section
namespace Arbor.LowOE

open Fund GlobalTree BridgeLemmas

def h (z : ℝ) := 1-z/q
def a (z : ℝ) := 3.7 * mu * z
def b (z : ℝ) := z/12 + 2*1.85*2.45*mu*z^2
def d (z : ℝ) := (1/24 + 0.625*clip)*z + 1.85^2*mu*z^2
def f (z : ℝ) := z/24 + 2.45^2*mu*z^2
def j (z : ℝ) := 4.9 * mu * z
def vW₁ (z : ℝ) := (5/27 + 40/27*z)*z
def vW₂ (z : ℝ) := 20/9*(0.9294+3.9*(z-0.3171))*z^2
def vW (z : ℝ) := if z ≤ 0.3171 then vW₁ z else vW₂ z
def drift (z : ℝ) := vW z - d z
def margin (z : ℝ) := 0.077 + 0.54*tilt z
def biasR (z : ℝ) := a z + j z + tipMax - 0.245 - Z z
def extraR (z : ℝ) := b z + 2*f z
def endR (z : ℝ) := biasR z + extraR z
def saved (z : ℝ) := price z + 0.30 - f z - j z
def atNeg (z x : ℝ) :=
  f z*x^2 + (j z + tipMax - 0.30)*x + (a z+b z*x)*h z + 0.0085*(h z)^2 - 0.39*(x-h z)
def slopeL (z D x X : ℝ) := a z+b z*x-2*d z*D-2*drift z*(D-(X-x))
def ecoef (z D x X νj : ℝ) := slopeL z D x X - b z*(X-x)+2*f z*x+j z+νj

variable {z D x X w : ℝ}

theorem h_bounds (hz : 0 < z) (hu : z ≤ q) : 0 ≤ h z ∧ h z ≤ 1 := by
  unfold h
  exact ⟨sub_nonneg.mpr ((div_le_one q_pos).mpr hu),sub_le_self _ (div_nonneg hz.le q_pos.le)⟩

theorem margin_min (z : ℝ) : 0.077 ≤ margin z := by
  unfold margin tilt
  linarith only [le_max_left (0:ℝ) (z-0.3171)]

theorem vW_limit (hz : 0 < z) : vW z ≤ 20/9*K z*z^2 := by
  unfold vW
  split
  · have hK := mul_le_mul_of_nonneg_right (K_c hz) (sq_nonneg z)
    have hh : c z/(2*z) * z^2 = c z*z/2 := by field_simp
    rw [hh] at hK
    unfold vW₁
    unfold Fund.c at hK
    linarith only [hK]
  have hK : 0.9294+3.9*(z-0.3171) ≤ K z := by
    have h1 := K_bridge hz
    have h2 : 9294/10000+39/10*max 0 (z-3171/10000) ≤ KFork z :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    linarith only [h1,h2,le_max_right (0:ℝ) (z-3171/10000)]
  unfold vW₂
  linarith only [mul_le_mul_of_nonneg_right hK (sq_nonneg z)]

theorem vW_nn (hz : 0 < z) : 0 ≤ vW z := by
  unfold vW vW₁ vW₂
  split
  · positivity
  rename_i he
  have hh : 0 ≤ z-0.3171 := by linarith only [he]
  positivity

theorem wStar_nn (hu : z ≤ q) : 0 ≤ wStar z := by
  unfold wStar q at *
  exact le_min (le_max_left _ _) (by linarith only [hu])

theorem wStar_min (hz : 0.16 ≤ z) (hu : z ≤ q) : 0.018 ≤ wStar z := by
  have hq : z ≤ 49/120 := hu
  have hz0 : 0 ≤ z := by linarith only [hz]
  have hlo : 0.197 ≤ rho0 z := by
    unfold rho0
    apply le_min (by norm_num)
    apply le_min <;> linarith only [hq]
  have hmu : 0.43 ≤ muStar z := by unfold muStar; split_ifs <;> norm_num
  have h1 : 0.018 ≤ z*(0.197-0.90*z^2) := by
    have hl := sub_nonneg.mpr hz
    have hr := sub_nonneg.mpr hq
    linarith only [pow_nonneg hl 3, pow_nonneg hr 3,
      mul_nonneg (sq_nonneg (z-0.16)) hr,mul_nonneg hl (sq_nonneg (49/120-z))]
  have h2 : 0.018 ≤ z*(0.26-0.90*z^2)-(2*0.26-0.43-0.45*z^2)/4 := by
    have hl := sub_nonneg.mpr hz
    have hr := sub_nonneg.mpr hq
    linarith only [pow_nonneg hl 3,pow_nonneg hr 3,
      mul_nonneg (sq_nonneg (z-0.16)) hr,mul_nonneg hl (sq_nonneg (49/120-z))]
  refine le_min (le_trans ?_ (le_max_right _ _)) (by linarith only [hq])
  unfold bval
  rcases le_total 0 (aval z) with h|h
  · rw [max_eq_right h,aval]
    linarith only [h2,hmu,mul_le_mul_of_nonneg_left (rho_hi z)
      (show 0 ≤ 1/2-z by linarith only [hq])]
  rw [max_eq_left h]
  linarith only [h1,mul_le_mul_of_nonneg_left hlo hz0]

end Arbor.LowOE
end
end

section
noncomputable section
namespace Arbor.LowOE
open Fund GlobalTree LowRow Classical

theorem interpol (v : Entry) (z : ℝ) :
    v.x z = (z/q)*v.b q + (1-z/q)*v.b 0 := by
  unfold Entry.x Jet.line Jet.slope
  change v.b 0 + z*((v.b q-v.b 0)/q) = _
  ring

private theorem geometric (i j : Entry) {z D : ℝ} (hz : 0 < z) (hu : z ≤ q)
    (hx : 0 ≤ j.x z ∧ j.x z ≤ 1) (hX : 0 ≤ i.x z ∧ i.x z ≤ 1)
    (hri : Fund.Range (i.b 0) i.d) (hrj : Fund.Range (j.b 0) j.d)
    (hD : D = i.b q - j.b q) (hd : 0 ≤ D) (hd1 : D ≤ 1) :
    Region z D (j.x z) (i.x z) (if j.b 0=1 then wStar z * |j.d| else 0) := by
  have hzi : i.x z = i.b 0 + z*i.d := rfl
  have hzj : j.x z = j.b 0 + z*j.d := rfl
  have he : i.x z-j.x z = (z/q)*D + (1-z/q)*(i.b 0-j.b 0) := by
    rw [interpol i,interpol j,hD]; ring
  have hh := (h_bounds hz hu).1
  unfold h at hh
  have hq := div_nonneg hz.le q_pos.le
  have hi : 0 ≤ i.b 0 ∧ i.b 0 ≤ 1 := by
    rcases hri with ⟨h,_⟩|⟨h,_⟩ <;> rw [h] <;> norm_num
  have hj : 0 ≤ j.b 0 ∧ j.b 0 ≤ 1 := by
    rcases hrj with ⟨h,_⟩|⟨h,_⟩ <;> rw [h] <;> norm_num
  have hw : 0 ≤ if j.b 0=1 then wStar z * |j.d| else 0 := by
    split
    · exact mul_nonneg (wStar_nn hu) (abs_nonneg _)
    exact le_rfl
  refine ⟨hz,hu,hd,hd1,hx.1,hx.2,hX.1,hX.2,hw,?_,?_,?_,?_⟩
  · linarith only [he,mul_le_mul_of_nonneg_left (show i.b 0-j.b 0 ≤ 1 by
      linarith only [hi.2,hj.1]) hh,mul_nonneg hh hd]
  · linarith only [he,mul_le_mul_of_nonneg_left (show -1 ≤ i.b 0-j.b 0 by
      linarith only [hi.1,hj.2]) hh,mul_le_mul_of_nonneg_left hd1 hh]
  · intro hx'
    have h1 : j.b 0 = 1 := by
      rcases hrj with ⟨h0,_,hu'⟩|⟨h1,_⟩
      · linarith only [hx',hzj,h0,mul_le_mul_of_nonneg_left hu' hz.le]
      exact h1
    linarith only [he,mul_nonneg hh hd,mul_le_mul_of_nonneg_left
      (show i.b 0 ≤ j.b 0 from hi.2.trans h1.ge) hh]
  intro hneg
  have hhij : i.b 0 < j.b 0 := by
    by_contra! h
    linarith only [hneg,he,mul_nonneg hq hd,mul_nonneg hh (sub_nonneg.mpr h)]
  have h0 : i.b 0 = 0 ∧ i.d ≤ 1 := by
    rcases hri with ⟨h0,_,h1⟩ | ⟨h1,_⟩
    · exact ⟨h0,h1⟩
    linarith only [hhij,h1,hj.2]
  have h1 : j.b 0 = 1 ∧ -2 ≤ j.d := by
    rcases hrj with ⟨h0,_⟩|⟨h1,h2,_⟩
    · linarith only [hhij,h0,hi.1]
    exact ⟨h1,h2⟩
  have hI : i.x z ≤ z := by linarith only [hzi,h0.1,mul_le_mul_of_nonneg_left h0.2 hz.le]
  have hJ : 1-2*z ≤ j.x z := by linarith only [hzj,h1.1,mul_le_mul_of_nonneg_left h1.2 hz.le]
  rw [h0.1,h1.1] at he
  have hdiff : j.x z - i.x z ≤ 1-z/q := by linarith only [he,mul_nonneg hq hd]
  have hupp : j.x z ≤ 1-z/q+z := by linarith only [hdiff,hI]
  refine ⟨hI,hJ,hupp,hdiff,?_⟩
  intro ht
  rw [ite_eq_left h1.1]
  have hab : 13/9 ≤ |j.d| := by
    apply le_trans _ (neg_le_abs _)
    apply le_of_mul_le_mul_left _ hz
    unfold q at hupp
    linarith only [hupp,hzj,h1.1,hz]
  exact le_trans (by norm_num : (0.026:ℝ) ≤ 0.018*(13/9))
    (mul_le_mul (wStar_min ht hu) hab (by norm_num) (wStar_nn hu))

open Classical in
theorem region_of (r : Base) (hl : (r.c r.l).entry.b = (fun _ => 0))
    {z : ℝ} (hz : 0 < z) (hu : z ≤ q) :
    Region z r.D ((r.c r.j).entry.x z) ((r.c r.i).entry.x z)
      (if (r.c r.j).entry.b 0=1 then wStar z * |(r.c r.j).entry.d| else 0) := by
  have hd : r.D = (r.c r.i).entry.b q - (r.c r.j).entry.b q := by
    rw [Base.D,hl,add_zero]
  refine geometric _ _ hz hu (r.xk r.j hz hu) (r.xk r.i hz hu) (r.vk r.i)
    (r.vk r.j) hd r.D_bound.1 ?_
  rw [hd]
  exact (sub_le_self _ (show 0 ≤ (r.c r.j).entry.b q from (r.tree r.j).cond_at.2.2.2.1)).trans
    (show (r.c r.i).entry.b q ≤ 1 from (r.tree r.i).cond_at.2.2.2.2.1)

end Arbor.LowOE
end
end

section
noncomputable section
namespace Arbor.LowOE
open Fund

theorem oc_Q_bound {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ q) :
    d z - a z ≤ 0.03 := by
  unfold a d mu clip
  unfold q at hu
  have ha : 0 ≤ z-0 := by linarith only [hz]
  have hb : 0 ≤ (49/120)-z := by linarith only [hu]
  linarith only [pow_nonneg ha 2,
    pow_nonneg hb 2,
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 1)]

theorem oc_jb {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ q) :
    b z ≤ j z := by
  unfold b j mu
  unfold q at hu
  have ha : 0 ≤ z-0 := by linarith only [hz]
  have hb : 0 ≤ (49/120)-z := by linarith only [hu]
  linarith only [pow_nonneg ha 2,
    pow_nonneg hb 2,
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 1)]

theorem oc_zu {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ q) :
    a z + b z ≤ Z z + 0.03 := by
  unfold a b Z c mu
  unfold q at hu
  rcases le_total z (49/240) with hlt2|hrt2
  · have ha : 0 ≤ z-0 := by linarith only [hz]
    have hb : 0 ≤ (49/240)-z := by linarith only [hlt2]
    linarith only [pow_nonneg ha 2,
      pow_nonneg hb 2,
      mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 1)]
  · have ha : 0 ≤ z-(49/240) := by linarith only [hrt2]
    have hb : 0 ≤ (49/120)-z := by linarith only [hu]
    linarith only [pow_nonneg ha 2,
      pow_nonneg hb 2,
      mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 1)]

theorem oc_zlo {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ q) :
    0 ≤ a z + Z z - 2*d z := by
  unfold a d Z c mu clip
  unfold q at hu
  have ha : 0 ≤ z-0 := by linarith only [hz]
  have hb : 0 ≤ (49/120)-z := by linarith only [hu]
  linarith only [pow_nonneg ha 2,
    pow_nonneg hb 2,
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 1)]

theorem oc_g0 {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ q) :
    biasR z ≤ 0 := by
  unfold biasR tipMax
  unfold a j Z c mu clip
  unfold q at hu
  rcases le_total z (49/240) with hlt2|hrt2
  · have ha : 0 ≤ z-0 := by linarith only [hz]
    have hb : 0 ≤ (49/240)-z := by linarith only [hlt2]
    linarith only [pow_nonneg ha 2,
      pow_nonneg hb 2,
      mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 1)]
  · have ha : 0 ≤ z-(49/240) := by linarith only [hrt2]
    have hb : 0 ≤ (49/120)-z := by linarith only [hu]
    linarith only [pow_nonneg ha 2,
      pow_nonneg hb 2,
      mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 1)]

theorem oc_gm {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ q) :
    biasR z + extraR z*z + 0.03 ≤ 0 := by
  unfold biasR extraR tipMax
  unfold a b f j Z c mu clip
  unfold q at hu
  have ha : 0 ≤ z-0 := by linarith only [hz]
  have hb : 0 ≤ (49/120)-z := by linarith only [hu]
  linarith only [pow_nonneg ha 3,
    pow_nonneg hb 3,
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 1)]

theorem oc_gneg {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ q) :
    biasR z + extraR z * (z+h z) ≤ 0.047 := by
  unfold biasR extraR tipMax
  unfold a b f j h Z c mu clip q
  unfold q at hu
  rcases le_total z (49/240) with hlt2|hrt2
  · have ha : 0 ≤ z-0 := by linarith only [hz]
    have hb : 0 ≤ (49/240)-z := by linarith only [hlt2]
    linarith only [pow_nonneg ha 3,
      pow_nonneg hb 3,
      mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 2),
      mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 1)]
  · have ha : 0 ≤ z-(49/240) := by linarith only [hrt2]
    have hb : 0 ≤ (49/120)-z := by linarith only [hu]
    linarith only [pow_nonneg ha 3,
      pow_nonneg hb 3,
      mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 2),
      mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 1)]

theorem oc_saved0 {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 0.37) :
    0 ≤ saved z := by
  unfold saved
  rw [price,ite_eq_left (by linarith only [hu] : z ≤ 0.37)]
  unfold f j mu
  have ha : 0 ≤ z-0 := by linarith only [hz]
  have hb : 0 ≤ (37/100)-z := by linarith only [hu]
  linarith only [pow_nonneg ha 2,
    pow_nonneg hb 2,
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 1)]

theorem oc_saved1 {z : ℝ} (hz : 0.37 < z) (hu : z ≤ q) :
    0 ≤ saved z := by
  unfold saved
  rw [price,ite_eq_right (not_le_of_gt hz)]
  unfold f j mu
  unfold q at hu
  have ha : 0 ≤ z-(37/100) := by linarith only [hz]
  have hb : 0 ≤ (49/120)-z := by linarith only [hu]
  linarith only [pow_nonneg ha 2,
    pow_nonneg hb 2,
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 1)]

end Arbor.LowOE
end
end

section
noncomputable section
namespace Arbor.LowOE
open Fund

theorem oc_psd0 {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 0.3171) :
    (drift z - b z/2)^2 ≤ (yReserve z + drift z) * (0.28 + drift z - b z - f z - margin z) := by
  unfold margin yReserve drift
  rw [vW,ite_eq_left hu]
  rw [tilt,max_eq_left (by linarith only [hu] : z-0.3171 ≤ 0)]
  unfold vW₁ b d f mu clip
  have ha : 0 ≤ z-0 := by linarith only [hz]
  have hb : 0 ≤ (3171/10000)-z := by linarith only [hu]
  linarith only [pow_nonneg ha 4,
    pow_nonneg hb 4,
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 1)]

theorem oc_fmin0 {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 0.3171) :
    -0.0085 ≤ drift z := by
  unfold drift
  rw [vW,ite_eq_left hu]
  unfold vW₁ d mu clip
  rcases le_total z (3171/32000) with hlt2|hrt2
  · rcases le_total z (3171/40000) with hlt4|hrt4
    · have ha : 0 ≤ z-0 := by linarith only [hz]
      have hb : 0 ≤ (3171/40000)-z := by linarith only [hlt4]
      linarith only [pow_nonneg ha 2,
        pow_nonneg hb 2,
        mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 1)]
    · rcases le_total z (28539/320000) with hlt6|hrt6
      · have ha : 0 ≤ z-(3171/40000) := by linarith only [hrt4]
        have hb : 0 ≤ (28539/320000)-z := by linarith only [hlt6]
        linarith only [pow_nonneg ha 2,
          pow_nonneg hb 2,
          mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 1)]
      · have ha : 0 ≤ z-(28539/320000) := by linarith only [hrt6]
        have hb : 0 ≤ (3171/32000)-z := by linarith only [hlt2]
        linarith only [pow_nonneg ha 2,
          pow_nonneg hb 2,
          mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 1)]
  · rcases le_total z (9513/80000) with hlt4|hrt4
    · have ha : 0 ≤ z-(3171/32000) := by linarith only [hrt2]
      have hb : 0 ≤ (9513/80000)-z := by linarith only [hlt4]
      linarith only [pow_nonneg ha 2,
        pow_nonneg hb 2,
        mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 1)]
    · rcases le_total z (3171/20000) with hlt6|hrt6
      · have ha : 0 ≤ z-(9513/80000) := by linarith only [hrt4]
        have hb : 0 ≤ (3171/20000)-z := by linarith only [hlt6]
        linarith only [pow_nonneg ha 2,
          pow_nonneg hb 2,
          mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 1)]
      · have ha : 0 ≤ z-(3171/20000) := by linarith only [hrt6]
        have hb : 0 ≤ (3171/10000)-z := by linarith only [hu]
        linarith only [pow_nonneg ha 2,
          pow_nonneg hb 2,
          mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 1)]

theorem oc_lhi0 {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 0.3171) :
    a z + b z - 2*drift z ≤ Z z + 0.03 := by
  unfold drift
  rw [vW,ite_eq_left hu]
  unfold vW₁ a b d Z c mu clip
  rcases le_total z (3171/40000) with hlt2|hrt2
  · have ha : 0 ≤ z-0 := by linarith only [hz]
    have hb : 0 ≤ (3171/40000)-z := by linarith only [hlt2]
    linarith only [pow_nonneg ha 2,
      pow_nonneg hb 2,
      mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 1)]
  · rcases le_total z (3171/20000) with hlt4|hrt4
    · have ha : 0 ≤ z-(3171/40000) := by linarith only [hrt2]
      have hb : 0 ≤ (3171/20000)-z := by linarith only [hlt4]
      linarith only [pow_nonneg ha 2,
        pow_nonneg hb 2,
        mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 1)]
    · have ha : 0 ≤ z-(3171/20000) := by linarith only [hrt4]
      have hb : 0 ≤ (3171/10000)-z := by linarith only [hu]
      linarith only [pow_nonneg ha 2,
        pow_nonneg hb 2,
        mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 1)]

theorem oc_uh0 {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 0.3171) :
    a z + b z + 2*drift z*h z ≤ Z z + 0.03 := by
  unfold drift
  rw [vW,ite_eq_left hu]
  unfold vW₁ a b d h Z c mu clip q
  have ha : 0 ≤ z-0 := by linarith only [hz]
  have hb : 0 ≤ (3171/10000)-z := by linarith only [hu]
  linarith only [pow_nonneg ha 3,
    pow_nonneg hb 3,
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 1)]

theorem oc_ex0 {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 0.3171) :
    2*drift z*h z ≤ 0.03 := by
  unfold drift
  rw [vW,ite_eq_left hu]
  unfold vW₁ d h mu clip q
  have ha : 0 ≤ z-0 := by linarith only [hz]
  have hb : 0 ≤ (3171/10000)-z := by linarith only [hu]
  linarith only [pow_nonneg ha 3,
    pow_nonneg hb 3,
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 1)]

theorem oc_ll0 {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 0.3171) :
    0 ≤ a z + Z z - 2*d z - 4*drift z*h z := by
  unfold drift
  rw [vW,ite_eq_left hu]
  unfold vW₁ a d h Z c mu clip q
  have ha : 0 ≤ z-0 := by linarith only [hz]
  have hb : 0 ≤ (3171/10000)-z := by linarith only [hu]
  linarith only [pow_nonneg ha 3,
    pow_nonneg hb 3,
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 1)]

theorem oc_gg0 {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 0.3171) :
    biasR z + extraR z * (z+h z) + (b z - 2*drift z)*h z ≤ 0.047 := by
  unfold biasR extraR tipMax drift
  rw [vW,ite_eq_left hu]
  unfold vW₁ a b d f j h Z c mu clip q
  rcases le_total z (3171/20000) with hlt2|hrt2
  · have ha : 0 ≤ z-0 := by linarith only [hz]
    have hb : 0 ≤ (3171/20000)-z := by linarith only [hlt2]
    linarith only [pow_nonneg ha 3,
      pow_nonneg hb 3,
      mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 2),
      mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 1)]
  · rcases le_total z (9513/40000) with hlt4|hrt4
    · have ha : 0 ≤ z-(3171/20000) := by linarith only [hrt2]
      have hb : 0 ≤ (9513/40000)-z := by linarith only [hlt4]
      linarith only [pow_nonneg ha 3,
        pow_nonneg hb 3,
        mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 2),
        mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 1)]
    · have ha : 0 ≤ z-(9513/40000) := by linarith only [hrt4]
      have hb : 0 ≤ (3171/10000)-z := by linarith only [hu]
      linarith only [pow_nonneg ha 3,
        pow_nonneg hb 3,
        mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 2),
        mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 1)]

theorem oc_ds0 {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 0.3171) :
    (endR z)^2 ≤ 4*margin z*saved z := by
  unfold saved endR biasR extraR tipMax margin
  rw [price,ite_eq_left (by linarith only [hu] : z ≤ 0.37)]
  rw [tilt,max_eq_left (by linarith only [hu] : z-0.3171 ≤ 0)]
  unfold a b f j Z c mu clip
  have ha : 0 ≤ z-0 := by linarith only [hz]
  have hb : 0 ≤ (3171/10000)-z := by linarith only [hu]
  linarith only [pow_nonneg ha 4,
    pow_nonneg hb 4,
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 1)]

end Arbor.LowOE
end
end

section
noncomputable section
namespace Arbor.LowOE
open Fund

theorem oc_psd1 {z : ℝ} (hz : 0.3171 < z) (hu : z ≤ q) :
    (drift z - b z/2)^2 ≤ (yReserve z + drift z) * (0.28 + drift z - b z - f z - margin z) := by
  unfold margin yReserve drift
  rw [vW,ite_eq_right (by linarith only [hz] : ¬z ≤ 0.3171)]
  rw [tilt,max_eq_right (by linarith only [hz] : 0 ≤ z-0.3171)]
  unfold vW₂ b d f mu clip
  unfold q at hu
  have ha : 0 ≤ z-(3171/10000) := by linarith only [hz]
  have hb : 0 ≤ (49/120)-z := by linarith only [hu]
  linarith only [pow_nonneg ha 5,
    pow_nonneg hb 5,
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 4),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 4) (pow_nonneg hb 1)]

theorem oc_fmin1 {z : ℝ} (hz : 0.3171 < z) (hu : z ≤ q) :
    -0.0085 ≤ drift z := by
  unfold drift
  rw [vW,ite_eq_right (by linarith only [hz] : ¬z ≤ 0.3171)]
  unfold vW₂ d mu clip
  unfold q at hu
  have ha : 0 ≤ z-(3171/10000) := by linarith only [hz]
  have hb : 0 ≤ (49/120)-z := by linarith only [hu]
  linarith only [pow_nonneg ha 3,
    pow_nonneg hb 3,
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 1)]

theorem oc_lhi1 {z : ℝ} (hz : 0.3171 < z) (hu : z ≤ q) :
    a z + b z - 2*drift z ≤ Z z + 0.03 := by
  unfold drift
  rw [vW,ite_eq_right (by linarith only [hz] : ¬z ≤ 0.3171)]
  unfold vW₂ a b d Z c mu clip
  unfold q at hu
  have ha : 0 ≤ z-(3171/10000) := by linarith only [hz]
  have hb : 0 ≤ (49/120)-z := by linarith only [hu]
  linarith only [pow_nonneg ha 3,
    pow_nonneg hb 3,
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 1)]

theorem oc_uh1 {z : ℝ} (hz : 0.3171 < z) (hu : z ≤ q) :
    a z + b z + 2*drift z*h z ≤ Z z + 0.03 := by
  unfold drift
  rw [vW,ite_eq_right (by linarith only [hz] : ¬z ≤ 0.3171)]
  unfold vW₂ a b d h Z c mu clip q
  unfold q at hu
  have ha : 0 ≤ z-(3171/10000) := by linarith only [hz]
  have hb : 0 ≤ (49/120)-z := by linarith only [hu]
  linarith only [pow_nonneg ha 4,
    pow_nonneg hb 4,
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 1)]

theorem oc_ex1 {z : ℝ} (hz : 0.3171 < z) (hu : z ≤ q) :
    2*drift z*h z ≤ 0.03 := by
  unfold drift
  rw [vW,ite_eq_right (by linarith only [hz] : ¬z ≤ 0.3171)]
  unfold vW₂ d h mu clip q
  unfold q at hu
  rcases le_total z (40789/120000) with hlt2|hrt2
  · have ha : 0 ≤ z-(3171/10000) := by linarith only [hz]
    have hb : 0 ≤ (40789/120000)-z := by linarith only [hlt2]
    linarith only [pow_nonneg ha 4,
      pow_nonneg hb 4,
      mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 3),
      mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 2),
      mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 1)]
  · rcases le_total z (21763/60000) with hlt4|hrt4
    · have ha : 0 ≤ z-(40789/120000) := by linarith only [hrt2]
      have hb : 0 ≤ (21763/60000)-z := by linarith only [hlt4]
      linarith only [pow_nonneg ha 4,
        pow_nonneg hb 4,
        mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 3),
        mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 2),
        mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 1)]
    · have ha : 0 ≤ z-(21763/60000) := by linarith only [hrt4]
      have hb : 0 ≤ (49/120)-z := by linarith only [hu]
      linarith only [pow_nonneg ha 4,
        pow_nonneg hb 4,
        mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 3),
        mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 2),
        mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 1)]

theorem oc_ll1 {z : ℝ} (hz : 0.3171 < z) (hu : z ≤ q) :
    0 ≤ a z + Z z - 2*d z - 4*drift z*h z := by
  unfold drift
  rw [vW,ite_eq_right (by linarith only [hz] : ¬z ≤ 0.3171)]
  unfold vW₂ a d h Z c mu clip q
  unfold q at hu
  have ha : 0 ≤ z-(3171/10000) := by linarith only [hz]
  have hb : 0 ≤ (49/120)-z := by linarith only [hu]
  linarith only [pow_nonneg ha 4,
    pow_nonneg hb 4,
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 1)]

theorem oc_gg1 {z : ℝ} (hz : 0.3171 < z) (hu : z ≤ q) :
    biasR z + extraR z * (z+h z) + (b z - 2*drift z)*h z ≤ 0.047 := by
  unfold biasR extraR tipMax drift
  rw [vW,ite_eq_right (by linarith only [hz] : ¬z ≤ 0.3171)]
  unfold vW₂ a b d f j h Z c mu clip q
  unfold q at hu
  have ha : 0 ≤ z-(3171/10000) := by linarith only [hz]
  have hb : 0 ≤ (49/120)-z := by linarith only [hu]
  linarith only [pow_nonneg ha 4,
    pow_nonneg hb 4,
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 1)]

theorem oc_ds1 {z : ℝ} (hz : 0.3171 < z) (hu : z ≤ 0.37) :
    (endR z)^2 ≤ 4*margin z*saved z := by
  unfold saved endR biasR extraR tipMax margin
  rw [price,ite_eq_left (by linarith only [hu] : z ≤ 0.37)]
  rw [tilt,max_eq_right (by linarith only [hz] : 0 ≤ z-0.3171)]
  unfold a b f j Z c mu clip
  have ha : 0 ≤ z-(3171/10000) := by linarith only [hz]
  have hb : 0 ≤ (37/100)-z := by linarith only [hu]
  linarith only [pow_nonneg ha 4,
    pow_nonneg hb 4,
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 1)]

theorem oc_ds2 {z : ℝ} (hz : 0.37 < z) (hu : z ≤ q) :
    (endR z)^2 ≤ 4*margin z*saved z := by
  unfold saved endR biasR extraR tipMax margin
  rw [price,ite_eq_right (not_le_of_gt hz)]
  rw [tilt,max_eq_right (by linarith only [hz] : 0 ≤ z-0.3171)]
  unfold a b f j Z c mu clip
  unfold q at hu
  have ha : 0 ≤ z-(37/100) := by linarith only [hz]
  have hb : 0 ≤ (49/120)-z := by linarith only [hu]
  linarith only [pow_nonneg ha 4,
    pow_nonneg hb 4,
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 1)]

end Arbor.LowOE
end
end

section
noncomputable section
namespace Arbor.LowOE
open Fund

theorem oc_vsmall0 {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 0.16) :
    atNeg z (1-2*z) ≤ -0.012 := by
  unfold atNeg tipMax
  unfold a b f j h mu clip q
  have ha : 0 ≤ z-0 := by linarith only [hz]
  have hb : 0 ≤ (4/25)-z := by linarith only [hu]
  linarith only [pow_nonneg ha 4,
    pow_nonneg hb 4,
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 1)]

theorem oc_vhigh0 {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ q) :
    atNeg z (1-2*z) ≤ 0.018 := by
  unfold atNeg tipMax
  unfold a b f j h mu clip q
  unfold q at hu
  rcases le_total z (49/192) with hlt2|hrt2
  · rcases le_total z (49/240) with hlt4|hrt4
    · have ha : 0 ≤ z-0 := by linarith only [hz]
      have hb : 0 ≤ (49/240)-z := by linarith only [hlt4]
      linarith only [pow_nonneg ha 4,
        pow_nonneg hb 4,
        mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 3),
        mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 2),
        mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 1)]
    · have ha : 0 ≤ z-(49/240) := by linarith only [hrt4]
      have hb : 0 ≤ (49/192)-z := by linarith only [hlt2]
      linarith only [pow_nonneg ha 4,
        pow_nonneg hb 4,
        mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 3),
        mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 2),
        mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 1)]
  · rcases le_total z (49/160) with hlt4|hrt4
    · have ha : 0 ≤ z-(49/192) := by linarith only [hrt2]
      have hb : 0 ≤ (49/160)-z := by linarith only [hlt4]
      linarith only [pow_nonneg ha 4,
        pow_nonneg hb 4,
        mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 3),
        mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 2),
        mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 1)]
    · have ha : 0 ≤ z-(49/160) := by linarith only [hrt4]
      have hb : 0 ≤ (49/120)-z := by linarith only [hu]
      linarith only [pow_nonneg ha 4,
        pow_nonneg hb 4,
        mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 3),
        mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 2),
        mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 1)]

theorem oc_vsmall1 {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 0.16) :
    atNeg z (h z+z) ≤ -0.012 := by
  unfold atNeg tipMax
  unfold a b f j h mu clip q
  have ha : 0 ≤ z-0 := by linarith only [hz]
  have hb : 0 ≤ (4/25)-z := by linarith only [hu]
  linarith only [pow_nonneg ha 4,
    pow_nonneg hb 4,
    mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 1)]

theorem oc_vhigh1 {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ q) :
    atNeg z (h z+z) ≤ 0.018 := by
  unfold atNeg tipMax
  unfold a b f j h mu clip q
  unfold q at hu
  rcases le_total z (49/240) with hlt2|hrt2
  · have ha : 0 ≤ z-0 := by linarith only [hz]
    have hb : 0 ≤ (49/240)-z := by linarith only [hlt2]
    linarith only [pow_nonneg ha 4,
      pow_nonneg hb 4,
      mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 3),
      mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 2),
      mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 1)]
  · have ha : 0 ≤ z-(49/240) := by linarith only [hrt2]
    have hb : 0 ≤ (49/120)-z := by linarith only [hu]
    linarith only [pow_nonneg ha 4,
      pow_nonneg hb 4,
      mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 3),
      mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 2),
      mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 1)]

end Arbor.LowOE
end
end

section
noncomputable section
namespace Arbor.LowOE
open Fund

structure RealCert (z : ℝ) : Prop where
  Q_bound : d z - a z ≤ 0.03
  jb : b z ≤ j z
  zu : a z + b z ≤ Z z + 0.03
  zlo : 0 ≤ a z + Z z - 2*d z
  g0 : biasR z ≤ 0
  gm : biasR z + extraR z*z + 0.03 ≤ 0
  gneg : biasR z + extraR z * (z+h z) ≤ 0.047
  savedPos : 0 ≤ saved z
  psd : (drift z - b z/2)^2 ≤ (yReserve z + drift z) * (0.28 + drift z - b z - f z - margin z)
  fmin : -0.0085 ≤ drift z
  lhi : a z + b z - 2*drift z ≤ Z z + 0.03
  uh : a z + b z + 2*drift z*h z ≤ Z z + 0.03
  ex : 2*drift z*h z ≤ 0.03
  ll : 0 ≤ a z + Z z - 2*d z - 4*drift z*h z
  gg : biasR z + extraR z * (z+h z) + (b z - 2*drift z)*h z ≤ 0.047
  ds : (endR z)^2 ≤ 4*margin z*saved z

theorem real_cert {z : ℝ} (hz : 0 < z) (hu : z ≤ q) : RealCert z := by
  constructor
  · exact oc_Q_bound hz.le hu
  · exact oc_jb hz.le hu
  · exact oc_zu hz.le hu
  · exact oc_zlo hz.le hu
  · exact oc_g0 hz.le hu
  · exact oc_gm hz.le hu
  · exact oc_gneg hz.le hu
  · exact if h : z ≤ 0.37 then oc_saved0 hz.le h else oc_saved1 (lt_of_not_ge h) hu
  · exact if h : z ≤ 0.3171 then oc_psd0 hz.le h else oc_psd1 (lt_of_not_ge h) hu
  · exact if h : z ≤ 0.3171 then oc_fmin0 hz.le h else oc_fmin1 (lt_of_not_ge h) hu
  · exact if h : z ≤ 0.3171 then oc_lhi0 hz.le h else oc_lhi1 (lt_of_not_ge h) hu
  · exact if h : z ≤ 0.3171 then oc_uh0 hz.le h else oc_uh1 (lt_of_not_ge h) hu
  · exact if h : z ≤ 0.3171 then oc_ex0 hz.le h else oc_ex1 (lt_of_not_ge h) hu
  · exact if h : z ≤ 0.3171 then oc_ll0 hz.le h else oc_ll1 (lt_of_not_ge h) hu
  · exact if h : z ≤ 0.3171 then oc_gg0 hz.le h else oc_gg1 (lt_of_not_ge h) hu
  · by_cases h : z ≤ 0.3171
    · exact oc_ds0 hz.le h
    by_cases hi : z ≤ 0.37
    · exact oc_ds1 (lt_of_not_ge h) hi
    exact oc_ds2 (lt_of_not_ge hi) hu

end Arbor.LowOE
end
end

section
noncomputable section
namespace Arbor.LowOE
open Fund

variable {z D x X w φ ξ ν νj : ℝ}

theorem d_nn (hz : 0 < z) : 0 ≤ d z := by unfold d mu clip; positivity

theorem a_nn (hz : 0 < z) : 0 ≤ a z := by unfold a mu; positivity

theorem b_nn (hz : 0 < z) : 0 ≤ b z := by unfold b mu; positivity

theorem f_nn (hz : 0 < z) : 0 ≤ f z := by unfold f mu; positivity

theorem extra_nn (hz : 0 < z) : 0 ≤ extraR z := by
  unfold extraR
  linarith only [b_nn hz,f_nn hz]

theorem drift_id (z : ℝ) : drift z = vW z - d z := rfl

theorem slope_alt (z D x X : ℝ) : slopeL z D x X =
    a z + b z*x - 2*vW z*D + 2*drift z*(X-x) := by
  unfold slopeL drift
  ring

theorem slope_bounds (h0 : Region z D x X w) :
    -Z z ≤ slopeL z D x X ∧ slopeL z D x X ≤ Z z+0.03 ∧
    slopeL z D x X ≤ a z + b z*x + 0.03 := by
  have c := real_cert h0.hz h0.hu
  have hb := b_nn h0.hz
  have hx := mul_nonneg hb h0.hx
  have hx1 := mul_le_mul_of_nonneg_left h0.hx1 hb
  have hd := mul_le_mul_of_nonneg_left h0.hd1 (d_nn h0.hz)
  rcases le_total 0 (drift z) with hp|hp
  · have h1 := mul_le_mul_of_nonneg_left h0.gapL hp
    have h2 := mul_le_mul_of_nonneg_left h0.gapU hp
    have hj := mul_nonneg (d_nn h0.hz) h0.hd
    unfold slopeL
    have hll := c.ll
    have huh := c.uh
    have hex := c.ex
    unfold h at hll huh hex
    refine ⟨?_,?_,?_⟩
    · linarith only [h2,hd,hx,hll]
    · linarith only [h1,hj,hx1,huh]
    linarith only [h1,hj,hex]
  have h1 := mul_le_mul_of_nonpos_left (show -1 ≤ X-x by linarith only [h0.hX,h0.hx1]) hp
  have h2 := mul_le_mul_of_nonpos_left (show X-x ≤ 1 by linarith only [h0.hX1,h0.hx]) hp
  have hh := mul_le_mul_of_nonneg_left h0.hd1 (vW_nn h0.hz)
  have hw := mul_nonneg (vW_nn h0.hz) h0.hd
  rw [slope_alt]
  refine ⟨?_,?_,?_⟩
  · have e : drift z = vW z - d z := rfl
    linarith only [h2,hh,hx,c.zlo,e]
  · linarith only [h1,hw,hx1,c.lhi]
  linarith only [h1,hw,c.fmin]

theorem ecoef_lower (h0 : Region z D x X w) (hm : Mode φ ξ ν νj) :
    -Z z ≤ ecoef z D x X νj := by
  obtain ⟨_,_,hn,hn',_⟩ := hm.val
  unfold ecoef
  linarith only [(slope_bounds h0).1,(real_cert h0.hz h0.hu).jb, hn,hn',
    mul_nonneg (f_nn h0.hz) h0.hx, mul_le_mul_of_nonneg_left
      (show X-x ≤ 1 by linarith only [h0.hX1,h0.hx]) (b_nn h0.hz)]

theorem Mode.tip (hm : Mode φ ξ ν νj) : νj ≤ tipMax := by
  rcases hm with ⟨_,_,_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,_,_,rfl|rfl⟩ <;> norm_num [tipMax,clip]

theorem ecoef_nonnegQ (h0 : Region z D x X w) (hm : Mode φ ξ ν νj)
    (hQ : x ≤ X) :
    ecoef z D x X νj - Z z - 0.245 ≤ 0 ∨
    ecoef z D x X νj - Z z - 0.245 ≤ endR z*x := by
  have c := real_cert h0.hz h0.hu
  have hbq := mul_nonneg (b_nn h0.hz) (sub_nonneg.mpr hQ)
  have ht := hm.tip
  unfold ecoef
  rcases le_or_gt x z with hx|he
  · left
    have ha := c.gm
    have hh := mul_le_mul_of_nonneg_left hx (extra_nn h0.hz)
    unfold biasR extraR at ha
    unfold extraR at hh
    linarith only [ha,hh,ht,hbq,(slope_bounds h0).2.2]
  right
  have hL : slopeL z D x X ≤ a z + b z*x := by
    rcases le_total 0 (drift z) with h|h
    · unfold slopeL
      linarith only [mul_nonneg (d_nn h0.hz) h0.hd,
        mul_nonneg h (sub_nonneg.mpr (h0.flat he))]
    rw [slope_alt]
    linarith only [mul_nonneg (vW_nn h0.hz) h0.hd,
      mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr hQ)]
  have h1 := mul_le_mul_of_nonpos_left h0.hx1 c.g0
  unfold endR biasR extraR
  unfold biasR at h1
  linarith only [ht,hL,hbq,h1]

theorem ecoef_negQ (h0 : Region z D x X w) (hm : Mode φ ξ ν νj)
    (hQ : X < x) :
    ecoef z D x X νj - Z z - 0.245 ≤ 0.047 := by
  have c := real_cert h0.hz h0.hu
  have ht := hm.tip
  obtain ⟨_,_,hx,hh,_⟩ := h0.rev hQ
  have hhx := mul_le_mul_of_nonneg_left (show x ≤ z+h z by unfold h;linarith) (extra_nn h0.hz)
  unfold ecoef
  rw [slope_alt]
  have hD := mul_nonneg (vW_nn h0.hz) h0.hd
  rcases le_total 0 (b z - 2*drift z) with h|h
  · have ha := c.gg
    unfold biasR extraR at ha
    unfold extraR at hhx
    unfold Arbor.LowOE.h at ha hhx
    linarith only [hD,ht,ha,hhx,mul_le_mul_of_nonneg_left hh h]
  have ha := c.gneg
  unfold biasR extraR at ha
  unfold extraR at hhx
  linarith only [hD,ht,ha,hhx,mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr hQ.le)]

end Arbor.LowOE
end
end

section
noncomputable section
namespace Arbor.LowOE
open Fund

variable {z D x X w φ ξ ν νj e y : ℝ}

def residual (z D x X νj e : ℝ) :=
  ecoef z D x X νj*e - 0.245*max 0 e - Z z*|e| - margin z*e^2

def fixed (z D x X νj : ℝ) :=
  d z * (X-x)^2 - vW z * (D-(X-x))^2 - (a z + b z*x)*(X-x) +
    f z*x^2 + (j z + νj - 0.30)*x

theorem psd {a₀ b₀ c₀ : ℝ} (hb : 0 < b₀) (he : c₀^2 ≤ b₀*a₀) (e y : ℝ) :
    0 ≤ a₀*e^2 - 2*c₀*e*y + b₀*y^2 := by
  apply nonneg_of_mul_nonneg_right _ hb
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg e),sq_nonneg (b₀*y-c₀*e)]

theorem matrix (h0 : Region z D x X w) (e y : ℝ) :
    (0.28+drift z-b z-f z)*e^2 - (2*drift z-b z)*e*y + (yReserve z+drift z)*y^2 ≥
      margin z*e^2 := by
  have hx := real_cert h0.hz h0.hu
  have hy : 0 < yReserve z + drift z := by
    unfold yReserve tilt
    linarith only [hx.fmin, le_max_left (0:ℝ) (z-0.3171)]
  linarith only [psd hy hx.psd e y]

theorem margin_pos (z : ℝ) : 0 < margin z := by linarith only [margin_min z]

theorem res_negative (h0 : Region z D x X w) (hm : Mode φ ξ ν νj) (hn : e ≤ 0) :
    residual z D x X νj e ≤ 0 := by
  rw [residual,max_eq_left hn,abs_of_nonpos hn]
  linarith only [mul_le_mul_of_nonpos_right (ecoef_lower h0 hm) hn,
    mul_nonneg (margin_pos z).le (sq_nonneg e)]

theorem res_high (h0 : Region z D x X w) (hm : Mode φ ξ ν νj)
    (hQ : x ≤ X) (e : ℝ) : residual z D x X νj e ≤ saved z*x := by
  have hc := real_cert h0.hz h0.hu
  have hx := mul_nonneg hc.savedPos h0.hx
  rcases le_total e 0 with he|he
  · exact (res_negative h0 hm he).trans hx
  rw [residual,max_eq_right he,abs_of_nonneg he]
  rcases ecoef_nonnegQ h0 hm hQ with h|h
  · linarith only [hx,mul_nonpos_of_nonpos_of_nonneg h he,
      mul_nonneg (margin_pos z).le (sq_nonneg e)]
  have h2 : endR z*x*e - margin z*e^2 ≤ saved z*x^2 := by
    apply le_of_mul_le_mul_left _ (margin_pos z)
    linarith only [mul_le_mul_of_nonneg_right hc.ds (sq_nonneg x),sq_nonneg (endR z*x-2*margin z*e)]
  linarith only [h2,mul_le_mul_of_nonneg_right h he,mul_le_mul_of_nonneg_left h0.hx1 hx]

theorem res_low (h0 : Region z D x X w) (hm : Mode φ ξ ν νj)
    (hQ : X < x) (e : ℝ) : residual z D x X νj e ≤ 0.0075 := by
  rcases le_total e 0 with he|he
  · exact (res_negative h0 hm he).trans (by norm_num)
  rw [residual,max_eq_right he,abs_of_nonneg he]
  linarith only [mul_le_mul_of_nonneg_right (ecoef_negQ h0 hm hQ) he,
    mul_le_mul_of_nonneg_right (margin_min z) (sq_nonneg e),sq_nonneg (0.154*e-0.047)]

theorem fixed_high (h0 : Region z D x X w) (hQ : x ≤ X) (hn : 0 ≤ νj) :
    fixed z D x X νj + saved z*x ≤ (price z + νj)*X + w := by
  have h := sub_nonneg.mpr hQ
  have h1 : X-x ≤ 1 := by linarith only [h0.hx,h0.hX1]
  have hf := mul_le_mul_of_nonneg_left h0.hx1 (mul_nonneg (f_nn h0.hz) h0.hx)
  have hd := mul_le_mul_of_nonneg_left h1 (mul_nonneg (d_nn h0.hz) h)
  have he := mul_le_mul_of_nonneg_right (real_cert h0.hz h0.hu).Q_bound h
  have hp := mul_le_mul_of_nonneg_right (price_range z).1 h
  unfold fixed saved
  linarith only [h,hf,hd,he,hp,h0.hw,mul_nonneg hn h,
    mul_nonneg (vW_nn h0.hz) (sq_nonneg (D-(X-x))),mul_nonneg (mul_nonneg (b_nn h0.hz) h0.hx) h]

theorem neg_end {L : ℝ} (hz : 0 < z) (hx : 1-2*z ≤ x) (hx' : x ≤ 1-z/q+z)
    (ha : atNeg z (1-2*z) ≤ L) (hb : atNeg z (h z+z) ≤ L) : atNeg z x ≤ L := by
  have hh : 0 < (h z+z)-(1-2*z) := by unfold h q; linarith
  change x ≤ h z+z at hx'
  apply le_of_mul_le_mul_left _ hh
  have h1 := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hx')
  have h2 := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hx)
  have h3 := mul_nonneg (mul_nonneg hh.le (f_nn hz))
    (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx'))
  unfold atNeg at h1 h2 ⊢
  linarith only [h1,h2,h3]

theorem neg_corner (h0 : Region z D x X w) (hQ : X < x) :
    atNeg z x + 0.0075 ≤ w := by
  obtain ⟨_,hx,hx',_,hw⟩ := h0.rev hQ
  rcases le_total z 0.16 with h|h
  · have hs := neg_end h0.hz hx hx' (oc_vsmall0 h0.hz.le h) (oc_vsmall1 h0.hz.le h)
    linarith only [hs,h0.hw]
  have hs := neg_end h0.hz hx hx' (oc_vhigh0 h0.hz.le h0.hu) (oc_vhigh1 h0.hz.le h0.hu)
  linarith only [hs,hw h]

theorem fixed_low (h0 : Region z D x X w) (hQ : X < x) (hm : Mode φ ξ ν νj) :
    fixed z D x X νj + 0.0075 ≤ (0.35+νj/2)*X + w := by
  have he := neg_corner h0 hQ
  have hd := h0.hd
  have ht := h0.rev hQ
  have hh : x-X ≤ h z := ht.2.2.2.1
  have hx := sub_nonneg.mpr hQ.le
  have h1 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hx (show x-X ≤ D-(X-x) by linarith only [hd]) 2) (vW_nn h0.hz)
  have h2 := mul_le_mul_of_nonneg_right (real_cert h0.hz h0.hu).fmin (sq_nonneg (x-X))
  unfold drift at h2
  have h3 := pow_le_pow_left₀ hx hh 2
  have h4 := mul_le_mul_of_nonneg_left hh
    (add_nonneg (a_nn h0.hz) (mul_nonneg (b_nn h0.hz) h0.hx))
  have h5 := mul_le_mul_of_nonneg_right hm.tip (show 0 ≤ x-X/2 by linarith only [h0.hX,hQ])
  have h6 := mul_le_mul_of_nonneg_right
    (show 0.04 ≤ tipMax/2 by norm_num [tipMax,clip]) h0.hX
  unfold fixed
  unfold atNeg at he
  linarith only [he,h1,h2,h3,h4,h5,h6,hh]

end Arbor.LowOE
end
end

section
noncomputable section
namespace Arbor.LowOE
open Fund

variable {z D x X w φ ξ ν νj e y p A : ℝ}

theorem core_fee (h0 : Region z D x X w) (hp : PaysAt z φ X y A p)
    (hm : Mode φ ξ ν νj) (e : ℝ) :
    fixed z D x X νj + residual z D x X νj e + sigma z*A^2 + yReserve z*y^2 ≤
      p + ν*(X+y) + slopeL z D x X*y + Z z*|y| + w := by
  obtain ⟨hl,hu,_⟩ := slope_bounds h0
  have h (m : ℝ) := pay_v (m := m) h0.hz h0.hu h0.hX h0.hX1 hm hl hu hp
  rcases le_or_gt x X with hQ|hQ
  · obtain ⟨_,_,hn,hn',_⟩ := hm.val
    have h1 := h (m := price z+νj) (Or.inl rfl)
    linarith only [h1, res_high h0 hm hQ e, fixed_high h0 hQ (hn.trans hn')]
  have h1 := h (m := 0.35+νj/2) (Or.inr ⟨(h0.rev hQ).1,rfl⟩)
  linarith only [h1, res_low h0 hm hQ e, fixed_low h0 hQ hm]

def polynomial (z x X e y νj : ℝ) :=
  let r := x+e-(X+y)
  d z*r^2 + (a z+b z*(x+e))*r + f z*(x+e)^2 + (j z+νj)*(x+e)

theorem real_expand (_hz : 0 < z) (x X e y νj : ℝ) :
    let R := z*(x+e-(X+y))
    (R+z*(x+e))^2/(24*z) + mu*(1+1.85*R+2.45*z*(x+e))^2 +
      clip*(0.625*R^2/z) + νj*(x+e) = mu + polynomial z x X e y νj := by
  intro R
  unfold R polynomial d a b f j
  dsimp only
  field_simp
  ring

theorem polynomial_bound (h0 : Region z D x X w) (e y νj : ℝ) :
    polynomial z x X e y νj ≤ vW z * (x+e-(X+y)+D)^2 + 0.30*x +
      0.28*e^2 + 0.245*max 0 e + Z z*|e| + fixed z D x X νj +
      residual z D x X νj e + yReserve z*y^2 - slopeL z D x X*y := by
  have hm := matrix h0 e y
  unfold polynomial fixed residual ecoef slopeL
  dsimp only
  unfold drift at hm ⊢
  linarith only [hm]

theorem kernel_fee (h0 : Region z D x X w) (hp : PaysAt z φ X y A p)
    (hm : Mode φ ξ ν νj) (e : ℝ) :
    polynomial z x X e y νj + sigma z*A^2 ≤ room z D x X w e y p + ν*(X+y) := by
  have hv := mul_le_mul_of_nonneg_right (vW_limit h0.hz) (sq_nonneg (x+e-(X+y)+D))
  unfold room
  linarith only [polynomial_bound h0 e y νj,core_fee h0 hp hm e,hv]

theorem v_real : VReal := by
  intro z D x X w e y p A φ ξ ν νj h0 hp hm R
  have hξ := hm.val.2.2.2.2.2.1
  have hk := mul_le_mul_of_nonneg_right hξ
    (show 0 ≤ 0.625*R^2/z from div_nonneg (by positivity) h0.hz.le)
  have hR := real_expand h0.hz x X e y νj
  dsimp only at hR
  unfold R at hk ⊢
  linarith only [hk,hR,kernel_fee h0 hp hm e]

end Arbor.LowOE
end
end

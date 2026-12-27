import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Spectral
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.BridgeLemmas

section
noncomputable section

namespace Arbor.Fund

open BridgeLemmas

def q : ℝ := 49 / 120

def rate : ℝ := (4 + 20 / 3) / (1 - 4 * q ^ 2)

def c (z : ℝ) : ℝ := 1 / 6 + 4 * z / 3

def kr (z : ℝ) : ℝ :=
  1 / 6 + (5 / 6) * z + (625 / 126) * z ^ 2 + if 37 / 100 < z then 1 / 25 else 0

def K (z : ℝ) : ℝ := max (2 / 3 + 1 / (12 * z)) (kr z)

def rho (z : ℝ) : ℝ := rho0 z - 9 / 20 * z ^ 2

def templ (z x : ℝ) : ℝ := rho0 z * x - 9 / 20 * z ^ 2 * x ^ 2

def aval (z : ℝ) : ℝ := 2 * rho0 z - muStar z - 9 / 20 * z ^ 2

def bval (z : ℝ) : ℝ := z * (rho0 z - 9 / 10 * z ^ 2)

def T (z : ℝ) : ℝ := max 0 (aval z) / 2 + 11 / 2000

def C (z : ℝ) : ℝ := SLeaf z + T z

def eps (z : ℝ) : ℝ := (1 - z / q) * max 0 (4 * q * c z * z - 3 / 10)

def R (z : ℝ) : ℝ := rho z - T z - eps z

def V (z : ℝ) : ℝ := (2 + 2 * c z * z) / (1 - z)

def cut (z : ℝ) : ℝ := min (q / 2) (q - z)

def gamma (z : ℝ) : ℝ := K z * Jet.err z

def up (z : ℝ) : ℝ := z * ((q - z) * V z - 3 / 2 * cut z)

def dn (z : ℝ) : ℝ := z * (q - z) * (V z - 9 / 40)

def phi (z b d e : ℝ) : ℝ :=
  z * V z * |e| + up z * max 0 d + dn z * max 0 (-d) + R z * (b + q * d)

def demand (d j : ℝ) : ℝ := 3 / 2 * |d| + q ^ 2 * j

def sigma (z b d e j : ℝ) : ℝ := phi z b d e + rate * gamma z * demand d j

def G (z b e : ℝ) : ℝ := 2 * c z * z * |e| + eps z * b

def r (b : ℝ) : ℝ := 1 / 2 + 11 / 50 * b

def M (z b x e : ℝ) : ℝ :=
  -templ z x + T z * b + 1 / 2 * |e| + 3 / 2 * max 0 (r b * x - (x + e))

def H (z b d e j g ω res act childSigma : ℝ) : ℝ :=
  sigma z b d e j + childSigma + G z b e - gamma z * (ω * g + res) + C z * act

def Range (b d : ℝ) : Prop :=
  (b = 0 ∧ 0 ≤ d ∧ d ≤ 1) ∨ (b = 1 ∧ -2 ≤ d ∧ d ≤ 0)

theorem q_pos : 0 < q := by norm_num [q]

theorem q_lt : q < 1 := by norm_num [q]

theorem rate_pos : 0 < rate := by norm_num [rate, q]

theorem rate_identity : 4 * (1 + rate * q ^ 2) + 20 / 3 = rate := by norm_num [rate, q]

theorem rate_three_le : 16 / 3 + rate * q ^ 2 ≤ rate / 3 := by norm_num [rate, q]

theorem c_pos {z : ℝ} (hz : 0 ≤ z) : 0 < c z := by unfold c; positivity

theorem cq_le {z : ℝ} (hz : z ≤ q) : c z * q ≤ 3 / 10 := by
  unfold c
  norm_num [q] at hz ⊢
  linarith

theorem T_lower (z : ℝ) : 11 / 2000 ≤ T z := by
  unfold T
  linarith only [le_max_left (0 : ℝ) (aval z)]

theorem C_ge_SLeaf (z : ℝ) : SLeaf z ≤ C z := by
  unfold C
  linarith only [T_lower z]

theorem C_lower {z : ℝ} (h0 : 0 ≤ z) : 211 / 1000 ≤ C z := by
  have hT : aval z / 2 + 11 / 2000 ≤ T z := by
    unfold T
    linarith only [le_max_right (0 : ℝ) (aval z)]
  have h : muStar z / 2 - 9 / 40 * z ^ 2 + 11 / 2000 ≤ C z := by
    unfold C SLeaf
    unfold aval at hT
    linarith only [hT]
  unfold muStar at h
  split_ifs at h with h1 h2
  · nlinarith only [h0, h, h1]
  · nlinarith only [h0, h, h2]
  · by_cases h3 : z ≤ 7 / 25
    · nlinarith only [h0, h, h3]
    · have h4 : rho0 z ≤ (1-z)/3 := (min_le_right _ _).trans (min_le_right _ _)
      unfold C SLeaf muStar
      rw [ite_eq_right h1, ite_eq_right h2]
      linarith only [h3, h4, T_lower z]

theorem K_kr (z : ℝ) : kr z ≤ K z := le_max_right _ _

theorem K_left (z : ℝ) : 2 / 3 + 1 / (12 * z) ≤ K z := le_max_left _ _

theorem K_c {z : ℝ} (hz : 0 < z) : c z / (2 * z) ≤ K z := by
  apply le_trans _ (K_left z)
  unfold c
  apply le_of_eq
  field_simp
  ring

theorem K_bridge {z : ℝ} (hz : 0 < z) : KFork z ≤ K z := by
  have hR : 1 / 6 + 5 / 6 * z + 625 / 126 * z ^ 2 ≤ K z := by
    apply le_trans _ (K_kr z)
    unfold kr
    split <;> linarith
  refine max_le (K_left z) (max_le hR ?_)
  rcases le_total z (3171 / 10000) with h|h
  · rw [max_eq_left (by linarith : z - 3171 / 10000 ≤ 0)]
    apply le_trans _ (K_left z)
    have h' : (1 : ℝ) / (12 * (3171 / 10000)) ≤ 1 / (12 * z) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  · rw [max_eq_right (by linarith : 0 ≤ z - 3171 / 10000)]
    nlinarith only [h, hR, sq_nonneg (z - 3171 / 10000)]

theorem K_lower {z : ℝ} (hz : 0 < z) : 9294 / 10000 ≤ K z := by
  refine le_trans ?_ (K_bridge hz)
  unfold KFork
  apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
  linarith only [le_max_left (0 : ℝ) (z - 3171 / 10000)]

theorem K_pos {z : ℝ} (hz : 0 ≤ z) : 0 < K z :=
  lt_of_lt_of_le (by positivity) (K_left z)

theorem gamma_nonneg {z : ℝ} (hz : 0 ≤ z) (hzq : z ≤ q) : 0 ≤ gamma z := by
  unfold gamma Jet.err
  have hk := K_pos hz
  have hq : 0 < Jet.q := q_pos
  have h : 0 ≤ Jet.q - z := sub_nonneg.mpr hzq
  positivity

theorem eps_nonneg {z : ℝ} (hzq : z ≤ q) : 0 ≤ eps z := by
  unfold eps
  exact mul_nonneg (sub_nonneg.mpr ((div_le_one q_pos).mpr hzq)) (le_max_left _ _)

theorem eps_zero_left {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 31 / 100) : eps z = 0 := by
  have h : 4 * q * c z * z - 3 / 10 ≤ 0 := by
    unfold c q
    nlinarith only [hz,hu,mul_nonneg hz (sub_nonneg.mpr hu)]
  rw [eps,max_eq_left h,mul_zero]

theorem M_leaf (z : ℝ) : M z 1 1 0 - C z = -muStar z + 9 / 20 * z ^ 2 := by
  unfold M r C SLeaf templ
  norm_num
  ring

theorem M_low (z x e : ℝ) :
    M z 0 x e = -templ z x + 1 / 2 * |e| + 3 / 2 * max 0 (x / 2 - (x + e)) := by
  unfold M r
  ring_nf

theorem M_high (z d e : ℝ) :
    M z 1 (1 - z * d) e + C z =
    max 0 (-aval z) + bval z * d + 9 / 20 * z ^ 4 * d ^ 2 + 11 / 1000 +
    1 / 2 * |e| + 3 / 2 * max 0 (18 / 25 * (1 - z * d) - (1 - z * d + e)) := by
  have hh : max 0 (-aval z) = max 0 (aval z) - aval z := by
    rcases le_total (aval z) 0 with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h),zero_sub]
    · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),sub_self]
  have hr : r 1 = 18 / 25 := by norm_num [r]
  rw [hh,M,hr]
  unfold templ C SLeaf T aval bval
  ring

end Arbor.Fund
end
end

section
noncomputable section
namespace Arbor.Fund

theorem moment_mono_pos {W : Type*} [Fintype W] {A : W → W → Prop}
    (sp : SpeSplit A (bias A)) {f g : ℝ → ℝ}
    (h : ∀ z : ℝ, 0 < z → z ≤ q → f z ≤ g z) : sp.moment f ≤ sp.moment g := by
  apply Finset.sum_le_sum
  intro i _
  rcases (sp.bound i).1.eq_or_lt with hi|hi
  · have hw : sp.wt i = 0 := by
      rw [SpeSplit.wt, sp.vec_eq_zero_of_eig_zero i hi.symm]
      simp [dot, avg]
    rw [hw, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right (h _ hi (sp.bound i).2) (sp.wt_nonneg i)

theorem moment_nonneg_pos {W : Type*} [Fintype W] {A : W → W → Prop}
    (sp : SpeSplit A (bias A)) {f : ℝ → ℝ}
    (h : ∀ z : ℝ, 0 < z → z ≤ q → 0 ≤ f z) : 0 ≤ sp.moment f := by
  have hh := moment_mono_pos (f := fun _ => 0) (g := f) sp h
  have h0 : sp.moment (fun _ => 0) = 0 := by simp [SpeSplit.moment]
  exact h0.symm.le.trans hh

theorem moment_eq_pos {W : Type*} [Fintype W] {A : W → W → Prop}
    (sp : SpeSplit A (bias A)) {f g : ℝ → ℝ}
    (h : ∀ z : ℝ, 0 < z → z ≤ q → f z = g z) : sp.moment f = sp.moment g :=
  le_antisymm (moment_mono_pos sp (fun z hz hu => (h z hz hu).le))
    (moment_mono_pos sp (fun z hz hu => (h z hz hu).ge))

end Arbor.Fund
end
end

section
noncomputable section

namespace Arbor.Fund

open BridgeLemmas BernsteinCert

def marginCost (z zk : ℝ) : ℝ :=
  (2 + 2 * c z * z) * z * (q - z) * (q + z) +
    3 / 2 * rate * q ^ 2 * zk * z * (q - z) * (1 - z)

def mP (z r0 t u zk : ℝ) : ℝ :=
  (1 - z) * (q + z) * ((1 - q) * u + 3 / 2 * t * z + z * (r0 - 9 / 20 * z ^ 3)) -
    marginCost z zk

def mQ (z r0 u zk : ℝ) : ℝ :=
  (1 - z) * (q + z) * ((1 + q) * u + 9 / 40 * z * (q - z) -
    z * (r0 - 9 / 10 * z ^ 2 + 9 / 10 * z ^ 3)) - marginCost z zk

def mJ (z t u : ℝ) : ℝ :=
  2 * u - 3 / 2 * (z / q) * (t + 3 / 20 * (49 / 11) * (q - z))

def epsPoly (z : ℝ) : ℝ := (1 - z / q) * (4 * q * c z * z - 3 / 10)

def lowR (z r0 e : ℝ) : ℝ := r0 - 9 / 20 * z ^ 2 - 11 / 2000 - e

def lowS (z m e : ℝ) : ℝ := m / 2 - 9 / 40 * z ^ 2 - 11 / 2000 - e

def bigK (z j : ℝ) : ℝ := z * (1 / 6 + 5 / 6 * z + 625 / 126 * z ^ 2 + j)

def Margin (z : ℝ) : Prop :=
  up z + 3 / 2 * rate * gamma z ≤ (1 - q) * R z + z * (rho0 z - 9 / 20 * z ^ 3) ∧
  dn z + 3 / 2 * rate * gamma z ≤
    (1 + q) * R z - z * (rho0 z - 9 / 10 * z ^ 2 + 9 / 10 * z ^ 3) ∧
  3 / 2 * (z / q) * (cut z + 3 / 20 * (49 / 11) * (q - z)) ≤ 2 * R z

theorem margin_of_poly {z : ℝ} (hz : 0 < z) (hzq : z ≤ q)
    (hp : 0 ≤ mP z (rho0 z) (cut z) (R z) (z * K z))
    (hq : 0 ≤ mQ z (rho0 z) (R z) (z * K z))
    (hj : 0 ≤ mJ z (cut z) (R z)) : Margin z := by
  have h0 := q_pos
  have hx := lt_of_le_of_lt hzq q_lt
  have hy : 0 < (1-z) * (q+z) := mul_pos (sub_pos.mpr hx) (by positivity)
  have hs : marginCost z (z * K z) =
      (1-z) * (q+z) * (z * (q-z) * V z + 3 / 2 * rate * gamma z) := by
    unfold marginCost V gamma Jet.err
    change (2 + 2*c z*z)*z*(q-z)*(q+z)+3/2*rate*q^2*(z*K z)*z*(q-z)*(1-z) =
      (1-z)*(q+z)*(z*(q-z)*((2+2*c z*z)/(1-z))+
        3/2*rate*(K z*(q^2*z^2*(q-z)/(q+z))))
    have h1 : 0 < 1-z := sub_pos.mpr hx
    field_simp
  rw [mP, hs, sub_nonneg, mul_le_mul_iff_right₀ hy] at hp
  rw [mQ, hs, sub_nonneg, mul_le_mul_iff_right₀ hy] at hq
  refine ⟨?_, ?_, sub_nonneg.mp hj⟩
  · unfold up
    linarith only [hp]
  · unfold dn
    linarith only [hq]

theorem R_options (z : ℝ) :
    R z = lowR z (rho0 z) (eps z) ∨ R z = lowS z (muStar z) (eps z) := by
  unfold R T
  rcases le_total (aval z) 0 with h|h
  · left
    rw [max_eq_left h]
    unfold lowR rho
    ring
  · right
    rw [max_eq_right h]
    unfold lowS rho aval
    ring

theorem eps_options (z : ℝ) : eps z = 0 ∨ eps z = epsPoly z := by
  unfold eps
  rcases le_total (4 * q * c z * z - 3 / 10) 0 with h|h
  · left; rw [max_eq_left h, mul_zero]
  · right; rw [max_eq_right h]; rfl

theorem zk_options {z : ℝ} (hz : 0 < z) :
    z * K z = c z / 2 ∨ z * K z = bigK z (if 37 / 100 < z then 1 / 25 else 0) := by
  rcases le_total (kr z) (2 / 3 + 1 / (12 * z)) with h|h
  · left
    rw [K,max_eq_left h]
    unfold c
    field_simp
    ring
  · right
    rw [K,max_eq_right h]
    rfl

theorem scaled_bernstein {x a b : ℝ} {A B D : ℤ} (L : ℕ) (cfs : List ℤ) (cert : Cert1D)
    (hD : 0 < D) (hAB : A < B) (hL : 0 < L)
    (ha : (A : ℝ) / D = a) (hb : (B : ℝ) / D = b)
    (h : check1DCert cfs A B D cert = true) (hl : a ≤ x) (hu : x ≤ b)
    {y : ℝ} (he : eval1D cfs x = (L : ℝ) * y) : 0 ≤ y := by
  have hc := check1DCert_sound hD hAB h (ha.trans_le hl) (hu.trans_eq hb.symm)
  rw [he] at hc
  exact nonneg_of_mul_nonneg_right hc (Nat.cast_pos.mpr hL)

end Arbor.Fund
end
end

section
noncomputable section
namespace Arbor.Fund
open BernsteinCert

theorem piece0J0 {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ (1 / 10)) :
    0 ≤ mJ z (q / 2) (lowR z (13 / 50) 0) := by
  refine scaled_bernstein (A := 0) (B := 1) (D := 10) 11000
    [5599, -19275, 17100] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mJ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece0P1 {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ (1 / 10)) :
    0 ≤ mP z (13 / 50) (q / 2) (lowR z (13 / 50) 0) (c z / 2) := by
  refine scaled_bernstein (A := 0) (B := 1) (D := 10) 103593600000
    [6369607167, -29599134507, -126413629360, 796074990700, -510112728000, 248667804000, 46617120000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece0Q2 {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ (1 / 10)) :
    0 ≤ mQ z (13 / 50) (lowR z (13 / 50) 0) (c z / 2) := by
  refine scaled_bernstein (A := 0) (B := 1) (D := 10) 103593600000
    [15161459313, -47924511423, -218019831190, 873906157300, -412605252000, 127851768000, 93234240000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece0P3 {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ (1 / 10)) :
    0 ≤ mP z (13 / 50) (q / 2) (lowR z (13 / 50) 0) (bigK z 0) := by
  refine scaled_bernstein (A := 0) (B := 1) (D := 10) 103593600000
    [6369607167, -1363374507, -54383629360, -1441169300, -802074328000, 5353879804000, -4069382880000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece0Q4 {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ (1 / 10)) :
    0 ≤ mQ z (13 / 50) (lowR z (13 / 50) 0) (bigK z 0) := by
  refine scaled_bernstein (A := 0) (B := 1) (D := 10) 103593600000
    [15161459313, -19688751423, -145989831190, 76389997300, -704566852000, 5233063768000, -4022765760000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece0J5 {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ (1 / 10)) :
    0 ≤ mJ z (q / 2) (lowS z (43 / 100) 0) := by
  refine scaled_bernstein (A := 0) (B := 1) (D := 10) 11000
    [4609, -19275, 22050] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mJ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece0P6 {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ (1 / 10)) :
    0 ≤ mP z (13 / 50) (q / 2) (lowS z (43 / 100) 0) (c z / 2) := by
  refine scaled_bernstein (A := 0) (B := 1) (D := 10) 103593600000
    [5243350497, -31231057437, -118024166410, 804234605350, -523903626000, 248667804000, 46617120000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece0Q7 {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ (1 / 10)) :
    0 ≤ mQ z (13 / 50) (lowS z (43 / 100) 0) (c z / 2) := by
  refine scaled_bernstein (A := 0) (B := 1) (D := 10) 103593600000
    [12480651183, -51808947693, -198050546140, 893328338650, -445431474000, 127851768000, 93234240000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece0P8 {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ (1 / 10)) :
    0 ≤ mP z (13 / 50) (q / 2) (lowS z (43 / 100) 0) (bigK z 0) := by
  refine scaled_bernstein (A := 0) (B := 1) (D := 10) 103593600000
    [5243350497, -2995297437, -45994166410, 6718445350, -815865226000, 5353879804000, -4069382880000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece0Q9 {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ (1 / 10)) :
    0 ≤ mQ z (13 / 50) (lowS z (43 / 100) 0) (bigK z 0) := by
  refine scaled_bernstein (A := 0) (B := 1) (D := 10) 103593600000
    [12480651183, -23573187693, -126020546140, 95812178650, -737393074000, 5233063768000, -4022765760000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece0J10 {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ (1 / 10)) :
    0 ≤ mJ z (q / 2) (lowR z (13 / 50) (epsPoly z)) := by
  refine scaled_bernstein (A := 0) (B := 1) (D := 10) 4851000
    [5379759, -18269375, -7119700, 51744000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mJ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece0P11 {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ (1 / 10)) :
    0 ≤ mP z (13 / 50) (q / 2) (lowR z (13 / 50) (epsPoly z)) (c z / 2) := by
  refine scaled_bernstein (A := 0) (B := 1) (D := 10) 15228259200000
    [2040063790149, -6456338481229, -32213173760620, 137661630289700, -32939655336000, -11499450732000, 6852716640000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece0Q12 {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ (1 / 10)) :
    0 ≤ mQ z (13 / 50) (lowR z (13 / 50) (epsPoly z)) (c z / 2) := by
  refine scaled_bernstein (A := 0) (B := 1) (D := 10) 15228259200000
    [4855926486411, -12056028598481, -64493035908230, 177589902658300, 39430531476000, -95586936984000, 13705433280000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece0P13 {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ (1 / 10)) :
    0 ≤ mP z (13 / 50) (q / 2) (lowR z (13 / 50) (epsPoly z)) (bigK z 0) := by
  refine scaled_bernstein (A := 0) (B := 1) (D := 10) 15228259200000
    [2040063790149, -2305681761229, -21624763760620, 20426754769700, -75858010536000, 738966713268000, -598199283360000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece0Q14 {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ (1 / 10)) :
    0 ≤ mQ z (13 / 50) (lowR z (13 / 50) (epsPoly z)) (bigK z 0) := by
  refine scaled_bernstein (A := 0) (B := 1) (D := 10) 15228259200000
    [4855926486411, -7905371878481, -53904625908230, 60355027138300, -3487823724000, 654879227016000, -591346566720000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece0J15 {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ (1 / 10)) :
    0 ≤ mJ z (q / 2) (lowS z (43 / 100) (epsPoly z)) := by
  refine scaled_bernstein (A := 0) (B := 1) (D := 10) 4851000
    [4943169, -18269375, -4936750, 51744000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mJ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece0P16 {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ (1 / 10)) :
    0 ≤ mP z (13 / 50) (q / 2) (lowS z (43 / 100) (epsPoly z)) (c z / 2) := by
  refine scaled_bernstein (A := 0) (B := 1) (D := 10) 15228259200000
    [1874504059659, -6696231151939, -30979922706970, 138861093643250, -34966917342000, -11499450732000, 6852716640000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece0Q17 {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ (1 / 10)) :
    0 ≤ mQ z (13 / 50) (lowS z (43 / 100) (epsPoly z)) (c z / 2) := by
  refine scaled_bernstein (A := 0) (B := 1) (D := 10) 15228259200000
    [4461847691301, -12627040730171, -61557551005880, 180444963316750, 34605076842000, -95586936984000, 13705433280000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece0P18 {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ (1 / 10)) :
    0 ≤ mP z (13 / 50) (q / 2) (lowS z (43 / 100) (epsPoly z)) (bigK z 0) := by
  refine scaled_bernstein (A := 0) (B := 1) (D := 10) 15228259200000
    [1874504059659, -2545574431939, -20391512706970, 21626218123250, -77885272542000, 738966713268000, -598199283360000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece0Q19 {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ (1 / 10)) :
    0 ≤ mQ z (13 / 50) (lowS z (43 / 100) (epsPoly z)) (bigK z 0) := by
  refine scaled_bernstein (A := 0) (B := 1) (D := 10) 15228259200000
    [4461847691301, -8476384010171, -50969141005880, 63210087796750, -8313278358000, 654879227016000, -591346566720000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece1J0 {z : ℝ} (hl : (1 / 10) ≤ z) (hu : z ≤ (1 / 5)) :
    0 ≤ mJ z (q / 2) (lowR z (13 / 50) 0) := by
  refine scaled_bernstein (A := 1) (B := 2) (D := 10) 11000
    [5599, -19275, 17100] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mJ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece1P1 {z : ℝ} (hl : (1 / 10) ≤ z) (hu : z ≤ (1 / 5)) :
    0 ≤ mP z (13 / 50) (q / 2) (lowR z (13 / 50) 0) (c z / 2) := by
  refine scaled_bernstein (A := 1) (B := 2) (D := 10) 103593600000
    [6369607167, -29599134507, -126413629360, 796074990700, -510112728000, 248667804000, 46617120000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece1Q2 {z : ℝ} (hl : (1 / 10) ≤ z) (hu : z ≤ (1 / 5)) :
    0 ≤ mQ z (13 / 50) (lowR z (13 / 50) 0) (c z / 2) := by
  refine scaled_bernstein (A := 1) (B := 2) (D := 10) 103593600000
    [15161459313, -47924511423, -218019831190, 873906157300, -412605252000, 127851768000, 93234240000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece1P3 {z : ℝ} (hl : (1 / 10) ≤ z) (hu : z ≤ (1 / 5)) :
    0 ≤ mP z (13 / 50) (q / 2) (lowR z (13 / 50) 0) (bigK z 0) := by
  refine scaled_bernstein (A := 1) (B := 2) (D := 10) 103593600000
    [6369607167, -1363374507, -54383629360, -1441169300, -802074328000, 5353879804000, -4069382880000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece1Q4 {z : ℝ} (hl : (1 / 10) ≤ z) (hu : z ≤ (1 / 5)) :
    0 ≤ mQ z (13 / 50) (lowR z (13 / 50) 0) (bigK z 0) := by
  refine scaled_bernstein (A := 1) (B := 2) (D := 10) 103593600000
    [15161459313, -19688751423, -145989831190, 76389997300, -704566852000, 5233063768000, -4022765760000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece1J5 {z : ℝ} (hl : (1 / 10) ≤ z) (hu : z ≤ (1 / 5)) :
    0 ≤ mJ z (q / 2) (lowS z (4409 / 10000) 0) := by
  refine scaled_bernstein (A := 1) (B := 2) (D := 10) 110000
    [47289, -192750, 220500] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mJ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece1P6 {z : ℝ} (hl : (1 / 10) ≤ z) (hu : z ≤ (1 / 5)) :
    0 ≤ mP z (13 / 50) (q / 2) (lowS z (4409 / 10000) 0) (c z / 2) := by
  refine scaled_bernstein (A := 1) (B := 2) (D := 10) 1035936000000
    [53797526937, -310334134377, -1183582126060, 8042346053500, -5239036260000, 2486678040000, 466171200000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece1Q7 {z : ℝ} (hl : (1 / 10) ≤ z) (hu : z ≤ (1 / 5)) :
    0 ≤ mQ z (13 / 50) (lowS z (4409 / 10000) 0) (c z / 2) := by
  refine scaled_bernstein (A := 1) (B := 2) (D := 10) 1035936000000
    [128053268343, -513384993003, -1988456701840, 8933283386500, -4454314740000, 1278517680000, 932342400000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece1P8 {z : ℝ} (hl : (1 / 10) ≤ z) (hu : z ≤ (1 / 5)) :
    0 ≤ mP z (13 / 50) (q / 2) (lowS z (4409 / 10000) 0) (bigK z 0) := by
  refine scaled_bernstein (A := 1) (B := 2) (D := 10) 1035936000000
    [53797526937, -27976534377, -463282126060, 67184453500, -8158652260000, 53538798040000, -40693828800000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece1Q9 {z : ℝ} (hl : (1 / 10) ≤ z) (hu : z ≤ (1 / 5)) :
    0 ≤ mQ z (13 / 50) (lowS z (4409 / 10000) 0) (bigK z 0) := by
  refine scaled_bernstein (A := 1) (B := 2) (D := 10) 1035936000000
    [128053268343, -231027393003, -1268156701840, 958121786500, -7373930740000, 52330637680000, -40227657600000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece1J10 {z : ℝ} (hl : (1 / 10) ≤ z) (hu : z ≤ (1 / 5)) :
    0 ≤ mJ z (q / 2) (lowR z (13 / 50) (epsPoly z)) := by
  refine scaled_bernstein (A := 1) (B := 2) (D := 10) 4851000
    [5379759, -18269375, -7119700, 51744000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mJ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece1P11 {z : ℝ} (hl : (1 / 10) ≤ z) (hu : z ≤ (1 / 5)) :
    0 ≤ mP z (13 / 50) (q / 2) (lowR z (13 / 50) (epsPoly z)) (c z / 2) := by
  refine scaled_bernstein (A := 1) (B := 2) (D := 10) 15228259200000
    [2040063790149, -6456338481229, -32213173760620, 137661630289700, -32939655336000, -11499450732000, 6852716640000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece1Q12 {z : ℝ} (hl : (1 / 10) ≤ z) (hu : z ≤ (1 / 5)) :
    0 ≤ mQ z (13 / 50) (lowR z (13 / 50) (epsPoly z)) (c z / 2) := by
  refine scaled_bernstein (A := 1) (B := 2) (D := 10) 15228259200000
    [4855926486411, -12056028598481, -64493035908230, 177589902658300, 39430531476000, -95586936984000, 13705433280000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece1P13 {z : ℝ} (hl : (1 / 10) ≤ z) (hu : z ≤ (1 / 5)) :
    0 ≤ mP z (13 / 50) (q / 2) (lowR z (13 / 50) (epsPoly z)) (bigK z 0) := by
  refine scaled_bernstein (A := 1) (B := 2) (D := 10) 15228259200000
    [2040063790149, -2305681761229, -21624763760620, 20426754769700, -75858010536000, 738966713268000, -598199283360000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece1Q14 {z : ℝ} (hl : (1 / 10) ≤ z) (hu : z ≤ (1 / 5)) :
    0 ≤ mQ z (13 / 50) (lowR z (13 / 50) (epsPoly z)) (bigK z 0) := by
  refine scaled_bernstein (A := 1) (B := 2) (D := 10) 15228259200000
    [4855926486411, -7905371878481, -53904625908230, 60355027138300, -3487823724000, 654879227016000, -591346566720000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece1J15 {z : ℝ} (hl : (1 / 10) ≤ z) (hu : z ≤ (1 / 5)) :
    0 ≤ mJ z (q / 2) (lowS z (4409 / 10000) (epsPoly z)) := by
  refine scaled_bernstein (A := 1) (B := 2) (D := 10) 48510000
    [49960449, -182693750, -49367500, 517440000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mJ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece1P16 {z : ℝ} (hl : (1 / 10) ≤ z) (hu : z ≤ (1 / 5)) :
    0 ≤ mP z (13 / 50) (q / 2) (lowS z (4409 / 10000) (epsPoly z)) (c z / 2) := by
  refine scaled_bernstein (A := 1) (B := 2) (D := 10) 152282592000000
    [18945551825739, -66671774840419, -310290274977820, 1388610936432500, -349669173420000, -114994507320000, 68527166400000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece1Q17 {z : ℝ} (hl : (1 / 10) ≤ z) (hu : z ≤ (1 / 5)) :
    0 ≤ mQ z (13 / 50) (lowS z (4409 / 10000) (epsPoly z)) (c z / 2) := by
  refine scaled_bernstein (A := 1) (B := 2) (D := 10) 152282592000000
    [45095750120421, -125578848164441, -616744342403480, 1804449633167500, 346050768420000, -955869369840000, 137054332800000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece1P18 {z : ℝ} (hl : (1 / 10) ≤ z) (hu : z ≤ (1 / 5)) :
    0 ≤ mP z (13 / 50) (q / 2) (lowS z (4409 / 10000) (epsPoly z)) (bigK z 0) := by
  refine scaled_bernstein (A := 1) (B := 2) (D := 10) 152282592000000
    [18945551825739, -25165207640419, -204406174977820, 216262181232500, -778852725420000, 7389667132680000, -5981992833600000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece1Q19 {z : ℝ} (hl : (1 / 10) ≤ z) (hu : z ≤ (1 / 5)) :
    0 ≤ mQ z (13 / 50) (lowS z (4409 / 10000) (epsPoly z)) (bigK z 0) := by
  refine scaled_bernstein (A := 1) (B := 2) (D := 10) 152282592000000
    [45095750120421, -84072280964441, -510860242403480, 632100877967500, -83132783580000, 6548792270160000, -5913465667200000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece2J0 {z : ℝ} (hl : (1 / 5) ≤ z) (hu : z ≤ (49 / 240)) :
    0 ≤ mJ z (q / 2) (lowR z (3 / 10 - z / 5) 0) := by
  refine scaled_bernstein (A := 48) (B := 49) (D := 240) 11000
    [6479, -23675, 17100] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mJ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece2P1 {z : ℝ} (hl : (1 / 5) ≤ z) (hu : z ≤ (49 / 240)) :
    0 ≤ mP z (3 / 10 - z / 5) (q / 2) (lowR z (3 / 10 - z / 5) 0) (c z / 2) := by
  refine scaled_bernstein (A := 48) (B := 49) (D := 240) 103593600000
    [7370724207, -31462092747, -142126764160, 791931246700, -489394008000, 248667804000, 46617120000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece2Q2 {z : ℝ} (hl : (1 / 5) ≤ z) (hu : z ≤ (49 / 240)) :
    0 ≤ mQ z (3 / 10 - z / 5) (lowR z (3 / 10 - z / 5) 0) (c z / 2) := by
  refine scaled_bernstein (A := 48) (B := 49) (D := 240) 103593600000
    [17544399873, -58078410783, -235111336390, 919487341300, -433323972000, 127851768000, 93234240000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece2P3 {z : ℝ} (hl : (1 / 5) ≤ z) (hu : z ≤ (49 / 240)) :
    0 ≤ mP z (3 / 10 - z / 5) (q / 2) (lowR z (3 / 10 - z / 5) 0) (bigK z 0) := by
  refine scaled_bernstein (A := 48) (B := 49) (D := 240) 103593600000
    [7370724207, -3226332747, -70096764160, -5584913300, -781355608000, 5353879804000, -4069382880000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece2Q4 {z : ℝ} (hl : (1 / 5) ≤ z) (hu : z ≤ (49 / 240)) :
    0 ≤ mQ z (3 / 10 - z / 5) (lowR z (3 / 10 - z / 5) 0) (bigK z 0) := by
  refine scaled_bernstein (A := 48) (B := 49) (D := 240) 103593600000
    [17544399873, -29842650783, -163081336390, 121971181300, -725285572000, 5233063768000, -4022765760000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece2J5 {z : ℝ} (hl : (1 / 5) ≤ z) (hu : z ≤ (49 / 240)) :
    0 ≤ mJ z (q / 2) (lowS z (447 / 1000) 0) := by
  refine scaled_bernstein (A := 48) (B := 49) (D := 240) 11000
    [4796, -19275, 22050] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mJ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece2P6 {z : ℝ} (hl : (1 / 5) ≤ z) (hu : z ≤ (49 / 240)) :
    0 ≤ mP z (3 / 10 - z / 5) (q / 2) (lowS z (447 / 1000) 0) (c z / 2) := by
  refine scaled_bernstein (A := 48) (B := 49) (D := 240) 51796800000
    [2728043934, -14615388264, -62276792345, 393916142675, -251592453000, 124333902000, 23308560000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece2Q7 {z : ℝ} (hl : (1 / 5) ≤ z) (hu : z ≤ (49 / 240)) :
    0 ≤ mQ z (3 / 10 - z / 5) (lowS z (447 / 1000) 0) (c z / 2) := by
  refine scaled_bernstein (A := 48) (B := 49) (D := 240) 51796800000
    [6493513026, -26383624821, -96641109530, 454865329325, -233075097000, 63925884000, 46617120000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece2P8 {z : ℝ} (hl : (1 / 5) ≤ z) (hu : z ≤ (49 / 240)) :
    0 ≤ mP z (3 / 10 - z / 5) (q / 2) (lowS z (447 / 1000) 0) (bigK z 0) := by
  refine scaled_bernstein (A := 48) (B := 49) (D := 240) 51796800000
    [2728043934, -497508264, -26261792345, -4841937325, -397573253000, 2676939902000, -2034691440000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece2Q9 {z : ℝ} (hl : (1 / 5) ≤ z) (hu : z ≤ (49 / 240)) :
    0 ≤ mQ z (3 / 10 - z / 5) (lowS z (447 / 1000) 0) (bigK z 0) := by
  refine scaled_bernstein (A := 48) (B := 49) (D := 240) 51796800000
    [6493513026, -12265744821, -60626109530, 56107249325, -379055897000, 2616531884000, -2011382880000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece2J10 {z : ℝ} (hl : (1 / 5) ≤ z) (hu : z ≤ (49 / 240)) :
    0 ≤ mJ z (q / 2) (lowR z (3 / 10 - z / 5) (epsPoly z)) := by
  refine scaled_bernstein (A := 48) (B := 49) (D := 240) 4851000
    [5767839, -20209775, -7119700, 51744000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mJ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece2P11 {z : ℝ} (hl : (1 / 5) ≤ z) (hu : z ≤ (49 / 240)) :
    0 ≤ mP z (3 / 10 - z / 5) (q / 2) (lowR z (3 / 10 - z / 5) (epsPoly z)) (c z / 2) := by
  refine scaled_bernstein (A := 48) (B := 49) (D := 240) 15228259200000
    [2187227995029, -6730193342509, -34523004576220, 137052499921700, -29894003496000, -11499450732000, 6852716640000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece2Q12 {z : ℝ} (hl : (1 / 5) ≤ z) (hu : z ≤ (49 / 240)) :
    0 ≤ mQ z (3 / 10 - z / 5) (lowR z (3 / 10 - z / 5) (epsPoly z)) (c z / 2) := by
  refine scaled_bernstein (A := 48) (B := 49) (D := 240) 15228259200000
    [5206218748731, -13548651804401, -67005487172630, 184290336706300, 36384879636000, -95586936984000, 13705433280000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece2P13 {z : ℝ} (hl : (1 / 5) ≤ z) (hu : z ≤ (49 / 240)) :
    0 ≤ mP z (3 / 10 - z / 5) (q / 2) (lowR z (3 / 10 - z / 5) (epsPoly z)) (bigK z 0) := by
  refine scaled_bernstein (A := 48) (B := 49) (D := 240) 15228259200000
    [2187227995029, -2579536622509, -23934594576220, 19817624401700, -72812358696000, 738966713268000, -598199283360000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece2Q14 {z : ℝ} (hl : (1 / 5) ≤ z) (hu : z ≤ (49 / 240)) :
    0 ≤ mQ z (3 / 10 - z / 5) (lowR z (3 / 10 - z / 5) (epsPoly z)) (bigK z 0) := by
  refine scaled_bernstein (A := 48) (B := 49) (D := 240) 15228259200000
    [5206218748731, -9397995084401, -56417077172630, 67055461186300, -6533475564000, 654879227016000, -591346566720000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece2J15 {z : ℝ} (hl : (1 / 5) ≤ z) (hu : z ≤ (49 / 240)) :
    0 ≤ mJ z (q / 2) (lowS z (447 / 1000) (epsPoly z)) := by
  refine scaled_bernstein (A := 48) (B := 49) (D := 240) 4851000
    [5025636, -18269375, -4936750, 51744000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mJ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece2P16 {z : ℝ} (hl : (1 / 5) ≤ z) (hu : z ≤ (49 / 240)) :
    0 ≤ mP z (3 / 10 - z / 5) (q / 2) (lowS z (447 / 1000) (epsPoly z)) (c z / 2) := by
  refine scaled_bernstein (A := 48) (B := 49) (D := 240) 7614129600000
    [952888226598, -3201094929158, -15969873597065, 68224976301625, -15960632751000, -5749725366000, 3426358320000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece2Q17 {z : ℝ} (hl : (1 / 5) ≤ z) (hu : z ≤ (49 / 240)) :
    0 ≤ mQ z (3 / 10 - z / 5) (lowS z (447 / 1000) (epsPoly z)) (c z / 2) := by
  refine scaled_bernstein (A := 48) (B := 49) (D := 240) 7614129600000
    [2268142398522, -6383955558337, -30428303462560, 91428052178375, 15779712501000, -47793468492000, 6852716640000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece2P18 {z : ℝ} (hl : (1 / 5) ≤ z) (hu : z ≤ (49 / 240)) :
    0 ≤ mP z (3 / 10 - z / 5) (q / 2) (lowS z (447 / 1000) (epsPoly z)) (bigK z 0) := by
  refine scaled_bernstein (A := 48) (B := 49) (D := 240) 7614129600000
    [952888226598, -1125766569158, -10675668597065, 9607538541625, -37419810351000, 369483356634000, -299099641680000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece2Q19 {z : ℝ} (hl : (1 / 5) ≤ z) (hu : z ≤ (49 / 240)) :
    0 ≤ mQ z (3 / 10 - z / 5) (lowS z (447 / 1000) (epsPoly z)) (bigK z 0) := by
  refine scaled_bernstein (A := 48) (B := 49) (D := 240) 7614129600000
    [2268142398522, -4308627198337, -25134098462560, 32810614418375, -5679465099000, 327439613508000, -295673283360000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

end Arbor.Fund
end
end

section
noncomputable section
namespace Arbor.Fund
open BernsteinCert

theorem piece3J0 {z : ℝ} (hl : (49 / 240) ≤ z) (hu : z ≤ (1 / 4)) :
    0 ≤ mJ z (q - z) (lowR z (3 / 10 - z / 5) 0) := by
  refine scaled_bernstein (A := 49) (B := 60) (D := 240) 539000
    [317471, -1564325, 2817900] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mJ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece3P1 {z : ℝ} (hl : (49 / 240) ≤ z) (hu : z ≤ (1 / 4)) :
    0 ≤ mP z (3 / 10 - z / 5) (q - z) (lowR z (3 / 10 - z / 5) 0) (c z / 2) := by
  refine scaled_bernstein (A := 49) (B := 60) (D := 240) 103593600000
    [7370724207, -18507497247, -186806899660, 668266386700, -334003608000, 248667804000, 46617120000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece3Q2 {z : ℝ} (hl : (49 / 240) ≤ z) (hu : z ≤ (1 / 4)) :
    0 ≤ mQ z (3 / 10 - z / 5) (lowR z (3 / 10 - z / 5) 0) (c z / 2) := by
  refine scaled_bernstein (A := 49) (B := 60) (D := 240) 103593600000
    [17544399873, -58078410783, -235111336390, 919487341300, -433323972000, 127851768000, 93234240000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece3P3 {z : ℝ} (hl : (49 / 240) ≤ z) (hu : z ≤ (1 / 4)) :
    0 ≤ mP z (3 / 10 - z / 5) (q - z) (lowR z (3 / 10 - z / 5) 0) (bigK z 0) := by
  refine scaled_bernstein (A := 49) (B := 60) (D := 240) 103593600000
    [7370724207, 9728262753, -114776899660, -129249773300, -625965208000, 5353879804000, -4069382880000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece3Q4 {z : ℝ} (hl : (49 / 240) ≤ z) (hu : z ≤ (1 / 4)) :
    0 ≤ mQ z (3 / 10 - z / 5) (lowR z (3 / 10 - z / 5) 0) (bigK z 0) := by
  refine scaled_bernstein (A := 49) (B := 60) (D := 240) 103593600000
    [17544399873, -29842650783, -163081336390, 121971181300, -725285572000, 5233063768000, -4022765760000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece3J5 {z : ℝ} (hl : (49 / 240) ≤ z) (hu : z ≤ (1 / 4)) :
    0 ≤ mJ z (q - z) (lowS z (447 / 1000) 0) := by
  refine scaled_bernstein (A := 49) (B := 60) (D := 240) 539000
    [235004, -1348725, 3060450] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mJ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece3P6 {z : ℝ} (hl : (49 / 240) ≤ z) (hu : z ≤ (1 / 4)) :
    0 ≤ mP z (3 / 10 - z / 5) (q - z) (lowS z (447 / 1000) 0) (c z / 2) := by
  refine scaled_bernstein (A := 49) (B := 60) (D := 240) 51796800000
    [2728043934, -8138090514, -84616860095, 332083712675, -173897253000, 124333902000, 23308560000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece3Q7 {z : ℝ} (hl : (49 / 240) ≤ z) (hu : z ≤ (1 / 4)) :
    0 ≤ mQ z (3 / 10 - z / 5) (lowS z (447 / 1000) 0) (c z / 2) := by
  refine scaled_bernstein (A := 49) (B := 60) (D := 240) 51796800000
    [6493513026, -26383624821, -96641109530, 454865329325, -233075097000, 63925884000, 46617120000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece3P8 {z : ℝ} (hl : (49 / 240) ≤ z) (hu : z ≤ (1 / 4)) :
    0 ≤ mP z (3 / 10 - z / 5) (q - z) (lowS z (447 / 1000) 0) (bigK z 0) := by
  refine scaled_bernstein (A := 49) (B := 60) (D := 240) 51796800000
    [2728043934, 5979789486, -48601860095, -66674367325, -319878053000, 2676939902000, -2034691440000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece3Q9 {z : ℝ} (hl : (49 / 240) ≤ z) (hu : z ≤ (1 / 4)) :
    0 ≤ mQ z (3 / 10 - z / 5) (lowS z (447 / 1000) 0) (bigK z 0) := by
  refine scaled_bernstein (A := 49) (B := 60) (D := 240) 51796800000
    [6493513026, -12265744821, -60626109530, 56107249325, -379055897000, 2616531884000, -2011382880000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece3J10 {z : ℝ} (hl : (49 / 240) ≤ z) (hu : z ≤ (1 / 4)) :
    0 ≤ mJ z (q - z) (lowR z (3 / 10 - z / 5) (epsPoly z)) := by
  refine scaled_bernstein (A := 49) (B := 60) (D := 240) 4851000
    [5767839, -23848025, 10700300, 51744000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mJ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece3P11 {z : ℝ} (hl : (49 / 240) ≤ z) (hu : z ≤ (1 / 4)) :
    0 ≤ mP z (3 / 10 - z / 5) (q - z) (lowR z (3 / 10 - z / 5) (epsPoly z)) (c z / 2) := by
  refine scaled_bernstein (A := 49) (B := 60) (D := 240) 15228259200000
    [2187227995029, -4825867804009, -41090984494720, 118873765501700, -7051614696000, -11499450732000, 6852716640000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece3Q12 {z : ℝ} (hl : (49 / 240) ≤ z) (hu : z ≤ (1 / 4)) :
    0 ≤ mQ z (3 / 10 - z / 5) (lowR z (3 / 10 - z / 5) (epsPoly z)) (c z / 2) := by
  refine scaled_bernstein (A := 49) (B := 60) (D := 240) 15228259200000
    [5206218748731, -13548651804401, -67005487172630, 184290336706300, 36384879636000, -95586936984000, 13705433280000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece3P13 {z : ℝ} (hl : (49 / 240) ≤ z) (hu : z ≤ (1 / 4)) :
    0 ≤ mP z (3 / 10 - z / 5) (q - z) (lowR z (3 / 10 - z / 5) (epsPoly z)) (bigK z 0) := by
  refine scaled_bernstein (A := 49) (B := 60) (D := 240) 15228259200000
    [2187227995029, -675211084009, -30502574494720, 1638889981700, -49969969896000, 738966713268000, -598199283360000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece3Q14 {z : ℝ} (hl : (49 / 240) ≤ z) (hu : z ≤ (1 / 4)) :
    0 ≤ mQ z (3 / 10 - z / 5) (lowR z (3 / 10 - z / 5) (epsPoly z)) (bigK z 0) := by
  refine scaled_bernstein (A := 49) (B := 60) (D := 240) 15228259200000
    [5206218748731, -9397995084401, -56417077172630, 67055461186300, -6533475564000, 654879227016000, -591346566720000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece3J15 {z : ℝ} (hl : (49 / 240) ≤ z) (hu : z ≤ (1 / 4)) :
    0 ≤ mJ z (q - z) (lowS z (447 / 1000) (epsPoly z)) := by
  refine scaled_bernstein (A := 49) (B := 60) (D := 240) 4851000
    [5025636, -21907625, 12883250, 51744000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mJ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece3P16 {z : ℝ} (hl : (49 / 240) ≤ z) (hu : z ≤ (1 / 4)) :
    0 ≤ mP z (3 / 10 - z / 5) (q - z) (lowS z (447 / 1000) (epsPoly z)) (c z / 2) := by
  refine scaled_bernstein (A := 49) (B := 60) (D := 240) 7614129600000
    [952888226598, -2248932159908, -19253863556315, 59135609091625, -4539438351000, -5749725366000, 3426358320000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece3Q17 {z : ℝ} (hl : (49 / 240) ≤ z) (hu : z ≤ (1 / 4)) :
    0 ≤ mQ z (3 / 10 - z / 5) (lowS z (447 / 1000) (epsPoly z)) (c z / 2) := by
  refine scaled_bernstein (A := 49) (B := 60) (D := 240) 7614129600000
    [2268142398522, -6383955558337, -30428303462560, 91428052178375, 15779712501000, -47793468492000, 6852716640000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece3P18 {z : ℝ} (hl : (49 / 240) ≤ z) (hu : z ≤ (1 / 4)) :
    0 ≤ mP z (3 / 10 - z / 5) (q - z) (lowS z (447 / 1000) (epsPoly z)) (bigK z 0) := by
  refine scaled_bernstein (A := 49) (B := 60) (D := 240) 7614129600000
    [952888226598, -173603799908, -13959658556315, 518171331625, -25998615951000, 369483356634000, -299099641680000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece3Q19 {z : ℝ} (hl : (49 / 240) ≤ z) (hu : z ≤ (1 / 4)) :
    0 ≤ mQ z (3 / 10 - z / 5) (lowS z (447 / 1000) (epsPoly z)) (bigK z 0) := by
  refine scaled_bernstein (A := 49) (B := 60) (D := 240) 7614129600000
    [2268142398522, -4308627198337, -25134098462560, 32810614418375, -5679465099000, 327439613508000, -295673283360000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece4J0 {z : ℝ} (hl : (1 / 4) ≤ z) (hu : z ≤ (37 / 100)) :
    0 ≤ mJ z (q - z) (lowR z ((1 - z) / 3) 0) := by
  refine scaled_bernstein (A := 25) (B := 37) (D := 100) 1617000
    [1060213, -5124175, 8453700] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mJ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece4P1 {z : ℝ} (hl : (1 / 4) ≤ z) (hu : z ≤ (37 / 100)) :
    0 ≤ mP z ((1 - z) / 3) (q - z) (lowR z ((1 - z) / 3) 0) (c z / 2) := by
  refine scaled_bernstein (A := 25) (B := 37) (D := 100) 103593600000
    [8204988407, -19225698247, -197282322860, 664813266700, -320191128000, 248667804000, 46617120000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece4Q2 {z : ℝ} (hl : (1 / 4) ≤ z) (hu : z ≤ (37 / 100)) :
    0 ≤ mQ z ((1 - z) / 3) (lowR z ((1 - z) / 3) 0) (c z / 2) := by
  refine scaled_bernstein (A := 25) (B := 37) (D := 100) 103593600000
    [19530183673, -64554209783, -247886921190, 950565421300, -447136452000, 127851768000, 93234240000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece4P3 {z : ℝ} (hl : (1 / 4) ≤ z) (hu : z ≤ (37 / 100)) :
    0 ≤ mP z ((1 - z) / 3) (q - z) (lowR z ((1 - z) / 3) 0) (bigK z 0) := by
  refine scaled_bernstein (A := 25) (B := 37) (D := 100) 103593600000
    [8204988407, 9010061753, -125252322860, -132702893300, -612152728000, 5353879804000, -4069382880000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece4Q4 {z : ℝ} (hl : (1 / 4) ≤ z) (hu : z ≤ (37 / 100)) :
    0 ≤ mQ z ((1 - z) / 3) (lowR z ((1 - z) / 3) 0) (bigK z 0) := by
  refine scaled_bernstein (A := 25) (B := 37) (D := 100) 103593600000
    [19530183673, -36318449783, -175856921190, 153049261300, -739098052000, 5233063768000, -4022765760000] (.split .leaf .leaf)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece4J5 {z : ℝ} (hl : (1 / 4) ≤ z) (hu : z ≤ (37 / 100)) :
    0 ≤ mJ z (q - z) (lowS z (447 / 1000) 0) := by
  refine scaled_bernstein (A := 25) (B := 37) (D := 100) 539000
    [235004, -1348725, 3060450] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mJ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece4P6 {z : ℝ} (hl : (1 / 4) ≤ z) (hu : z ≤ (37 / 100)) :
    0 ≤ mP z ((1 - z) / 3) (q - z) (lowS z (447 / 1000) 0) (c z / 2) := by
  refine scaled_bernstein (A := 25) (B := 37) (D := 100) 51796800000
    [2728043934, -7433078514, -86415360095, 326270960675, -166991013000, 124333902000, 23308560000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece4Q7 {z : ℝ} (hl : (1 / 4) ≤ z) (hu : z ≤ (37 / 100)) :
    0 ≤ mQ z ((1 - z) / 3) (lowS z (447 / 1000) 0) (c z / 2) := by
  refine scaled_bernstein (A := 25) (B := 37) (D := 100) 51796800000
    [6493513026, -27088636821, -94842609530, 460678081325, -239981337000, 63925884000, 46617120000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece4P8 {z : ℝ} (hl : (1 / 4) ≤ z) (hu : z ≤ (37 / 100)) :
    0 ≤ mP z ((1 - z) / 3) (q - z) (lowS z (447 / 1000) 0) (bigK z 0) := by
  refine scaled_bernstein (A := 25) (B := 37) (D := 100) 51796800000
    [2728043934, 6684801486, -50400360095, -72487119325, -312971813000, 2676939902000, -2034691440000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece4Q9 {z : ℝ} (hl : (1 / 4) ≤ z) (hu : z ≤ (37 / 100)) :
    0 ≤ mQ z ((1 - z) / 3) (lowS z (447 / 1000) 0) (bigK z 0) := by
  refine scaled_bernstein (A := 25) (B := 37) (D := 100) 51796800000
    [6493513026, -12970756821, -58827609530, 61920001325, -385962137000, 2616531884000, -2011382880000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece4J10 {z : ℝ} (hl : (1 / 4) ≤ z) (hu : z ≤ (37 / 100)) :
    0 ≤ mJ z (q - z) (lowR z ((1 - z) / 3) (epsPoly z)) := by
  refine scaled_bernstein (A := 25) (B := 37) (D := 100) 4851000
    [6091239, -25141625, 10700300, 51744000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mJ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece4P11 {z : ℝ} (hl : (1 / 4) ≤ z) (hu : z ≤ (37 / 100)) :
    0 ≤ mP z ((1 - z) / 3) (q - z) (lowR z ((1 - z) / 3) (epsPoly z)) (c z / 2) := by
  refine scaled_bernstein (A := 25) (B := 37) (D := 100) 15228259200000
    [2309864832429, -4931443351009, -42630871705120, 118366156861700, -5021180136000, -11499450732000, 6852716640000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece4Q12 {z : ℝ} (hl : (1 / 4) ≤ z) (hu : z ≤ (37 / 100)) :
    0 ≤ mQ z ((1 - z) / 3) (lowR z ((1 - z) / 3) (epsPoly z)) (c z / 2) := by
  refine scaled_bernstein (A := 25) (B := 37) (D := 100) 15228259200000
    [5498128967331, -14500594257401, -68883498138230, 188858814466300, 34354445076000, -95586936984000, 13705433280000] (.split .leaf .leaf)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece4P13 {z : ℝ} (hl : (1 / 4) ≤ z) (hu : z ≤ (37 / 100)) :
    0 ≤ mP z ((1 - z) / 3) (q - z) (lowR z ((1 - z) / 3) (epsPoly z)) (bigK z 0) := by
  refine scaled_bernstein (A := 25) (B := 37) (D := 100) 15228259200000
    [2309864832429, -780786631009, -32042461705120, 1131281341700, -47939535336000, 738966713268000, -598199283360000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece4Q14 {z : ℝ} (hl : (1 / 4) ≤ z) (hu : z ≤ (37 / 100)) :
    0 ≤ mQ z ((1 - z) / 3) (lowR z ((1 - z) / 3) (epsPoly z)) (bigK z 0) := by
  refine scaled_bernstein (A := 25) (B := 37) (D := 100) 15228259200000
    [5498128967331, -10349937537401, -58295088138230, 71623938946300, -8563910124000, 654879227016000, -591346566720000] (.split .leaf (.split (.split .leaf (.split .leaf .leaf)) .leaf))
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece4J15 {z : ℝ} (hl : (1 / 4) ≤ z) (hu : z ≤ (37 / 100)) :
    0 ≤ mJ z (q - z) (lowS z (447 / 1000) (epsPoly z)) := by
  refine scaled_bernstein (A := 25) (B := 37) (D := 100) 4851000
    [5025636, -21907625, 12883250, 51744000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mJ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece4P16 {z : ℝ} (hl : (1 / 4) ≤ z) (hu : z ≤ (37 / 100)) :
    0 ≤ mP z ((1 - z) / 3) (q - z) (lowS z (447 / 1000) (epsPoly z)) (c z / 2) := by
  refine scaled_bernstein (A := 25) (B := 37) (D := 100) 7614129600000
    [952888226598, -2145295395908, -19518243056315, 58281134547625, -3524221071000, -5749725366000, 3426358320000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece4Q17 {z : ℝ} (hl : (1 / 4) ≤ z) (hu : z ≤ (37 / 100)) :
    0 ≤ mQ z ((1 - z) / 3) (lowS z (447 / 1000) (epsPoly z)) (c z / 2) := by
  refine scaled_bernstein (A := 25) (B := 37) (D := 100) 7614129600000
    [2268142398522, -6487592322337, -30163923962560, 92282526722375, 14764495221000, -47793468492000, 6852716640000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece4P18 {z : ℝ} (hl : (1 / 4) ≤ z) (hu : z ≤ (37 / 100)) :
    0 ≤ mP z ((1 - z) / 3) (q - z) (lowS z (447 / 1000) (epsPoly z)) (bigK z 0) := by
  refine scaled_bernstein (A := 25) (B := 37) (D := 100) 7614129600000
    [952888226598, -69967035908, -14224038056315, -336303212375, -24983398671000, 369483356634000, -299099641680000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece4Q19 {z : ℝ} (hl : (1 / 4) ≤ z) (hu : z ≤ (37 / 100)) :
    0 ≤ mQ z ((1 - z) / 3) (lowS z (447 / 1000) (epsPoly z)) (bigK z 0) := by
  refine scaled_bernstein (A := 25) (B := 37) (D := 100) 7614129600000
    [2268142398522, -4412263962337, -24869718962560, 33665088962375, -6694682379000, 327439613508000, -295673283360000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece5J0 {z : ℝ} (hl : (37 / 100) ≤ z) (hu : z ≤ (49 / 120)) :
    0 ≤ mJ z (q - z) (lowR z ((1 - z) / 3) 0) := by
  refine scaled_bernstein (A := 222) (B := 245) (D := 600) 1617000
    [1060213, -5124175, 8453700] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mJ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece5P1 {z : ℝ} (hl : (37 / 100) ≤ z) (hu : z ≤ (49 / 120)) :
    0 ≤ mP z ((1 - z) / 3) (q - z) (lowR z ((1 - z) / 3) 0) (c z / 2) := by
  refine scaled_bernstein (A := 222) (B := 245) (D := 600) 103593600000
    [8204988407, -19225698247, -197282322860, 664813266700, -320191128000, 248667804000, 46617120000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece5Q2 {z : ℝ} (hl : (37 / 100) ≤ z) (hu : z ≤ (49 / 120)) :
    0 ≤ mQ z ((1 - z) / 3) (lowR z ((1 - z) / 3) 0) (c z / 2) := by
  refine scaled_bernstein (A := 222) (B := 245) (D := 600) 103593600000
    [19530183673, -64554209783, -247886921190, 950565421300, -447136452000, 127851768000, 93234240000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece5P3 {z : ℝ} (hl : (37 / 100) ≤ z) (hu : z ≤ (49 / 120)) :
    0 ≤ mP z ((1 - z) / 3) (q - z) (lowR z ((1 - z) / 3) 0) (bigK z (1 / 25)) := by
  refine scaled_bernstein (A := 222) (B := 245) (D := 600) 103593600000
    [8204988407, 9010061753, -138805487660, -85958304500, -645344152000, 5353879804000, -4069382880000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece5Q4 {z : ℝ} (hl : (37 / 100) ≤ z) (hu : z ≤ (49 / 120)) :
    0 ≤ mQ z ((1 - z) / 3) (lowR z ((1 - z) / 3) 0) (bigK z (1 / 25)) := by
  refine scaled_bernstein (A := 222) (B := 245) (D := 600) 103593600000
    [19530183673, -36318449783, -189410085990, 199793850100, -772289476000, 5233063768000, -4022765760000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece5J5 {z : ℝ} (hl : (37 / 100) ≤ z) (hu : z ≤ (49 / 120)) :
    0 ≤ mJ z (q - z) (lowS z (447 / 1000) 0) := by
  refine scaled_bernstein (A := 222) (B := 245) (D := 600) 539000
    [235004, -1348725, 3060450] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mJ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece5P6 {z : ℝ} (hl : (37 / 100) ≤ z) (hu : z ≤ (49 / 120)) :
    0 ≤ mP z ((1 - z) / 3) (q - z) (lowS z (447 / 1000) 0) (c z / 2) := by
  refine scaled_bernstein (A := 222) (B := 245) (D := 600) 51796800000
    [2728043934, -7433078514, -86415360095, 326270960675, -166991013000, 124333902000, 23308560000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece5Q7 {z : ℝ} (hl : (37 / 100) ≤ z) (hu : z ≤ (49 / 120)) :
    0 ≤ mQ z ((1 - z) / 3) (lowS z (447 / 1000) 0) (c z / 2) := by
  refine scaled_bernstein (A := 222) (B := 245) (D := 600) 51796800000
    [6493513026, -27088636821, -94842609530, 460678081325, -239981337000, 63925884000, 46617120000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece5P8 {z : ℝ} (hl : (37 / 100) ≤ z) (hu : z ≤ (49 / 120)) :
    0 ≤ mP z ((1 - z) / 3) (q - z) (lowS z (447 / 1000) 0) (bigK z (1 / 25)) := by
  refine scaled_bernstein (A := 222) (B := 245) (D := 600) 51796800000
    [2728043934, 6684801486, -57176942495, -49114824925, -329567525000, 2676939902000, -2034691440000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece5Q9 {z : ℝ} (hl : (37 / 100) ≤ z) (hu : z ≤ (49 / 120)) :
    0 ≤ mQ z ((1 - z) / 3) (lowS z (447 / 1000) 0) (bigK z (1 / 25)) := by
  refine scaled_bernstein (A := 222) (B := 245) (D := 600) 51796800000
    [6493513026, -12970756821, -65604191930, 85292295725, -402557849000, 2616531884000, -2011382880000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece5J10 {z : ℝ} (hl : (37 / 100) ≤ z) (hu : z ≤ (49 / 120)) :
    0 ≤ mJ z (q - z) (lowR z ((1 - z) / 3) (epsPoly z)) := by
  refine scaled_bernstein (A := 222) (B := 245) (D := 600) 4851000
    [6091239, -25141625, 10700300, 51744000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mJ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece5P11 {z : ℝ} (hl : (37 / 100) ≤ z) (hu : z ≤ (49 / 120)) :
    0 ≤ mP z ((1 - z) / 3) (q - z) (lowR z ((1 - z) / 3) (epsPoly z)) (c z / 2) := by
  refine scaled_bernstein (A := 222) (B := 245) (D := 600) 15228259200000
    [2309864832429, -4931443351009, -42630871705120, 118366156861700, -5021180136000, -11499450732000, 6852716640000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece5Q12 {z : ℝ} (hl : (37 / 100) ≤ z) (hu : z ≤ (49 / 120)) :
    0 ≤ mQ z ((1 - z) / 3) (lowR z ((1 - z) / 3) (epsPoly z)) (c z / 2) := by
  refine scaled_bernstein (A := 222) (B := 245) (D := 600) 15228259200000
    [5498128967331, -14500594257401, -68883498138230, 188858814466300, 34354445076000, -95586936984000, 13705433280000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece5P13 {z : ℝ} (hl : (37 / 100) ≤ z) (hu : z ≤ (49 / 120)) :
    0 ≤ mP z ((1 - z) / 3) (q - z) (lowR z ((1 - z) / 3) (epsPoly z)) (bigK z (1 / 25)) := by
  refine scaled_bernstein (A := 222) (B := 245) (D := 600) 15228259200000
    [2309864832429, -780786631009, -34034776930720, 8002735895300, -52818674664000, 738966713268000, -598199283360000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece5Q14 {z : ℝ} (hl : (37 / 100) ≤ z) (hu : z ≤ (49 / 120)) :
    0 ≤ mQ z ((1 - z) / 3) (lowR z ((1 - z) / 3) (epsPoly z)) (bigK z (1 / 25)) := by
  refine scaled_bernstein (A := 222) (B := 245) (D := 600) 15228259200000
    [5498128967331, -10349937537401, -60287403363830, 78495393499900, -13443049452000, 654879227016000, -591346566720000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece5J15 {z : ℝ} (hl : (37 / 100) ≤ z) (hu : z ≤ (49 / 120)) :
    0 ≤ mJ z (q - z) (lowS z (447 / 1000) (epsPoly z)) := by
  refine scaled_bernstein (A := 222) (B := 245) (D := 600) 4851000
    [5025636, -21907625, 12883250, 51744000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mJ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece5P16 {z : ℝ} (hl : (37 / 100) ≤ z) (hu : z ≤ (49 / 120)) :
    0 ≤ mP z ((1 - z) / 3) (q - z) (lowS z (447 / 1000) (epsPoly z)) (c z / 2) := by
  refine scaled_bernstein (A := 222) (B := 245) (D := 600) 7614129600000
    [952888226598, -2145295395908, -19518243056315, 58281134547625, -3524221071000, -5749725366000, 3426358320000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece5Q17 {z : ℝ} (hl : (37 / 100) ≤ z) (hu : z ≤ (49 / 120)) :
    0 ≤ mQ z ((1 - z) / 3) (lowS z (447 / 1000) (epsPoly z)) (c z / 2) := by
  refine scaled_bernstein (A := 222) (B := 245) (D := 600) 7614129600000
    [2268142398522, -6487592322337, -30163923962560, 92282526722375, 14764495221000, -47793468492000, 6852716640000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece5P18 {z : ℝ} (hl : (37 / 100) ≤ z) (hu : z ≤ (49 / 120)) :
    0 ≤ mP z ((1 - z) / 3) (q - z) (lowS z (447 / 1000) (epsPoly z)) (bigK z (1 / 25)) := by
  refine scaled_bernstein (A := 222) (B := 245) (D := 600) 7614129600000
    [952888226598, -69967035908, -15220195669115, 3099424064425, -27422968335000, 369483356634000, -299099641680000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mP, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

theorem piece5Q19 {z : ℝ} (hl : (37 / 100) ≤ z) (hu : z ≤ (49 / 120)) :
    0 ≤ mQ z ((1 - z) / 3) (lowS z (447 / 1000) (epsPoly z)) (bigK z (1 / 25)) := by
  refine scaled_bernstein (A := 222) (B := 245) (D := 600) 7614129600000
    [2268142398522, -4412263962337, -25865876575360, 37100816239175, -9134252043000, 327439613508000, -295673283360000] .leaf
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) hl hu ?_
  norm_num [eval1D, mQ, marginCost, lowR, lowS, bigK, epsPoly, rate, c, q]
  ring

end Arbor.Fund
end
end

section
noncomputable section
namespace Arbor.Fund
open BridgeLemmas

def Plan (z r0 m t j : ℝ) : Prop :=
  ∀ e u k : ℝ, (e = 0 ∨ e = epsPoly z) →
    (u = lowR z r0 e ∨ u = lowS z m e) →
    (k = c z / 2 ∨ k = bigK z j) →
    0 ≤ mP z r0 t u k ∧ 0 ≤ mQ z r0 u k ∧ 0 ≤ mJ z t u

theorem plan_margin {z : ℝ} (hz : 0 < z) (hzq : z ≤ q)
    (h : Plan z (rho0 z) (muStar z) (cut z) (if 37 / 100 < z then 1 / 25 else 0)) :
    Margin z := by
  obtain ⟨hp,hq,hj⟩ := h _ _ _ (eps_options z) (R_options z) (zk_options hz)
  exact margin_of_poly hz hzq hp hq hj

theorem rho0_left {z : ℝ} (hz : z ≤ 1 / 5) : rho0 z = 13 / 50 :=
  min_eq_left (le_min (by linarith) (by linarith))

theorem rho0_mid {z : ℝ} (hl : 1 / 5 ≤ z) (hu : z ≤ 1 / 4) : rho0 z = 3 / 10 - z / 5 := by
  unfold rho0
  rw [min_eq_left (by linarith : 3 / 10 - z / 5 ≤ (1 - z) / 3)]
  exact min_eq_right (by linarith)

theorem rho0_right {z : ℝ} (hl : 1 / 4 ≤ z) : rho0 z = (1 - z) / 3 := by
  unfold rho0
  rw [min_eq_right (by linarith : (1 - z) / 3 ≤ 3 / 10 - z / 5)]
  exact min_eq_right (by linarith)

theorem cut_left {z : ℝ} (hu : z ≤ 49 / 240) : cut z = q / 2 := by
  exact min_eq_left (by unfold q; linarith)

theorem cut_right {z : ℝ} (hl : 49 / 240 ≤ z) : cut z = q - z := by
  exact min_eq_right (by unfold q; linarith)

theorem plan0 {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ (1 / 10)) :
    Plan z (13 / 50) (43 / 100) (q / 2) 0 := by
  rintro e u k (rfl|rfl) (rfl|rfl) (rfl|rfl)
  · exact ⟨piece0P1 hl hu, piece0Q2 hl hu, piece0J0 hl hu⟩
  · exact ⟨piece0P3 hl hu, piece0Q4 hl hu, piece0J0 hl hu⟩
  · exact ⟨piece0P6 hl hu, piece0Q7 hl hu, piece0J5 hl hu⟩
  · exact ⟨piece0P8 hl hu, piece0Q9 hl hu, piece0J5 hl hu⟩
  · exact ⟨piece0P11 hl hu, piece0Q12 hl hu, piece0J10 hl hu⟩
  · exact ⟨piece0P13 hl hu, piece0Q14 hl hu, piece0J10 hl hu⟩
  · exact ⟨piece0P16 hl hu, piece0Q17 hl hu, piece0J15 hl hu⟩
  · exact ⟨piece0P18 hl hu, piece0Q19 hl hu, piece0J15 hl hu⟩

theorem plan1 {z : ℝ} (hl : (1 / 10) ≤ z) (hu : z ≤ (1 / 5)) :
    Plan z (13 / 50) (4409 / 10000) (q / 2) 0 := by
  rintro e u k (rfl|rfl) (rfl|rfl) (rfl|rfl)
  · exact ⟨piece1P1 hl hu, piece1Q2 hl hu, piece1J0 hl hu⟩
  · exact ⟨piece1P3 hl hu, piece1Q4 hl hu, piece1J0 hl hu⟩
  · exact ⟨piece1P6 hl hu, piece1Q7 hl hu, piece1J5 hl hu⟩
  · exact ⟨piece1P8 hl hu, piece1Q9 hl hu, piece1J5 hl hu⟩
  · exact ⟨piece1P11 hl hu, piece1Q12 hl hu, piece1J10 hl hu⟩
  · exact ⟨piece1P13 hl hu, piece1Q14 hl hu, piece1J10 hl hu⟩
  · exact ⟨piece1P16 hl hu, piece1Q17 hl hu, piece1J15 hl hu⟩
  · exact ⟨piece1P18 hl hu, piece1Q19 hl hu, piece1J15 hl hu⟩

theorem plan2 {z : ℝ} (hl : (1 / 5) ≤ z) (hu : z ≤ (49 / 240)) :
    Plan z (3 / 10 - z / 5) (447 / 1000) (q / 2) 0 := by
  rintro e u k (rfl|rfl) (rfl|rfl) (rfl|rfl)
  · exact ⟨piece2P1 hl hu, piece2Q2 hl hu, piece2J0 hl hu⟩
  · exact ⟨piece2P3 hl hu, piece2Q4 hl hu, piece2J0 hl hu⟩
  · exact ⟨piece2P6 hl hu, piece2Q7 hl hu, piece2J5 hl hu⟩
  · exact ⟨piece2P8 hl hu, piece2Q9 hl hu, piece2J5 hl hu⟩
  · exact ⟨piece2P11 hl hu, piece2Q12 hl hu, piece2J10 hl hu⟩
  · exact ⟨piece2P13 hl hu, piece2Q14 hl hu, piece2J10 hl hu⟩
  · exact ⟨piece2P16 hl hu, piece2Q17 hl hu, piece2J15 hl hu⟩
  · exact ⟨piece2P18 hl hu, piece2Q19 hl hu, piece2J15 hl hu⟩

theorem plan3 {z : ℝ} (hl : (49 / 240) ≤ z) (hu : z ≤ (1 / 4)) :
    Plan z (3 / 10 - z / 5) (447 / 1000) (q - z) 0 := by
  rintro e u k (rfl|rfl) (rfl|rfl) (rfl|rfl)
  · exact ⟨piece3P1 hl hu, piece3Q2 hl hu, piece3J0 hl hu⟩
  · exact ⟨piece3P3 hl hu, piece3Q4 hl hu, piece3J0 hl hu⟩
  · exact ⟨piece3P6 hl hu, piece3Q7 hl hu, piece3J5 hl hu⟩
  · exact ⟨piece3P8 hl hu, piece3Q9 hl hu, piece3J5 hl hu⟩
  · exact ⟨piece3P11 hl hu, piece3Q12 hl hu, piece3J10 hl hu⟩
  · exact ⟨piece3P13 hl hu, piece3Q14 hl hu, piece3J10 hl hu⟩
  · exact ⟨piece3P16 hl hu, piece3Q17 hl hu, piece3J15 hl hu⟩
  · exact ⟨piece3P18 hl hu, piece3Q19 hl hu, piece3J15 hl hu⟩

theorem plan4 {z : ℝ} (hl : (1 / 4) ≤ z) (hu : z ≤ (37 / 100)) :
    Plan z ((1 - z) / 3) (447 / 1000) (q - z) 0 := by
  rintro e u k (rfl|rfl) (rfl|rfl) (rfl|rfl)
  · exact ⟨piece4P1 hl hu, piece4Q2 hl hu, piece4J0 hl hu⟩
  · exact ⟨piece4P3 hl hu, piece4Q4 hl hu, piece4J0 hl hu⟩
  · exact ⟨piece4P6 hl hu, piece4Q7 hl hu, piece4J5 hl hu⟩
  · exact ⟨piece4P8 hl hu, piece4Q9 hl hu, piece4J5 hl hu⟩
  · exact ⟨piece4P11 hl hu, piece4Q12 hl hu, piece4J10 hl hu⟩
  · exact ⟨piece4P13 hl hu, piece4Q14 hl hu, piece4J10 hl hu⟩
  · exact ⟨piece4P16 hl hu, piece4Q17 hl hu, piece4J15 hl hu⟩
  · exact ⟨piece4P18 hl hu, piece4Q19 hl hu, piece4J15 hl hu⟩

theorem plan5 {z : ℝ} (hl : (37 / 100) ≤ z) (hu : z ≤ (49 / 120)) :
    Plan z ((1 - z) / 3) (447 / 1000) (q - z) (1 / 25) := by
  rintro e u k (rfl|rfl) (rfl|rfl) (rfl|rfl)
  · exact ⟨piece5P1 hl hu, piece5Q2 hl hu, piece5J0 hl hu⟩
  · exact ⟨piece5P3 hl hu, piece5Q4 hl hu, piece5J0 hl hu⟩
  · exact ⟨piece5P6 hl hu, piece5Q7 hl hu, piece5J5 hl hu⟩
  · exact ⟨piece5P8 hl hu, piece5Q9 hl hu, piece5J5 hl hu⟩
  · exact ⟨piece5P11 hl hu, piece5Q12 hl hu, piece5J10 hl hu⟩
  · exact ⟨piece5P13 hl hu, piece5Q14 hl hu, piece5J10 hl hu⟩
  · exact ⟨piece5P16 hl hu, piece5Q17 hl hu, piece5J15 hl hu⟩
  · exact ⟨piece5P18 hl hu, piece5Q19 hl hu, piece5J15 hl hu⟩

theorem budget_margin {z : ℝ} (hz : 0 < z) (hzq : z ≤ q) : Margin z := by
  apply plan_margin hz hzq
  unfold muStar
  split_ifs with h1 h2 h3
  all_goals try (exfalso; linarith)
  all_goals first
    | (rw [rho0_right (by linarith : 1/4 ≤ z), cut_right (by linarith : 49/240 ≤ z)]
       exact plan5 (by linarith) hzq)
    | (rw [rho0_left (by linarith : z ≤ 1/5), cut_left (by linarith : z ≤ 49/240)]
       first | exact plan0 hz.le (by linarith) | exact plan1 (by linarith) (by linarith))
    | (rcases le_total z (49/240) with hc|hc
       · rw [rho0_mid (by linarith : 1/5 ≤ z) (by linarith : z ≤ 1/4), cut_left hc]
         exact plan2 (by linarith) hc
       · rcases le_total z (1/4) with hr|hr
         · rw [rho0_mid (by linarith : 1/5 ≤ z) hr, cut_right hc]
           exact plan3 hc hr
         · rw [rho0_right hr, cut_right hc]
           exact plan4 hr (by linarith))

end Arbor.Fund
end
end

section
noncomputable section
namespace Arbor.Fund
open BridgeLemmas

theorem Range.left {b d : ℝ} (h : Range b d) : 0 ≤ b := by
  rcases h with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;> norm_num

theorem Range.X_pos {b d : ℝ} (h : Range b d) : 0 ≤ b + q * d := by
  rcases h with ⟨rfl,h1,_⟩ | ⟨rfl,h1,_⟩ <;> unfold q <;> linarith

theorem Range.x_pos {z b d : ℝ} (h : Range b d) (hz : 0 ≤ z) (hzq : z ≤ q) :
    0 ≤ b + z * d := by
  rcases h with ⟨rfl,h1,_⟩ | ⟨rfl,h1,_⟩
  · positivity
  · unfold q at hzq
    nlinarith only [mul_le_mul_of_nonneg_left h1 hz, hzq]

theorem cut_nonneg {z : ℝ} (hu : z ≤ q) : 0 ≤ cut z :=
  le_min (by norm_num [q]) (sub_nonneg.mpr hu)

theorem V_lower {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ q) : 2 ≤ V z := by
  have h0 := c_pos hz
  rw [V,le_div_iff₀ (sub_pos.mpr (lt_of_le_of_lt hu q_lt))]
  linarith only [hz, mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h0.le) hz]

theorem up_nonneg {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ q) : 0 ≤ up z := by
  have hl := mul_le_mul_of_nonneg_left (V_lower hz hu) (sub_nonneg.mpr hu)
  apply mul_nonneg hz
  have hc : cut z ≤ q-z := min_le_right _ _
  linarith only [hl, hc, hu]

theorem dn_nonneg {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ q) : 0 ≤ dn z :=
  mul_nonneg (mul_nonneg hz (sub_nonneg.mpr hu)) (by linarith only [V_lower hz hu])

theorem R_nonneg {z : ℝ} (hz : 0 < z) (hu : z ≤ q) : 0 ≤ R z := by
  have h := (budget_margin hz hu).2.2
  have hc := cut_nonneg hu
  have hx : 0 ≤ q-z := sub_nonneg.mpr hu
  have hq := q_pos
  have hn : 0 ≤ 3 / 2 * (z / q) * (cut z + 3 / 20 * (49 / 11) * (q-z)) := by positivity
  linarith only [h, hn]

theorem phi_nonneg {z b d : ℝ} (e : ℝ)
    (hz : 0 < z) (hu : z ≤ q) (hr : Range b d) : 0 ≤ phi z b d e := by
  have hv : 0 ≤ V z := le_trans (by norm_num) (V_lower hz.le hu)
  have hp := up_nonneg hz.le hu
  have hn := dn_nonneg hz.le hu
  have hR := R_nonneg hz hu
  have hX := hr.X_pos
  unfold phi
  positivity

theorem G_nonneg {z b : ℝ} (e : ℝ)
    (hz : 0 ≤ z) (hu : z ≤ q) (hb : 0 ≤ b) : 0 ≤ G z b e := by
  have he := eps_nonneg hu
  have hc := c_pos hz
  unfold G
  positivity

theorem sigma_lower {z b d : ℝ} (e j : ℝ)
    (hz : 0 < z) (hu : z ≤ q) (hr : Range b d) :
    rate * gamma z * demand d j ≤ sigma z b d e j :=
  le_add_of_nonneg_left (phi_nonneg e hz hu hr)

theorem sigma_nonneg {z b d : ℝ} (e : ℝ) {j : ℝ}
    (hz : 0 < z) (hu : z ≤ q) (hr : Range b d) (hj : 0 ≤ j) :
    0 ≤ sigma z b d e j := by
  apply le_trans _ (sigma_lower e j hz hu hr)
  have hr0 := rate_pos
  have hg := gamma_nonneg hz.le hu
  unfold demand
  positivity

theorem H_root_nonneg {ι : Type*} [Fintype ι] {z b d e j g ω res act : ℝ}
    (bi di ei ji : ι → ℝ) (hz : 0 < z) (hzq : z ≤ q)
    (hr : Range b d) (hri : ∀ i, Range (bi i) (di i))
    (hj : 0 ≤ j) (ha : 0 ≤ act)
    (hen : ω * g + res ≤ rate * ∑ i, demand (di i) (ji i)) :
    0 ≤ H z b d e j g ω res act (∑ i, sigma z (bi i) (di i) (ei i) (ji i)) := by
  have hg := gamma_nonneg hz.le hzq
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => sigma_lower (ei i) (ji i) hz hzq (hri i))
  rw [← Finset.mul_sum] at hs
  have h0 := mul_le_mul_of_nonneg_left hen hg
  have h1 := mul_nonneg (le_trans (by norm_num) (C_lower hz.le)) ha
  unfold H
  linarith only [h0, h1, hs, sigma_nonneg e hz hzq hr hj, G_nonneg e hz.le hzq hr.left]

end Arbor.Fund
end
end

section
noncomputable section
namespace Arbor.Fund

def kp (z : ℝ) : ℝ := 3 / 2 * (z / q) * cut z

def kn (z : ℝ) : ℝ := 9 / 40 * (z / q) * (49 / 11) * (q - z)

theorem kp_nonneg {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ q) : 0 ≤ kp z := by
  have hc := cut_nonneg hu
  have hq := q_pos
  unfold kp
  positivity

theorem kn_nonneg {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ q) : 0 ≤ kn z := by
  have hc : 0 ≤ q-z := sub_nonneg.mpr hu
  have hq := q_pos
  unfold kn
  positivity

theorem split_bound {z : ℝ} (hz : 0 < z) (hu : z ≤ q) :
    kp z + kn z ≤ 2 * R z := by
  unfold kp kn
  linarith only [(budget_margin hz hu).2.2]

theorem kp_upper {z : ℝ} (hz : 0 ≤ z) : kp z ≤ 3 / 4 * z := by
  have h : cut z ≤ q / 2 := min_le_left _ _
  have hx := mul_le_mul_of_nonneg_left h (div_nonneg hz q_pos.le)
  unfold kp
  norm_num [q] at hx ⊢
  linarith only [hx]

theorem kn_upper (z : ℝ) : kn z ≤ 21 / 50 * (1 / 2 - z) := by
  unfold kn q
  nlinarith only [sq_nonneg (z - 1043 / 3600)]

theorem up_simple {z : ℝ} (hz : 0 ≤ z) :
    (V z - 3 / 2) * z * (q-z) ≤ up z := by
  unfold up
  have h : cut z ≤ q-z := min_le_right _ _
  linarith only [mul_le_mul_of_nonneg_left h hz]

theorem dn_simple {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ q) :
    (V z - 3 / 2) * z * (q-z) ≤ dn z := by
  unfold dn
  linarith only [mul_nonneg hz (sub_nonneg.mpr hu)]

theorem loss_up {z b d : ℝ} (hz : 0 < z) (hu : z ≤ q) (hr : Range b d) :
    V z * z * (q - z) * d ≤ up z * max 0 d + dn z * max 0 (-d) + kp z * (b + q * d) := by
  have hV : 0 ≤ V z := le_trans (by norm_num) (V_lower hz.le hu)
  have hp := up_nonneg hz.le hu
  have hn := dn_nonneg hz.le hu
  have hk := kp_nonneg hz.le hu
  have hx := hr.X_pos
  have hqz := sub_nonneg.mpr hu
  rcases le_total d 0 with h|h
  · have : V z * z * (q - z) * d ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    exact this.trans (by positivity)
  · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), mul_zero, add_zero]
    have hh := mul_nonneg hk hr.left
    have hl : up z + kp z * q = V z * z * (q - z) := by
      unfold up kp
      have hq := q_pos
      field_simp
      ring
    rw [← hl]
    linarith only [hh]

theorem loss_dn {z b d : ℝ} (hz : 0 < z) (hu : z ≤ q) (hr : Range b d) :
    V z * z * (q - z) * (-d) ≤ up z * max 0 d + dn z * max 0 (-d) + kn z * (b + q * d) := by
  have hV : 0 ≤ V z := le_trans (by norm_num) (V_lower hz.le hu)
  have hp := up_nonneg hz.le hu
  have hn := dn_nonneg hz.le hu
  have hk := kn_nonneg hz.le hu
  have hx := hr.X_pos
  have hqz := sub_nonneg.mpr hu
  rcases hr with ⟨rfl,h,_⟩|⟨rfl,h0,h⟩
  · have : V z * z * (q - z) * (-d) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr h)
    exact this.trans (by positivity)
  · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), mul_zero, zero_add]
    have hX : -(11 / 49) * q * d ≤ 1 + q * d := by
      unfold q
      linarith only [h0]
    have hh := mul_le_mul_of_nonneg_left hX hk
    have hl : dn z + kn z * (11 / 49) * q = V z * z * (q - z) := by
      unfold dn kn
      have hq := q_pos
      field_simp
      ring
    rw [← hl]
    linarith only [hh]

theorem pass_sharp {z b d u D : ℝ} (e : ℝ)
    (hz : 0 < z) (hu : z ≤ q) (hr : Range b d) (hs : u = 1 ∨ u = -1)
    (hlo : kn z - R z ≤ D) (hhi : D ≤ R z - kp z) :
    V z * z * (u * ((z - q) * d + e)) ≤ phi z b d e + D * (u * (b + q * d)) := by
  have hV : 0 ≤ V z := le_trans (by norm_num) (V_lower hz.le hu)
  have hvz := mul_nonneg hV hz.le
  unfold phi
  rcases hs with rfl|rfl
  · linarith only [loss_dn hz hu hr, mul_le_mul_of_nonneg_right hlo hr.X_pos,
      mul_le_mul_of_nonneg_left (le_abs_self e) hvz]
  · linarith only [loss_up hz hu hr, mul_le_mul_of_nonneg_right hhi hr.X_pos,
      mul_le_mul_of_nonneg_left (neg_le_abs e) hvz]

theorem pass_soft {z b d u : ℝ} (e : ℝ)
    (hz : 0 < z) (hu : z ≤ q) (hs : u = 1 ∨ u = -1) :
    (V z - 3 / 2) * z * |u * ((z - q) * d + e)| + R z * (b + q * d) ≤ phi z b d e := by
  have hV : 0 ≤ V z - 3 / 2 := by linarith only [V_lower hz.le hu]
  have hvz := mul_nonneg hV hz.le
  have ha := abs_add_le ((z-q)*d) e
  rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hu), neg_sub] at ha
  have hsu : |u| = 1 := by rcases hs with rfl|rfl <;> norm_num
  rw [abs_mul, hsu, one_mul]
  have he := mul_nonneg hz.le (abs_nonneg e)
  have hd : (V z - 3 / 2) * z * (q-z) * |d| ≤
      up z * max 0 d + dn z * max 0 (-d) := by
    rcases le_total d 0 with h|h
    · rw [abs_of_nonpos h,max_eq_left h,max_eq_right (neg_nonneg.mpr h),mul_zero,zero_add]
      exact mul_le_mul_of_nonneg_right (dn_simple hz.le hu) (neg_nonneg.mpr h)
    · rw [abs_of_nonneg h,max_eq_right h,max_eq_left (neg_nonpos.mpr h),mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_right (up_simple hz.le) h
  unfold phi
  linarith only [he,hd,mul_le_mul_of_nonneg_left ha hvz]

end Arbor.Fund
end
end

section
noncomputable section
namespace Arbor.Fund

open BridgeLemmas

theorem pass_dual {z b d : ℝ}
    (hz : 0 < z) (hu : z ≤ q) (hr : Range b d) :
    ∃ D : ℝ, kn z - R z ≤ D ∧ D ≤ R z - kp z ∧
      R z * |d| + 3 / 2 * ((r b - 1) * (b + z * d)) ≤ D * d := by
  have h := split_bound hz hu
  rcases hr with ⟨rfl,h0,_⟩|⟨rfl,h0,h1⟩
  · refine ⟨R z - kp z,by linarith only [h],le_rfl,?_⟩
    rw [abs_of_nonneg h0]
    unfold r
    linarith only [mul_le_mul_of_nonneg_right (kp_upper hz.le) h0]
  · refine ⟨kn z - R z,le_rfl,by linarith only [h],?_⟩
    rw [abs_of_nonpos h1]
    unfold r
    linarith only [h0,mul_le_mul_of_nonneg_right (kn_upper z) (neg_nonneg.mpr h1)]

theorem combine_pass {z b d e S : ℝ}
    (hz : 0 < z) (hu : z ≤ q) (hr : Range b d)
    (hsoft : (V z - 3 / 2) * |e| + R z * |d| ≤ S)
    (hsharp : ∀ D : ℝ, kn z - R z ≤ D → D ≤ R z - kp z →
      V z * (-e) + D * d ≤ S) :
    (V z - 3 / 2) * |e| + R z * |d| +
      3 / 2 * max 0 (r b * (b + z * d) - (b + z * d + e)) ≤ S := by
  rcases le_total (r b * (b + z * d) - (b + z * d + e)) 0 with hm|hm
  · rw [max_eq_left hm,mul_zero,add_zero]
    exact hsoft
  · have hb : r b ≤ 1 := by
      rcases hr with ⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> norm_num [r]
    have he : e ≤ 0 := by
      linarith only [hm,mul_le_mul_of_nonneg_right hb (hr.x_pos hz.le hu)]
    rw [max_eq_right hm,abs_of_nonpos he]
    obtain ⟨D,hl,hp,hd⟩ := pass_dual hz hu hr
    linarith only [hd,hsharp D hl hp]

theorem pay_tangent {z b d : ℝ}
    (hz : 0 < z) (hu : z ≤ q) (hr : Range b d) :
    -templ z (b + z * d) + T z * b + eps z * b +
      3 / 2 * rate * gamma z * |d| + up z * max 0 d + dn z * max 0 (-d) +
      R z * (b + q * d) ≤ R z * |d| := by
  obtain ⟨hp,hq,_⟩ := budget_margin hz hu
  have ha : R z + T z + eps z = rho0 z - 9 / 20 * z ^ 2 := by
    unfold R rho
    ring
  unfold templ
  rcases hr with ⟨rfl,hd,h1⟩|⟨rfl,h2,hd⟩
  · rw [abs_of_nonneg hd,max_eq_right hd,max_eq_left (neg_nonpos.mpr hd)]
    have hsq : d^2 ≤ d := by nlinarith only [hd,h1]
    linarith only [mul_le_mul_of_nonneg_right hp hd,
      mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ z^4)]
  · rw [abs_of_nonpos hd,max_eq_left hd,max_eq_right (neg_nonneg.mpr hd)]
    have hsq : d^2 ≤ -2*d := by nlinarith only [hd,h2]
    linarith only [ha,mul_le_mul_of_nonneg_right hq (neg_nonneg.mpr hd),
      mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ z^4)]

theorem node_linear {z b d e S : ℝ}
    (hz : 0 < z) (hu : z ≤ q) (hr : Range b d)
    (hsoft : (V z - 3 / 2) * |e| + R z * |d| ≤ S)
    (hsharp : ∀ D : ℝ, kn z - R z ≤ D → D ≤ R z - kp z →
      V z * (-e) + D * d ≤ S) :
    M z b (b + z * d) e + G z b e +
      3 / 2 * rate * gamma z * |d| + phi z b d e ≤ S := by
  have ht := pay_tangent hz hu hr
  have hl := combine_pass hz hu hr hsoft hsharp
  have hV : V z = 2 + 2 * c z * z + z * V z := by
    have hn := sub_pos.mpr (lt_of_le_of_lt hu q_lt)
    unfold V
    field_simp
    ring
  unfold M G phi
  linarith only [ht,hl,congrArg (fun a : ℝ => a * |e|) hV]

variable {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]

theorem grand_soft {z d e : ℝ}
    (bw dw ew u : ∀ i, κ i → ℝ)
    (hz : 0 < z) (hzq : z ≤ q)
    (hrw : ∀ i w, Range (bw i w) (dw i w))
    (hu : ∀ i w, u i w = 1 ∨ u i w = -1)
    (hd : d = -(∑ i, ∑ w, u i w * (bw i w + q * dw i w)))
    (he : e = -z * (∑ i, ∑ w, u i w * ((z - q) * dw i w + ew i w))) :
    (V z - 3 / 2) * |e| + R z * |d| ≤
      ∑ i, ∑ w, phi z (bw i w) (dw i w) (ew i w) := by
  have hV : 0 ≤ V z - 3 / 2 := by linarith only [V_lower hz.le hzq]
  have hR := R_nonneg hz hzq
  let Y (i : ι) (w : κ i) := u i w * ((z - q) * dw i w + ew i w)
  let X (i : ι) (w : κ i) := u i w * (bw i w + q * dw i w)
  have htot (a : ∀ i, κ i → ℝ) :
      |∑ i, ∑ w, a i w| ≤ ∑ i, ∑ w, |a i w| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
  rw [he,hd,abs_neg,abs_mul,abs_neg,abs_of_pos hz,← mul_assoc]
  apply le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (htot Y) (mul_nonneg hV hz.le))
    (mul_le_mul_of_nonneg_left (htot X) hR))
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun w _ => ?_
  have hcu : |u i w| = 1 := by rcases hu i w with h|h <;> rw [h] <;> norm_num
  have hX : |X i w| = bw i w + q * dw i w := by
    unfold X
    rw [abs_mul,hcu,one_mul,abs_of_nonneg (hrw i w).X_pos]
  rw [hX]
  exact pass_soft _ hz hzq (hu i w)

theorem grand_sharp {z d e D : ℝ}
    (bw dw ew u : ∀ i, κ i → ℝ)
    (hz : 0 < z) (hzq : z ≤ q)
    (hrw : ∀ i w, Range (bw i w) (dw i w))
    (hu : ∀ i w, u i w = 1 ∨ u i w = -1)
    (hd : d = -(∑ i, ∑ w, u i w * (bw i w + q * dw i w)))
    (he : e = -z * (∑ i, ∑ w, u i w * ((z - q) * dw i w + ew i w)))
    (hl : kn z - R z ≤ D) (hh : D ≤ R z - kp z) :
    V z * (-e) + D * d ≤ ∑ i, ∑ w, phi z (bw i w) (dw i w) (ew i w) := by
  rw [hd,he, neg_mul, neg_neg, mul_neg, ← mul_assoc]
  rw [← sub_eq_add_neg, sub_le_iff_le_add]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun w _ =>
    pass_sharp _ hz hzq (hrw i w) (hu i w) hl hh

end Arbor.Fund
end
end

section
noncomputable section
namespace Arbor.Fund

theorem pay_square {z b d e j F g χ ω res ps ds os : ℝ}
    (hz : 0 < z) (hzq : z ≤ q)
    (hej : e ^ 2 ≤ Jet.err z * j) (hFg : F ^ 2 ≤ Jet.err z * g)
    (hc : 0 ≤ χ) (ho : 0 ≤ ω)
    (hlin : M z b (b + z * d) e + G z b e +
      3 / 2 * rate * gamma z * |d| + phi z b d e ≤ ps)
    (hen : (χ + rate * q ^ 2) * j + os ≤ rate * ds + res) :
    M z b (b + z * d) e + G z b e + sigma z b d e j +
        K z * (χ * e ^ 2 + ω * F ^ 2) ≤
      ps + rate * gamma z * ds + gamma z * (ω * g + res) - gamma z * os := by
  have h1 := mul_le_mul_of_nonneg_left hen (gamma_nonneg hz.le hzq)
  have h2 : K z * (χ * e ^ 2 + ω * F ^ 2) ≤ gamma z * (χ * j + ω * g) := by
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hej hc) (mul_le_mul_of_nonneg_left hFg ho)) (K_pos hz.le).le)
    unfold gamma
    exact le_of_eq (by ring)
  unfold sigma demand
  linarith only [hlin, h1, h2]

theorem telescoping {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {z b d e j F g χ ω res act : ℝ}
    (bi di ei ji gi ωi resi acti : ι → ℝ)
    (bw dw ew jw u : ∀ i, κ i → ℝ)
    (hz : 0 < z) (hzq : z ≤ q)
    (hr : Range b d) (hrw : ∀ i w, Range (bw i w) (dw i w))
    (hu : ∀ i w, u i w = 1 ∨ u i w = -1)
    (hd : d = -(∑ i, ∑ w, u i w * (bw i w + q * dw i w)))
    (he : e = -z * (∑ i, ∑ w, u i w * ((z - q) * dw i w + ew i w)))
    (hej : e ^ 2 ≤ Jet.err z * j) (hFg : F ^ 2 ≤ Jet.err z * g)
    (hc : 0 ≤ χ) (ho : 0 ≤ ω)
    (hen : (χ + rate * q ^ 2) * j + (∑ i, (ωi i * gi i + resi i)) ≤
      rate * (∑ i, ∑ w, demand (dw i w) (jw i w)) + res) :
    H z b d e j g ω res act (∑ i, sigma z (bi i) (di i) (ei i) (ji i)) +
      (M z b (b + z * d) e + K z * (χ * e ^ 2 + ω * F ^ 2) +
        (∑ i, G z (bi i) (ei i)) + C z * ((∑ i, acti i) - act)) ≤
      ∑ i, H z (bi i) (di i) (ei i) (ji i) (gi i) (ωi i) (resi i) (acti i)
        (∑ w, sigma z (bw i w) (dw i w) (ew i w) (jw i w)) := by
  have hlin := node_linear hz hzq hr
    (grand_soft bw dw ew u hz hzq hrw hu hd he)
    (fun _ hl hh => grand_sharp bw dw ew u hz hzq hrw hu hd he hl hh)
  have h := pay_square hz hzq hej hFg hc ho hlin hen
  have hg : (∑ i, ∑ w, sigma z (bw i w) (dw i w) (ew i w) (jw i w)) =
      (∑ i, ∑ w, phi z (bw i w) (dw i w) (ew i w)) +
      rate * gamma z * (∑ i, ∑ w, demand (dw i w) (jw i w)) := by
    simp only [sigma,Finset.mul_sum,Finset.sum_add_distrib]
  rw [← hg] at h
  unfold H
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib, ← Finset.mul_sum] at h ⊢
  linarith only [h]

end Arbor.Fund
end
end

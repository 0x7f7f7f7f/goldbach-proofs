import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Potential
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Book

section
noncomputable section
namespace Arbor.LowRow

open Fund BridgeLemmas

def m (θ : ℝ) : ℝ := 39 / 500 * θ

def d (z θ : ℝ) : ℝ := 1 / 24 + (11.56 * m θ + 0.45) * z

def b (θ : ℝ) : ℝ := 10.2 * m θ

def lin (z θ X : ℝ) : ℝ := 6.8 * m θ + b θ * z * X

def delta (η : ℝ) : ℝ := 0.007 - 0.177 * η

def nu (η : ℝ) : ℝ := 1 / 2 + 1.15 * η

def cl (z η : ℝ) : ℝ := 1 / 6 + 2 / 3 * nu η * z

def corner (z θ η W X : ℝ) : ℝ :=
  z * d z θ * (W + X)^2 - z * lin z θ X * (W + X)
  + 2.25 * m θ * z^2 * X^2 + 3 * m θ * z * X
  - 0.225 * W + (delta η - 0.45 * z^2) * X

def ci (z θ : ℝ) : ℝ := m θ + 1 / 24 + 0.81 * m θ * z

def ji (θ η : ℝ) : ℝ := 0.08 * (1 - θ) + 0.055 * η

def charged (z : ℝ) : ℝ := max (0.055 : ℝ) (-0.032 + z / 3)

theorem m_range {θ : ℝ} (ht : 3 / 4 ≤ θ) (hu : θ ≤ 1) :
    0.0585 ≤ m θ ∧ m θ ≤ 0.078 := by
  unfold m
  constructor <;> linarith

theorem c_line {z : ℝ} (hz : 0 ≤ z) : 0.119 + z / 3 ≤ C z := by
  by_cases h : z < 1 / 5
  · linarith only [h, C_lower hz]
  · have hr : rho0 z ≤ (1-z)/3 := (min_le_right _ _).trans (min_le_right _ _)
    have he : muStar z = 447 / 1000 := by
      unfold muStar
      rw [ite_eq_right (by linarith : ¬ z < 1 / 10), ite_eq_right h]
    unfold C SLeaf
    linarith only [he, hr, T_lower z]

theorem charged_pay {z θ : ℝ} (hz : 0 ≤ z) (hq : z ≤ q) (ht : 3 / 4 ≤ θ) (hu : θ ≤ 1) :
    charged z + 0.004 + ci z θ + 0.08 * (1 - θ) ≤ C z := by
  have hm := (m_range ht hu).1
  have hci : ci z θ + 0.08 * (1 - θ) ≤ 0.146 := by
    have h := mul_le_mul_of_nonneg_left hq (by linarith only [hm] : 0 ≤ m θ)
    unfold ci m
    unfold m q at h
    linarith only [h, hu]
  unfold charged
  rcases max_choice (0.055 : ℝ) (-0.032 + z / 3) with e|e <;> rw [e]
  · linarith only [hci, C_lower hz]
  · linarith only [hci, c_line hz]

theorem quad_right {z a d t : ℝ} (hz : 0 ≤ z) (hq : z ≤ q) (ha : 0 ≤ a)
    (h0 : 0 ≤ t) (he : a * q^2 + d * q ≤ t) :
    a * z^2 + d * z ≤ t := by
  have h := mul_nonneg ha (sub_nonneg.mpr hq)
  have h1 := mul_le_mul_of_nonneg_left he hz
  have h2 := mul_nonneg h0 (sub_nonneg.mpr hq)
  have h3 := mul_nonneg (mul_nonneg h hz) q_pos.le
  unfold q at h1 h2 h3
  linarith only [h1, h2, h3]

theorem bc_bound {a b d z W X η : ℝ}
    (hw : 0 ≤ W) (hw' : W ≤ 1) (hx : 0 ≤ X) (hx' : X ≤ 1)
    (hs : 0 ≤ η) (hs' : η ≤ 1)
    (ha : a ≤ 0) (hb : b ≤ delta η)
    (hd : a + b + d + 0.055 * η ≤ -0.032 + z / 3) :
    a * W + b * X + d * W * X + 0.055 * η ≤ charged z := by
  have h0 : 0.055 ≤ charged z := le_max_left _ _
  have h1 : -0.032 + z / 3 ≤ charged z := le_max_right _ _
  have h00 : 0.055 * η ≤ charged z := by linarith
  have h10 : a + 0.055 * η ≤ charged z := by linarith
  have h01 : b + 0.055 * η ≤ charged z := by unfold delta at hb; linarith
  have h11 := hd.trans h1
  have u := sub_nonneg.mpr hw'
  have v := sub_nonneg.mpr hx'
  linarith only [mul_le_mul_of_nonneg_left h00 (mul_nonneg u v),
    mul_le_mul_of_nonneg_left h10 (mul_nonneg hw v),
    mul_le_mul_of_nonneg_left h01 (mul_nonneg u hx),
    mul_le_mul_of_nonneg_left h11 (mul_nonneg hw hx)]

theorem corner_bound {z θ η W X : ℝ} (hz : 0 ≤ z) (hq : z ≤ q)
    (ht : 3 / 4 ≤ θ) (hu : θ ≤ 1) (hs : 0 ≤ η) (hs' : η ≤ 1)
    (hw : 0 ≤ W) (hw' : W ≤ 1) (hx : 0 ≤ X) (hx' : X ≤ 1) :
    corner z θ η W X + 0.055 * η ≤ charged z := by
  obtain ⟨hm,hn⟩ := m_range ht hu
  let a := (1 / 24 - 6.8 * m θ) * z + (11.56 * m θ + 0.45) * z^2 - 0.225
  let l := (1 / 24 - 3.8 * m θ) * z + 3.61 * m θ * z^2 + delta η
  let k := z / 12 + (12.92 * m θ + 0.90) * z^2
  have ha : a ≤ 0 := by
    have h := quad_right (a := 11.56 * m θ + 0.45) (d := 1 / 24 - 6.8 * m θ)
      (t := 0.225) hz hq (by linarith) (by norm_num)
      (by unfold q; linarith only [hm, hn])
    unfold a
    linarith only [h]
  have hl : l ≤ delta η := by
    have h := quad_right (a := 3.61 * m θ) (d := 1 / 24 - 3.8 * m θ)
      (t := 0) hz hq (by linarith) le_rfl
      (by unfold q; linarith only [hm, hn])
    unfold l
    linarith only [h]
  have hd : a + l + k + 0.055 * η ≤ -0.032 + z / 3 := by
    have h := quad_right (a := 28.09 * m θ + 1.35) (d := -1 / 6 - 10.6 * m θ)
      (t := 0.186) hz hq (by linarith) (by norm_num)
      (by unfold q; linarith only [hm, hn])
    unfold a l k delta
    linarith only [h, hs]
  apply le_trans _ (bc_bound hw hw' hx hx' hs hs' ha hl hd)
  have hw2 := mul_nonneg hw (sub_nonneg.mpr hw')
  have hx2 := mul_nonneg hx (sub_nonneg.mpr hx')
  have hm' : 0 ≤ m θ := by linarith only [hm]
  have h1 := mul_nonneg (show 0 ≤ z * (1 / 24 + (11.56 * m θ + 0.45) * z) by
    positivity) hw2
  have h2 := mul_nonneg (show 0 ≤ z * (1 / 24 + (3.61 * m θ + 0.45) * z) by
    positivity) hx2
  unfold a l k corner d lin b
  linarith only [h1, h2]

theorem corner_pay {z θ η W X : ℝ} (hz : 0 ≤ z) (hq : z ≤ q)
    (ht : 3 / 4 ≤ θ) (hu : θ ≤ 1) (hs : 0 ≤ η) (hs' : η ≤ 1)
    (hw : 0 ≤ W) (hw' : W ≤ 1) (hx : 0 ≤ X) (hx' : X ≤ 1) :
    corner z θ η W X + 0.004 + ci z θ + ji θ η ≤ C z := by
  unfold ji
  linarith only [charged_pay hz hq ht hu,corner_bound hz hq ht hu hs hs' hw hw' hx hx']

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow
open Fund BridgeLemmas

def Zabs (z : ℝ) : ℝ := 2 * c z * z

def lFee (z η X E : ℝ) : ℝ :=
  cl z η * (X+E)^2 - nu η * (X+E) + rho0 z * X - 0.45 * z^2 * X^2
    - K z * E^2 - (1/2 + Zabs z) * |E| - 1.5 * max 0 (-X/2-E)

def Admits (z η X E Y : ℝ) : Prop :=
  ∀ s : ℝ, -(1/2 + Zabs z) ≤ s + nu η - 2 * cl z η * X →
    s + nu η - 2 * cl z η * X ≤ nu η + 0.006 + Zabs z →
    Y - s * E ≤ (delta η - 0.45*z^2) * X + (cl z η - K z)*E^2

theorem cl_bounds {z η : ℝ} (hz : 0 ≤ z) (hq : z ≤ q) (hs : 0 ≤ η) (hs' : η ≤ 1) :
    1/6 ≤ cl z η ∧ cl z η ≤ 0.616 ∧ -0.106 ≤ nu η - 2 * cl z η := by
  have h : 0 ≤ nu η := by unfold nu; linarith
  have h1 := mul_le_mul_of_nonneg_left hq h
  unfold q nu at h1
  unfold cl
  refine ⟨by linarith only [mul_nonneg hz h], ?_, ?_⟩ <;> unfold nu <;>
    linarith only [hs, hs', h1]

theorem rho_upper (z : ℝ) : rho0 z ≤ (1-z)/3 :=
  (min_le_right _ _).trans (min_le_right _ _)

theorem rho_top (z : ℝ) : rho0 z ≤ 0.26 := by
  apply le_trans (min_le_left _ _)
  norm_num

theorem real_efee {N E X k a : ℝ} (hn : -a ≤ N) (hp : N ≤ a + k)
    (hk : 0 ≤ k) (hu : k ≤ 1.5) :
    -N*E - a*|E| - 1.5*max 0 (-X/2-E) ≤ k*(X/2) ∨
    -N*E - a*|E| - 1.5*max 0 (-X/2-E) ≤ 0 := by
  rcases le_total 0 E with he|he
  · right
    rw [abs_of_nonneg he]
    linarith only [mul_le_mul_of_nonneg_right hn he, le_max_left (0 : ℝ) (-X/2-E)]
  · left
    rw [abs_of_nonpos he]
    linarith only [mul_le_mul_of_nonpos_right hp he,
      mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (-X/2-E)) hk,
      mul_le_mul_of_nonneg_right hu (le_max_left (0 : ℝ) (-X/2-E))]

theorem cl_saved {z η X : ℝ} (hz : 0 ≤ z) (hq : z ≤ q)
    (hs : 0 ≤ η) (hs' : η ≤ 1) (_hx : 0 ≤ X) (hx' : X ≤ 1) :
    -nu η + rho0 z + (cl z η - 0.45*z^2)*X + (nu η - 0.5 + 0.006)/2 ≤
      delta η - 0.45*z^2 := by
  have h : 0 ≤ cl z η - 0.45*z^2 := by
    have hq2 := pow_le_pow_left₀ hz hq 2
    unfold q at hq2
    linarith only [(cl_bounds hz hq hs hs').1, hq2]
  have hh := mul_le_mul_of_nonneg_left hx' h
  have he : η * z ≤ η * (49 / 120) := mul_le_mul_of_nonneg_left hq hs
  unfold cl nu at hh ⊢
  unfold delta
  linarith only [hh, he, hs, rho_upper z]

theorem admits_even {z η X E : ℝ} (hz : 0 ≤ z) (hq : z ≤ q)
    (hs : 0 ≤ η) (hs' : η ≤ 1) (hx : 0 ≤ X) (hx' : X ≤ 1) :
    Admits z η X E (lFee z η X E) := by
  intro s hn hp
  have hk : 0 ≤ nu η - 0.5 + 0.006 := by unfold nu; linarith
  have hu : nu η - 0.5 + 0.006 ≤ 1.5 := by unfold nu; linarith
  have hh := real_efee (E := E) (X := X) hn (by linarith only [hp]) hk hu
  have h1 := mul_le_mul_of_nonneg_right (cl_saved hz hq hs hs' hx hx') hx
  unfold lFee
  rcases hh with h|h
  · linarith only [h, h1]
  · linarith only [h, h1, mul_nonneg hk hx]

theorem admits_leaf (z : ℝ) : Admits z 0 1 0 (muStar z - 0.45*z^2 - 0.44098) := by
  intro s _ _
  have h : muStar z ≤ 0.447 := by unfold muStar; split_ifs <;> norm_num
  unfold delta
  linarith only [h]

theorem real_quadratic {z θ η : ℝ} (hz : 0 < z) (hq : z ≤ q)
    (ht : 3 / 4 ≤ θ) (hu : θ ≤ 1) (hs : 0 ≤ η) (hs' : η ≤ 1)
    (E U : ℝ) :
    0.103*(E+U)^2 - b θ*z^2*(E+U)*E +
        (2.25*m θ*z^2 + cl z η - K z)*E^2 - 0.28*U^2 ≤ -0.12*U^2 := by
  obtain ⟨hm,hn⟩ := m_range ht hu
  have h0 : 0 ≤ m θ := by linarith only [hm]
  have hU := (cl_bounds hz.le hq hs hs').2.1
  have hq2 := pow_le_pow_left₀ hz.le hq 2
  have hb : b θ * z^2 ≤ 0.133 := by
    unfold b
    have h := mul_le_mul hn hq2 (sq_nonneg z) (by norm_num)
    unfold q at h
    linarith only [h]
  have hhi : 0.206 - b θ*z^2 ≤ 0.206 := by
    unfold b
    linarith only [mul_nonneg h0 (sq_nonneg z)]
  have hlo : 0 ≤ 0.206 - b θ*z^2 := by linarith only [hb]
  have hdet : (0.206 - b θ*z^2)*E*U ≤ 0.21*E^2 + 0.057*U^2 := by
    rcases le_total (E*U) 0 with he|he
    · linarith only [mul_nonpos_of_nonneg_of_nonpos hlo he,sq_nonneg E,sq_nonneg U]
    · linarith only [mul_le_mul_of_nonneg_right hhi he,
        sq_nonneg (E + (-0.5:ℝ)*U),sq_nonneg E,sq_nonneg U]
  have h2 : 2.25*m θ*z^2 ≤ b θ*z^2 := by
    unfold b
    linarith only [mul_nonneg h0 (sq_nonneg z)]
  have h3 : 2.25*m θ*z^2 + cl z η - K z - b θ*z^2 ≤ -0.313 := by
    linarith only [hU, K_lower hz, h2]
  linarith only [hdet,mul_le_mul_of_nonneg_right h3 (sq_nonneg E)]

def affineE (z θ W X Z : ℝ) : ℝ :=
  Z + b θ*z^2*(W+X) - 4.5*m θ*z^2*X - 3*m θ*z

theorem eBounds {z θ η W X Z : ℝ} (hz : 0 ≤ z) (hq : z ≤ q)
    (ht : 3 / 4 ≤ θ) (hu : θ ≤ 1) (hs : 0 ≤ η) (hs' : η ≤ 1)
    (hw : 0 ≤ W) (hw' : W ≤ 1) (hx : 0 ≤ X) (hx' : X ≤ 1)
    (hlo : -Zabs z-0.1*z ≤ Z) (hhi : Z ≤ z*lin z θ X+0.006) :
    -(1/2 + Zabs z) ≤ affineE z θ W X Z + nu η - 2 * cl z η * X ∧
    affineE z θ W X Z + nu η - 2 * cl z η * X ≤ nu η + 0.006 + Zabs z := by
  obtain ⟨hm,hn⟩ := m_range ht hu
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
      linarith only [hc, mul_le_mul hn hz3 hz2 (by norm_num)]
    unfold lin b at hhi
    unfold Zabs c
    linarith only [hhi,hmz, hz,
      mul_le_mul_of_nonneg_right hn hz2, hz2, mul_le_mul_of_nonneg_left hw' hk,
      mul_le_mul_of_nonneg_right ht1 hx]

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow
open Fund BridgeLemmas

def rK (z θ η : ℝ) : ℝ := cl z η * z + 2.25 * m θ * z^3

def ell (θ : ℝ) : ℝ := 2.7 * m θ

def uK (z θ η : ℝ) : ℝ := ell θ * z^2 + (1-η) * b θ * z^3

def Kid (z H x : ℝ) : Prop :=
  (0 ≤ H ∧ H ≤ q ∧ x = H * z / q) ∨
  (1-2*q ≤ H ∧ H ≤ 1 ∧ x = H+(1-H)*(1-z/q))

theorem kid_range {z H x : ℝ} (hk : Kid z H x) : 0 ≤ H ∧ H ≤ 1 := by
  rcases hk with ⟨h,h',_⟩|⟨h,h',_⟩
  · exact ⟨h,h'.trans q_lt.le⟩
  · unfold q at h
    exact ⟨by linarith,h'⟩

theorem rK_cap {z θ η : ℝ} (hz : 0 ≤ z) (ht : 3/4 ≤ θ) (hu : θ ≤ 1)
    (hs : 0 ≤ η) (hs' : η ≤ 1) :
    0 ≤ rK z θ η ∧ rK z θ η ≤ z/6 + 1.1*z^2 + 0.1755*z^3 := by
  obtain ⟨hm,hn⟩ := m_range ht hu
  have hm' : 0 ≤ m θ := by linarith
  have hn' : 0 ≤ nu η := by unfold nu; linarith only [hs]
  have hn1 : nu η ≤ 1.65 := by unfold nu; linarith only [hs']
  unfold rK cl
  constructor
  · positivity
  · linarith only [mul_le_mul_of_nonneg_right hn1 (sq_nonneg z),
      mul_le_mul_of_nonneg_right hn (pow_nonneg hz 3)]

theorem uK_cap {z θ η : ℝ} (hz : 0 ≤ z) (ht : 3/4 ≤ θ) (hu : θ ≤ 1)
    (hs' : η ≤ 1) :
    uK z θ η ≤ 0.2106*z^2 + (1-η) * 0.7956*z^3 := by
  have hn := (m_range ht hu).2
  unfold uK ell b
  linarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg z),
    mul_le_mul_of_nonneg_right hn (mul_nonneg (sub_nonneg.mpr hs') (pow_nonneg hz 3))]

theorem ru_sum {z θ η : ℝ} (hz : 0 ≤ z) (hq : z ≤ q)
    (ht : 3/4 ≤ θ) (hu : θ ≤ 1) (hs : 0 ≤ η) (hs' : η ≤ 1) :
    rK z θ η + uK z θ η ≤ 0.30 ∧ uK z θ η ≤ 0.09 := by
  have hn := (m_range ht hu).2
  have h := uK_cap hz ht hu hs'
  have hq' : z ≤ 49 / 120 := hq
  have hu2 := pow_le_pow_left₀ hz hq' 2
  have hu3 := pow_le_pow_left₀ hz hq' 3
  have hη := mul_nonneg (sub_nonneg.mpr hs') (sq_nonneg z)
  have hηq := mul_le_mul_of_nonneg_left hq' hη
  unfold rK cl nu
  constructor
  · linarith only [hηq,hη, h, hq',hu2,hu3,mul_le_mul_of_nonneg_right hn (pow_nonneg hz 3)]
  · linarith only [h,hu2,hu3,mul_nonneg hs (pow_nonneg hz 3)]

theorem zabs_top {z : ℝ} (hz : 0 ≤ z) (hq : z ≤ q) :
    (Zabs z - 0.30)*(1-z/q) ≤ 0.034 := by
  have h1 : 2*c z ≤ 1.423 := by unfold c; unfold q at hq; linarith
  have hq1 : 0 ≤ 1-z/q := sub_nonneg.mpr ((div_le_one q_pos).mpr hq)
  have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hz hq1)
  unfold Zabs q
  unfold q at h2
  linarith only [h2,sq_nonneg (z - (49/120 + 0.30/1.423)/2)]

theorem template_high {z θ η H : ℝ} (hz : 0 ≤ z) (hq : z ≤ q)
    (ht : 3/4 ≤ θ) (hu : θ ≤ 1) (hs : 0 ≤ η) (hs' : η ≤ 1)
    (h : 1-2*q ≤ H) (h' : H ≤ 1) :
    let x := H+(1-H)*(1-z/q)
    rK z θ η * H^2 + uK z θ η * H - 0.30*x + Zabs z * |x-H| ≤ 0 := by
  obtain ⟨h1,h2⟩ := ru_sum hz hq ht hu hs hs'
  have hv := sub_nonneg.mpr h'
  have hH : 0.034 ≤ 0.21 * H := by unfold q at h; linarith only [h]
  have hH0 : 0 ≤ H := by linarith only [hH]
  have hZ := sub_nonneg.mpr ((div_le_one q_pos).mpr hq)
  dsimp
  rw [abs_of_nonneg (by linarith only [mul_nonneg hv hZ] :
    0 ≤ H + (1-H)*(1-z/q) - H)]
  linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg H),
    mul_le_mul_of_nonneg_right h2 (mul_nonneg hH0 hv),
    mul_le_mul_of_nonneg_right hH hv,
    mul_le_mul_of_nonneg_right (zabs_top hz hq) hv]

theorem template_low {z θ η H : ℝ} (hz : 0 ≤ z) (hq : z ≤ q)
    (ht : 3/4 ≤ θ) (hu : θ ≤ 1) (hs : 0 ≤ η) (hs' : η ≤ 1)
    (h : 0 ≤ H) (h' : H ≤ q) :
    let x := H*z/q
    rK z θ η * H^2 + uK z θ η * H - 0.30*x + Zabs z * |x-H| ≤ 0 := by
  obtain ⟨h1,h2⟩ := rK_cap hz ht hu hs hs'
  have h3 := uK_cap hz ht hu hs'
  have h4 : rK z θ η * q + uK z θ η - 0.30*z/q +
      Zabs z * (1-z/q) ≤ z*(-0.333 + 2.52*z - 5.66*z^2) := by
    have h5 := mul_le_mul_of_nonneg_right h2 q_pos.le
    unfold Zabs c q
    unfold q at h5
    linarith only [h5,h3,hz,sq_nonneg z,pow_nonneg hz 3,mul_nonneg hs (pow_nonneg hz 3)]
  have h5 : -0.333 + 2.52*z - 5.66*z^2 ≤ 0 := by
    linarith only [sq_nonneg (z - 0.225),hz,sq_nonneg z]
  have hx : H*z/q - H ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ q_pos).mpr
    (mul_le_mul_of_nonneg_left hq h))
  dsimp
  rw [abs_of_nonpos hx]
  have h6 := h4.trans (mul_nonpos_of_nonneg_of_nonpos hz h5)
  have h7 := mul_le_mul_of_nonneg_left h6 h
  unfold q at h7 ⊢
  have h8 := mul_le_mul_of_nonneg_right h' (mul_nonneg h1 h)
  unfold q at h8
  linarith only [h7, h8]

theorem template_kid {z θ η H x : ℝ} (hz : 0 ≤ z) (hq : z ≤ q)
    (ht : 3/4 ≤ θ) (hu : θ ≤ 1) (hs : 0 ≤ η) (hs' : η ≤ 1)
    (hk : Kid z H x) :
    rK z θ η * H^2 + uK z θ η * H - 0.30*x + Zabs z * |x-H| ≤ 0 := by
  rcases hk with ⟨h,h',rfl⟩|⟨h,h',rfl⟩
  · exact template_low hz hq ht hu hs hs' h h'
  · exact template_high hz hq ht hu hs hs' h h'

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow
open Fund BridgeLemmas

def kPay (z θ η B H x Y : ℝ) : ℝ :=
  rK z θ η * Y^2 + (ell θ + b θ * |B|) * z^2 * |Y| - 0.30*x
    - Zabs z * |Y-x| - 5*K z*z^2*(Y-H)^2

def kShare (z θ η B H : ℝ) : ℝ :=
  0.010*B^2 + b θ * z^2 * H * |B| - (1-η)* b θ * z^3 * H

theorem kid_linear {z θ η H : ℝ} (hz : 0 ≤ z) (hq : z ≤ q)
    (ht : 3/4 ≤ θ) (hu : θ ≤ 1) (hs : 0 ≤ η) (hs' : η ≤ 1)
    (h : H ≤ 1) :
    2 * rK z θ η * H + ell θ * z^2 ≤ Zabs z := by
  obtain ⟨hr,hr'⟩ := rK_cap hz ht hu hs hs'
  have hq' : z ≤ 49 / 120 := hq
  unfold Zabs c ell
  linarith only [mul_le_mul_of_nonneg_left h hr,hr',
    mul_le_mul_of_nonneg_right (m_range ht hu).2 (sq_nonneg z),
    mul_le_mul_of_nonneg_right hq' (sq_nonneg z),sq_nonneg z]

theorem kid_square {z θ η : ℝ} (hz : 0 < z) (hq : z ≤ q)
    (ht : 3/4 ≤ θ) (hu : θ ≤ 1) (hs : 0 ≤ η) (hs' : η ≤ 1) :
    rK z θ η + 3.978^2 * z^4 ≤ 5*K z*z^2 := by
  have h0 := mul_le_mul_of_nonneg_right (K_c hz) (sq_nonneg z)
  rw [show c z / (2*z) * z^2 = c z*z/2 by field_simp] at h0
  have hq' : z ≤ 49 / 120 := hq
  have hqr := pow_le_pow_left₀ hz.le hq' 2
  unfold c at h0
  linarith only [h0,(rK_cap hz.le ht hu hs hs').2,hz,sq_nonneg z,
    mul_le_mul_of_nonneg_right hq' hz.le, mul_le_mul_of_nonneg_right hqr (sq_nonneg z),
    mul_le_mul_of_nonneg_right hq' (sq_nonneg z)]

theorem kid_young {z θ η : ℝ} (hz : 0 < z) (hq : z ≤ q)
    (ht : 3/4 ≤ θ) (hu : θ ≤ 1) (hs : 0 ≤ η) (hs' : η ≤ 1)
    (B w : ℝ) :
    b θ * |B| * z^2 * |w| + rK z θ η * w^2 ≤
      0.010 * B^2 + 5*K z*z^2*w^2 := by
  have hb : b θ ≤ 0.7956 := by unfold b; linarith only [(m_range ht hu).2]
  have h := sq_nonneg (0.1*|B| - 3.978*z^2*|w|)
  have he : |B|^2 = B^2 := sq_abs B
  have hw : |w|^2 = w^2 := sq_abs w
  have h1 := mul_le_mul_of_nonneg_right (kid_square hz hq ht hu hs hs') (sq_nonneg w)
  have h2 := mul_le_mul_of_nonneg_right hb
    (mul_nonneg (mul_nonneg (abs_nonneg B) (sq_nonneg z)) (abs_nonneg w))
  have h3 : z^4 * |w|^2 = z^4 * w^2 := by rw [hw]
  linarith only [h,he,h3,h1,h2]

theorem kid_expand {z θ η H : ℝ} (hz : 0 < z) (_hq : z ≤ q)
    (ht : 3/4 ≤ θ) (hu : θ ≤ 1) (hs : 0 ≤ η) (hs' : η ≤ 1)
    (h0 : 0 ≤ H) (B Y x : ℝ) :
    kPay z θ η B H x Y ≤
      rK z θ η * H^2 + (ell θ + b θ * |B|) * z^2 * H - 0.30 * x + Zabs z * |x-H|
      + (2*rK z θ η*H + ell θ*z^2-Zabs z)*|Y-H|
      + b θ*|B| *z^2*|Y-H| + (rK z θ η - 5*K z*z^2)*(Y-H)^2 := by
  have hr := (rK_cap hz.le ht hu hs hs').1
  have hm : 0 ≤ m θ := by linarith only [(m_range ht hu).1]
  have hb : 0 ≤ (ell θ + b θ * |B|) * z^2 := by unfold ell b; positivity
  have hz0 : 0 ≤ Zabs z := by unfold Zabs; have hc := c_pos hz.le; positivity
  have h1 : |Y| ≤ H + |Y-H| := by
    simpa only [show H+(Y-H) = Y by ring, abs_of_nonneg h0] using abs_add_le H (Y-H)
  have h2 := abs_sub_le Y x H
  unfold kPay
  linarith only [mul_le_mul_of_nonneg_left h2 hz0, mul_le_mul_of_nonneg_left h1 hb,
    mul_le_mul_of_nonneg_left (le_abs_self (Y-H)) (mul_nonneg hr h0)]

theorem kid_bound {z θ η H x : ℝ} (hz : 0 < z) (hq : z ≤ q)
    (ht : 3/4 ≤ θ) (hu : θ ≤ 1) (hs : 0 ≤ η) (hs' : η ≤ 1)
    (hk : Kid z H x) (B Y : ℝ) :
    kPay z θ η B H x Y ≤ kShare z θ η B H := by
  obtain ⟨h0,h1⟩ := kid_range hk
  have hc := kid_expand hz hq ht hu hs hs' h0 B Y x
  have hy := kid_young hz hq ht hu hs hs' B (Y-H)
  have hl := kid_linear hz.le hq ht hu hs hs' h1
  have hf := template_kid hz.le hq ht hu hs hs' hk
  unfold uK at hf
  unfold kShare
  linarith only [hc,hy,hf,mul_le_mul_of_nonneg_right hl (abs_nonneg (Y-H))]

theorem kid_leaf (z θ η B : ℝ) : 0 ≤ kShare z θ η B 0 := by
  unfold kShare
  simpa only [mul_zero,zero_mul,add_zero,sub_zero] using
    (show 0 ≤ (0.010:ℝ)*B^2 by positivity)

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow

open Fund GlobalTree BridgeLemmas

def childCost (z η H x Y : ℝ) :=
  cl z η * z * Y^2 - 0.30*x - Zabs z * |Y-x| - 5*K z*z^2*(Y-H)^2

inductive Input (z η X E T fee : ℝ) : Prop
  | leaf (he : η = 0) (hx : X = 1) (hE : E = 0) (hT : T = 0)
    (hfee : fee = muStar z - 0.45*z^2 - 0.44098)
  | kid (he : η = 0 ∨ η = 1) (H x Y : ℝ) (hk : Kid z H x)
    (hT : T = z*Y ∨ T = -(z*Y))
    (hfee : fee = lFee z η X E + childCost z η H x Y)

def auxQ (B ε T : ℝ) := 3.4*B + 0.9*ε - 1.5*T

def room (z x B W U R D : ℝ) :=
  C z + M z 0 x (B-x) + (2*K z-0.28)*(B-x)^2 + (20/9)*K z*(R+z*D)^2
    + 0.225*W + 0.28*U^2 + Zabs z*|U|

def uCost (z θ j tc R B ε T fee x ω : ℝ) :=
  (R^2/z + (B+ε)^2)/24 + tc*((1+R)^2+z*B^2) -
    2*m θ*ω*auxQ B ε T + 0.30*θ*x + j*R^2 + fee

def vCost (z θ j R B ε T fee x X E clip : ℝ) :=
  (R^2/z + (B+ε)^2)/24 + m θ * ((1+3.4*R+1.5*z*(X+E))^2 + z*(auxQ B ε T)^2)
    + 0.3292*θ*(clip+B^2/4) - θ*B + 0.30*θ*x + j*R^2 + fee

def UpperRow (θ tc : ℝ) : Prop :=
  ∀ {z η W X D x B E U ε T fee R j ω : ℝ},
    0 < z → z ≤ q → strongTiers θ j → 0 ≤ W → W ≤ 1 → 0 ≤ X → X ≤ 1 →
    0 ≤ D → D ≤ 2 → 0 ≤ x → x ≤ z → ε^2 = 1 →
    R = -z*(W+X+E+U) → Input z η X E T fee → -0.5 ≤ ω → ω ≤ 2.5 →
    uCost z θ j tc R B ε T fee x ω ≤ room z x B W U R D + 3*(1.286-θ^2/(4*tc))

def LowerRow (θ j : ℝ) : Prop :=
  ∀ {z η W X D x B E U ε T fee R : ℝ},
    0 < z → z ≤ q → 0 ≤ W → W ≤ 1 → 0 ≤ X → X ≤ 1 →
    0 ≤ D → D ≤ 2 → z*(D-1) ≤ q*X → 0 ≤ x → x ≤ z → ε^2 = 1 →
    R = -z*(W+X+E+U) → Input z η X E T fee →
    let clip := if R ≤ 0 then (R+z*D)^2/(4*z) else (1.2*R^2+0.017*R)/z
    vCost z θ j R B ε T fee x X E clip ≤ room z x B W U R D

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow
open Fund BridgeLemmas

def clipK (θ : ℝ) : ℝ := 0.3292 * θ

def resK (z : ℝ) : ℝ := 20 / 9 * K z * z^2

def Clip (z θ D t y : ℝ) : Prop :=
  (0 ≤ t ∧ y ≤ clipK θ * z / 4 * (D-t)^2) ∨
  (t ≤ 0 ∧ y ≤ clipK θ * (1.2 * z * t^2 - 0.017 * t))

def Split (z θ D W X E U y Z : ℝ) : Prop :=
  -Zabs z - 0.10 * z ≤ Z ∧ Z ≤ z * lin z θ X + 0.006 ∧
  let t := W + X + E + U
  z * d z θ * t^2 - z * lin z θ X * t + y - resK z * (D - t)^2 ≤
    z * d z θ * (W+X)^2 - z * lin z θ X * (W+X) - Z * (E+U) +
    0.103 * (E+U)^2

theorem dpos {z θ : ℝ} (hz : 0 ≤ z) (ht : 3 / 4 ≤ θ) :
    0 ≤ d z θ := by
  have h1 : 0 < θ := by linarith
  unfold d m
  positivity

theorem resK_min {z : ℝ} (hz : 0 < z) : (5 / 27 + 40 / 27 * z)*z ≤ resK z := by
  have h := mul_le_mul_of_nonneg_right (K_c hz) (sq_nonneg z)
  have e : c z / (2*z) * z^2 = c z*z/2 := by field_simp
  rw [e] at h
  unfold resK
  unfold c at h
  linarith only [h]

theorem clip_room {z θ : ℝ} (hz : 0 < z) (_ht : 3 / 4 ≤ θ) (hu : θ ≤ 1) :
    z * d z θ + clipK θ * z / 4 ≤ resK z ∧
    z * d z θ + clipK θ * z * 1.2 - resK z ≤ 0.252*z := by
  have h := mul_le_mul_of_nonneg_right hu hz.le
  have h1 := mul_le_mul_of_nonneg_right hu (sq_nonneg z)
  unfold d m clipK
  constructor <;> linarith only [h, h1, hz, sq_nonneg z, resK_min hz]

theorem lin_pre {z θ X D : ℝ} (hz : 0 < z) (hq : z ≤ q)
    (ht : 3 / 4 ≤ θ) (hu : θ ≤ 1) (hd : D ≤ 2) (hx : z * (D-1) ≤ q * X) :
    6.8 * m θ + b θ * z^2 / q - 4 * d z θ ≤ lin z θ X - 2*d z θ*D := by
  have hm := (m_range ht hu).1
  have hb : 0 ≤ b θ := by unfold b; linarith only [hm]
  have hd2 : b θ * z^2 ≤ 2 * d z θ * q := by
    have e : b θ * z ≤ 2 * d z θ := by
      unfold b d
      linarith only [mul_le_mul_of_nonneg_right hm hz.le,hz]
    linarith only [mul_le_mul_of_nonneg_right e hz.le,
      mul_le_mul_of_nonneg_left hq (dpos hz.le ht)]
  have h1 := mul_le_mul_of_nonneg_left hx (mul_nonneg hb hz.le)
  have h2 := mul_le_mul_of_nonneg_right hd2 (sub_nonneg.mpr hd)
  unfold lin
  unfold q at h1 h2 ⊢
  linarith only [h1,h2]

theorem lin_low {z θ X D : ℝ} (hz : 0 < z) (hq : z ≤ q)
    (ht : 3 / 4 ≤ θ) (hu : θ ≤ 1) (hd : D ≤ 2) (hx : z * (D-1) ≤ q * X) :
    -Zabs z - 0.10 * z ≤ z * (lin z θ X - 2*d z θ*D) := by
  obtain ⟨hm,hn⟩ := m_range ht hu
  have hm0 : 0 ≤ m θ := by linarith only [hm]
  have hs : 0 ≤ 25.84 * m θ + 1.8 - 8/3 := by linarith only [hm]
  have h1 := mul_nonneg hs (sub_nonneg.mpr hq)
  have h2 := mul_nonneg hm0 (sq_nonneg (z-q))
  have h := lin_pre hz hq ht hu hd hx
  have he : -2 * c z - 0.10 ≤ lin z θ X - 2*d z θ*D := by
    unfold d b at h
    unfold d c
    unfold q at h1 h2 h
    linarith only [h, h1, h2, hn]
  unfold Zabs
  linarith only [mul_le_mul_of_nonneg_left he hz.le]

theorem split_clip {z θ D W X E U y : ℝ} (hz : 0 < z) (hq : z ≤ q)
    (ht : 3 / 4 ≤ θ) (hu : θ ≤ 1) (hd : 0 ≤ D) (hd' : D ≤ 2)
    (hw : 0 ≤ W) (hx : 0 ≤ X) (hl : z * (D-1) ≤ q * X)
    (hc : Clip z θ D (W+X+E+U) y) :
    ∃ Z, Split z θ D W X E U y Z := by
  have hL := lin_low hz hq ht hu hd' hl
  have hD : 0 ≤ z * d z θ := mul_nonneg hz.le (dpos hz.le ht)
  have hQ := mul_nonneg hD (sq_nonneg (D-(W+X)))
  have hD' := mul_nonneg hD hd
  have hQ' : 0 ≤ W+X := add_nonneg hw hx
  obtain ⟨h1,h2⟩ := clip_room hz ht hu
  rcases hc with ⟨_,hc⟩|⟨hs,hc⟩
  · refine ⟨z * (lin z θ X - 2*d z θ*D), hL, by linarith only [hD'], ?_⟩
    dsimp
    linarith only [hc,hQ,
      mul_le_mul_of_nonneg_right h1 (sq_nonneg (D - (W+X+E+U))),sq_nonneg (E+U)]
  · have he : 0 ≤ 0.017 * clipK θ := by unfold clipK; linarith only [ht]
    refine ⟨z * lin z θ X + 0.017 * clipK θ, by linarith only [he,hL,hD'], ?_, ?_⟩
    · unfold clipK
      linarith only [hu]
    dsimp
    have hy : (W+X+E+U)^2 ≤ (E+U)^2 := by
      linarith only [mul_nonpos_of_nonneg_of_nonpos hQ' hs,sq_nonneg (W+X)]
    have hq1 : z ≤ 49/120 := hq
    have hK : 0 ≤ resK z := by unfold resK; have hk := K_pos hz.le; positivity
    have hg : (W+X+E+U)^2 ≤ (D - (W+X+E+U))^2 := by
      linarith only [sq_nonneg D,mul_nonpos_of_nonneg_of_nonpos hd hs]
    have hy' : 0.252 * z ≤ 0.103 := by linarith only [hq1]
    linarith only [hc,mul_nonneg hD (sq_nonneg (W+X)), mul_nonneg he hQ',mul_le_mul_of_nonneg_left hg hK,
      mul_le_mul_of_nonneg_right (h2.trans hy') (sq_nonneg (W+X+E+U)),hy]

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow
open Fund BridgeLemmas

def pi (z θ : ℝ) : ℝ :=
  1/24 + clipK θ / 4 + 11.56 * m θ * z + 0.010

def baseL (z θ : ℝ) : ℝ := 1/12 + 6.12*m θ*z

def li (z θ H : ℝ) : ℝ := baseL z θ + b θ * z^2 * H

def wedge (x B : ℝ) : ℝ := 0.5 * |B-x| + 1.5 * max 0 (x/2-B)

def bill (z θ x : ℝ) : ℝ :=
  (0.30 * θ + rho0 z)*x - 0.45*z^2*x^2

theorem pi_box {z θ : ℝ} (hz : 0 ≤ z) (hq : z ≤ q)
    (ht : 3/4 ≤ θ) (hu : θ ≤ 1) :
    0.45*z^2 ≤ pi z θ ∧ pi z θ ≤ 0.503 := by
  obtain ⟨hm,hn⟩ := m_range ht hu
  have hq' : z ≤ 49/120 := hq
  unfold pi clipK
  constructor
  · linarith only [ht, mul_le_mul_of_nonneg_right hm hz, hz, pow_le_pow_left₀ hz hq' 2]
  · linarith only [hu,mul_le_mul_of_nonneg_right hn hz,hq']

theorem baseL_box {z θ H : ℝ} (hz : 0 ≤ z) (hq : z ≤ q)
    (ht : 3/4 ≤ θ) (hu : θ ≤ 1) (hh : 0 ≤ H) (hh' : H ≤ 1) :
    0 ≤ li z θ H ∧ li z θ H ≤ 0.412 := by
  obtain ⟨hm,hn⟩ := m_range ht hu
  have hm' : 0 ≤ m θ := by linarith only [hm]
  have hq' : z ≤ 49/120 := hq
  unfold li baseL b
  constructor
  · positivity
  · linarith only [mul_le_mul_of_nonneg_right hn hz,hq',
      mul_le_mul_of_nonneg_left hh' (mul_nonneg hm' (sq_nonneg z)),
      mul_le_mul hn (pow_le_pow_left₀ hz hq' 2) (sq_nonneg z) (by norm_num)]

theorem slope_at_q {z θ : ℝ} (hz : 0 ≤ z) (hq : z ≤ q)
    (ht : 3/4 ≤ θ) (hu : θ ≤ 1) :
    (pi z θ - 0.45*z^2)*z + baseL z θ - 0.70*θ + (1-z)/3 ≤
      0.19*(1-θ) := by
  have hm := (m_range ht hu).1
  have hq' : z ≤ 49/120 := hq
  have he : 0 ≤ 1/24 + clipK θ/4 + 0.010 + 6.12*m θ - 1/3 := by
    unfold clipK
    linarith only [ht, hm]
  have hf : 0 ≤ 11.56*m θ*(q+z)-0.45*(q^2+q*z+z^2) := by
    unfold q
    linarith only [hm,hq',mul_le_mul_of_nonneg_right hm hz,hz,pow_le_pow_left₀ hz hq' 2]
  have h1 := mul_nonneg he (sub_nonneg.mpr hq)
  have h2 := mul_nonneg hf (sub_nonneg.mpr hq)
  unfold q at h1 h2
  unfold pi baseL
  unfold m clipK at h1 ⊢
  unfold m at h2
  linarith only [h1,h2,ht,hu]

theorem imag_x {z θ x : ℝ} (hz : 0 ≤ z) (hq : z ≤ q)
    (ht : 3/4 ≤ θ) (hu : θ ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ z) :
    (pi z θ * x + baseL z θ - θ) * x + bill z θ x ≤ 0.08*(1-θ) := by
  have h0 := (pi_box hz hq ht hu).1
  have h1 : (pi z θ - 0.45*z^2)*x + baseL z θ - 0.70*θ + rho0 z ≤
      0.19*(1-θ) := by
    linarith only [slope_at_q hz hq ht hu, rho_upper z,
      mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr h0)]
  have h2 := mul_le_mul_of_nonneg_right h1 hx
  have h3 := mul_le_mul_of_nonneg_left (hx'.trans hq) (sub_nonneg.mpr hu)
  unfold q at h3
  unfold bill
  linarith only [h2,h3,hu]

theorem imag_mid {z θ x : ℝ} (hz : 0 ≤ z) (hq : z ≤ q)
    (ht : 3/4 ≤ θ) (hu : θ ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ z) :
    (pi z θ * x + baseL z θ - θ) * (x/2) + bill z θ x - 0.25*x ≤ 0 := by
  have hq' : z ≤ 49/120 := hq
  have h1 : pi z θ / 2 - 0.45*z^2 ≤ 0.181 := by
    have hn := (m_range ht hu).2
    unfold pi clipK
    linarith only [mul_le_mul_of_nonneg_right hn hz,hu,hz,sq_nonneg z,
      sq_nonneg (z - 0.502)]
  have h2 : baseL z θ / 2 - 0.2*θ ≤ 1/24 + 0.18*z - 0.15 := by
    have h := mul_le_mul_of_nonneg_right hq' (sub_nonneg.mpr ht)
    unfold baseL m
    linarith only [h,hz,ht]
  have h3 : (pi z θ / 2 - 0.45*z^2)*x + baseL z θ/2 - 0.2*θ - 0.25 + rho0 z ≤ 0 := by
    linarith only [mul_le_mul_of_nonneg_right h1 hx,hx', h2, rho_upper z,hq']
  unfold bill
  linarith only [mul_nonpos_of_nonpos_of_nonneg h3 hx]

theorem diff_left {p l θ x B d : ℝ}
    (hp : 0 ≤ p) (hl : 0 ≤ l) (ht : θ ≤ 1)
    (hb : 0 ≤ B) (hb' : B ≤ x)
    (h1 : (p*x+l-θ)*x + d ≤ 0.08*(1-θ))
    (h2 : (p*x+l-θ)*(x/2) + d - 0.25*x ≤ 0) :
    p*B^2 + l*B - θ*B + d - wedge x B ≤ 0.08*(1-θ) := by
  have h := mul_le_mul_of_nonneg_left hb' (mul_nonneg hp hb)
  unfold wedge
  rw [abs_of_nonpos (sub_nonpos.mpr hb')]
  have h0 := le_max_left (0 : ℝ) (x/2-B)
  have he := le_max_right (0 : ℝ) (x/2-B)
  rcases le_total 0 (p*x+l-θ+0.5) with hc|hc
  · linarith only [h,h1,h0,mul_le_mul_of_nonneg_left hb' hc]
  · have hh := mul_nonneg hp (hb.trans hb')
    have hk : 0 ≤ p*x+l-θ+2 := by linarith
    linarith only [h,h2,ht,mul_nonneg hk h0,mul_le_mul_of_nonpos_left he hc]

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow
open Fund BridgeLemmas

def bCost (z θ η H x B K' : ℝ) : ℝ :=
  pi z θ * B^2 + li z θ H * |B| - θ * B + bill z θ x -
    K'*(B-x)^2 - wedge x B - (1-η) * b θ * z^3 * H

theorem surcharge {z θ η H : ℝ}
    (hz : 0 ≤ z) (hq : z ≤ q) (ht : 3/4 ≤ θ) (hu : θ ≤ 1)
    (hs : 0 ≤ η) (_hh : 0 ≤ H) (hh' : H ≤ 1) :
    η * b θ * z^3 * H ≤ 0.055 * η := by
  obtain ⟨hm,hn⟩ := m_range ht hu
  have hb : 0 ≤ m θ := by linarith only [hm]
  have hq' : z ≤ 49/120 := hq
  have h1 := mul_le_mul hn (pow_le_pow_left₀ hz hq' 3)
    (pow_nonneg hz 3) (by norm_num)
  have h2 := mul_le_mul_of_nonneg_left hh' (mul_nonneg hb (pow_nonneg hz 3))
  have h3 : b θ * z^3 * H ≤ 0.055 := by unfold b; linarith only [h1,h2]
  linarith only [mul_le_mul_of_nonneg_left h3 hs]

theorem imag_first {z θ η H x B K' : ℝ}
    (hz : 0 ≤ z) (hq : z ≤ q) (ht : 3/4 ≤ θ) (hu : θ ≤ 1)
    (hs : 0 ≤ η) (hh : 0 ≤ H) (hh' : H ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ z) (hK : 1.39 ≤ K')
    (hb : 0 ≤ B) (hb' : B ≤ x) :
    bCost z θ η H x B K' ≤ ji θ η := by
  have hp : 0 ≤ pi z θ := by
    linarith only [(pi_box hz hq ht hu).1,sq_nonneg z]
  have h0 : 0 ≤ m θ := by linarith only [(m_range ht hu).1]
  have hL : 0 ≤ baseL z θ := by unfold baseL; positivity
  have h := diff_left hp hL hu hb hb' (imag_x hz hq ht hu hx hx') (imag_mid hz hq ht hu hx hx')
  have h1 : 0 ≤ b θ*z^2*H := by unfold b; positivity
  have h2 := mul_le_mul_of_nonneg_left (hb'.trans hx') h1
  unfold bCost ji li
  rw [abs_of_nonneg hb]
  linarith only [h,h2,surcharge hz hq ht hu hs hh hh',
    mul_nonneg (show 0 ≤ K' by linarith only [hK]) (sq_nonneg (B-x))]

theorem imag_right {z θ η H x B K' : ℝ}
    (hz : 0 ≤ z) (hq : z ≤ q) (ht : 3/4 ≤ θ) (hu : θ ≤ 1)
    (hs : 0 ≤ η) (hh : 0 ≤ H) (hh' : H ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ z) (hK : 1.39 ≤ K') (hb : x ≤ B) :
    bCost z θ η H x B K' ≤ ji θ η := by
  have h := imag_first hz hq ht hu hs hh hh' hx hx' hK hx le_rfl
  have hP := (pi_box hz hq ht hu).2
  have hL := (baseL_box hz hq ht hu hh hh').2
  have hq' : x ≤ 49/120 := hx'.trans hq
  have h1 : 2*pi z θ*x + li z θ H - θ ≤ 0.5 := by
    linarith only [mul_le_mul_of_nonneg_right hP hx,hq',hL,ht]
  have h2 : pi z θ ≤ K' := hP.trans (by linarith only [hK])
  have hk : max (0 : ℝ) (x/2-x) = 0 := max_eq_left (by linarith only [hx])
  unfold bCost wedge at h ⊢
  rw [hk,abs_of_nonneg hx,sub_self,abs_zero] at h
  rw [abs_of_nonneg (hx.trans hb),abs_of_nonneg (sub_nonneg.mpr hb)]
  linarith only [h,mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg (B-x)),le_max_left (0 : ℝ) (x/2-B)]

theorem imag_neg {z θ η H x B K' : ℝ}
    (hz : 0 ≤ z) (hq : z ≤ q) (ht : 3/4 ≤ θ) (hu : θ ≤ 1)
    (hs : 0 ≤ η) (hh : 0 ≤ H) (hh' : H ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ z) (hK : 1.39 ≤ K') (hb : B ≤ 0) :
    bCost z θ η H x B K' ≤ ji θ η := by
  have h := imag_first hz hq ht hu hs hh hh' hx hx' hK le_rfl hx
  have hP := (pi_box hz hq ht hu).2
  have hL := (baseL_box hz hq ht hu hh hh').2
  have h1 : 0 ≤ 2 - li z θ H - θ := by linarith only [hL,hu]
  have h2 : pi z θ ≤ K' := hP.trans (by linarith only [hK])
  have h3 : 0 ≤ K' := by linarith only [hK]
  unfold bCost wedge at h ⊢
  rw [max_eq_right (by linarith only [hx] : 0 ≤ x/2-0),abs_zero,
    abs_of_nonpos (sub_nonpos.mpr hx)] at h
  rw [abs_of_nonpos hb,abs_of_nonpos (sub_nonpos.mpr (hb.trans hx))]
  linarith only [h,mul_nonpos_of_nonneg_of_nonpos h1 hb,
    mul_le_mul_of_nonneg_right h2 (sq_nonneg B),le_max_right (0 : ℝ) (x/2-B),
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h3 hx) hb]

theorem imag_all {z θ η H x K' : ℝ}
    (hz : 0 ≤ z) (hq : z ≤ q) (ht : 3/4 ≤ θ) (hu : θ ≤ 1)
    (hs : 0 ≤ η) (hh : 0 ≤ H) (hh' : H ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ z) (hK : 1.39 ≤ K') (B : ℝ) :
    bCost z θ η H x B K' ≤ ji θ η := by
  rcases le_total B 0 with h|h
  · exact imag_neg hz hq ht hu hs hh hh' hx hx' hK h
  rcases le_total B x with u|u
  · exact imag_first hz hq ht hu hs hh hh' hx hx' hK h u
  · exact imag_right hz hq ht hu hs hh hh' hx hx' hK u

def imag0 (z θ x B K' f : ℝ) : ℝ :=
  ci z θ + (1/24 + clipK θ/4 + 11.56*m θ*z)*B^2 + baseL z θ*|B|
    - θ*B + bill z θ x - K'*(B-x)^2 - wedge x B + f

theorem imag_bound {z θ η H x K' B f : ℝ}
    (hz : 0 ≤ z) (hq : z ≤ q) (ht : 3/4 ≤ θ) (hu : θ ≤ 1)
    (hs : 0 ≤ η) (hh : 0 ≤ H) (hh' : H ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ z) (hK : 1.39 ≤ K')
    (hf : f ≤ kShare z θ η B H) :
    imag0 z θ x B K' f ≤ ci z θ + ji θ η := by
  have h := imag_all hz hq ht hu hs hh hh' hx hx' hK B
  unfold bCost li pi at h
  unfold kShare at hf
  unfold imag0
  linarith only [h,hf]

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow
open Fund BridgeLemmas

def real0 (z θ W X D E U y Y : ℝ) : ℝ :=
  let t := W + X + E + U
  z * d z θ * t^2 - z * lin z θ (X+E) * t
    + 2.25 * m θ * z^2 * (X+E)^2 + 3 * m θ * z * (X+E)
    + y - resK z * (D - t)^2 - 0.225 * W - 0.28 * U^2 - Zabs z * |U| + Y

theorem real0_eq {z : ℝ} (_hz : 0 < z) (θ W X D E U y Y : ℝ) :
    let R := -z * (W + X + E + U)
    real0 z θ W X D E U y Y =
      R^2 / (24*z) + m θ*((1 + 3.4*R + 1.5*z*(X+E))^2-1) + 0.45*R^2
      + y - 20/9*K z*(R+z*D)^2 - 0.225 * W - 0.28 * U^2 - Zabs z * |U| + Y := by
  dsimp [real0,resK,d,lin,b]
  field_simp
  ring

theorem linear_abs {z θ X Z : ℝ} (hz : 0 ≤ z) (hq : z ≤ q)
    (ht : 3 / 4 ≤ θ) (hu : θ ≤ 1) (hx' : X ≤ 1)
    (hlo : -Zabs z-0.1*z ≤ Z) (hhi : Z ≤ z*lin z θ X+0.006) (U : ℝ) :
    -Z * U - Zabs z * |U| - 0.12 * U^2 ≤ 0.004 := by
  have hZ : -0.041 - Zabs z ≤ Z := by
    unfold q at hq
    linarith only [hlo,hq]
  have hP : Z ≤ 0.041 + Zabs z := by
    obtain ⟨hm,hn⟩ := m_range ht hu
    have hm0 : 0 ≤ m θ := by linarith only [hm]
    unfold lin b at hhi
    unfold Zabs c
    linarith only [hhi,
      mul_le_mul_of_nonneg_right hn hz,
      mul_le_mul_of_nonneg_left hx' (mul_nonneg hm0 (sq_nonneg z)),
      mul_le_mul_of_nonneg_right hn (sq_nonneg z),hz,sq_nonneg z,
      sq_nonneg (z-0.06)]
  rcases le_total 0 U with h|h
  · rw [abs_of_nonneg h]
    linarith only [mul_le_mul_of_nonneg_right hZ h, sq_nonneg (U-0.18),h,sq_nonneg U]
  · rw [abs_of_nonpos h]
    linarith only [mul_le_mul_of_nonpos_right hP h, sq_nonneg (U+0.18),h,sq_nonneg U]

theorem real_bound {z θ η D W X E U y Y : ℝ} (hz : 0 < z) (hq : z ≤ q)
    (ht : 3 / 4 ≤ θ) (hu : θ ≤ 1) (hs : 0 ≤ η) (hs' : η ≤ 1)
    (hd : 0 ≤ D) (hd' : D ≤ 2)
    (hw : 0 ≤ W) (hw' : W ≤ 1) (hx : 0 ≤ X) (hx' : X ≤ 1)
    (hl : z * (D-1) ≤ q * X)
    (hc : Clip z θ D (W+X+E+U) y) (ha : Admits z η X E Y) :
    real0 z θ W X D E U y Y ≤ corner z θ η W X + 0.004 := by
  obtain ⟨Z, hlo, hhi, he⟩ := split_clip hz hq ht hu hd hd' hw hx hl hc
  dsimp at he
  obtain ⟨hn,hp⟩ := eBounds hz.le hq ht hu hs hs' hw hw' hx hx' (by linarith only [hlo]) hhi
  have ha' := ha _ hn hp
  have hquad := real_quadratic hz hq ht hu hs hs' E U
  have hlin := linear_abs hz.le hq ht hu hx' (by linarith only [hlo]) hhi U
  unfold real0 corner
  unfold affineE at ha'
  unfold lin at he ⊢
  linarith only [he,ha',hquad,hlin]

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow
open Fund GlobalTree BridgeLemmas

theorem input_eta {z η X E T fee : ℝ} (h : Input z η X E T fee) :
    0 ≤ η ∧ η ≤ 1 := by
  cases h with
  | leaf he => rw [he]; norm_num
  | kid he => rcases he with h|h <;> rw [h] <;> norm_num

theorem input_parts {z θ η X E T fee : ℝ}
    (hz : 0 < z) (hq : z ≤ q) (ht : 3/4 ≤ θ) (hu : θ ≤ 1)
    (hx : 0 ≤ X) (hx' : X ≤ 1)
    (hi : Input z η X E T fee) (B : ℝ) :
    ∃ H C₀, 0 ≤ H ∧ H ≤ 1 ∧ Admits z η X E C₀ ∧
      fee - C₀ + m θ*z*(2.25*T^2 + 2.7*|T| + 10.2*|B| *|T|) ≤
        kShare z θ η B H := by
  obtain ⟨hs,hs'⟩ := input_eta hi
  cases hi with
  | leaf he hxl hE hT hf =>
    refine ⟨0,fee,le_rfl,zero_le_one,?_,?_⟩
    · rw [he,hxl,hE,hf]
      exact admits_leaf _
    · simpa only [sub_self,hT,abs_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow,mul_zero,add_zero] using kid_leaf z θ η B
  | kid he H x Y hk hT hf =>
    obtain ⟨h0,h1⟩ := kid_range hk
    refine ⟨H,lFee z η X E,h0,h1,admits_even hz.le hq hs hs' hx hx',?_⟩
    have hb := kid_bound hz hq ht hu hs hs' hk B Y
    have ha : |T| = z*|Y| := by
      rcases hT with h|h
      · rw [h, abs_mul,abs_of_pos hz]
      · rw [h, abs_neg,abs_mul,abs_of_pos hz]
    have h2 : T^2 = z^2*Y^2 := by
      rcases hT with h|h <;> rw [h] <;> ring
    rw [hf,h2,ha]
    unfold kPay rK ell b at hb
    unfold childCost
    linarith only [hb]

theorem signed_bounds {ε : ℝ} (he : ε^2 = 1) (B T : ℝ) :
    (B+ε)^2 ≤ B^2 + 2*|B| + 1 ∧
    auxQ B ε T ^ 2 ≤ 11.56*B^2 + 6.12*|B| + 0.81 +
      2.25*T^2 + 2.7*|T| + 10.2*|B| *|T| := by
  have hh : |ε| = 1 :=
    (sq_eq_sq₀ (abs_nonneg ε) (by norm_num : (0:ℝ) ≤ 1)).mp
      (by rw [sq_abs,he]; norm_num)
  have hb := le_abs_self (B*ε)
  rw [abs_mul, hh,mul_one] at hb
  have ht := neg_le_abs (B*T)
  rw [abs_mul] at ht
  have hε := neg_le_abs (ε*T)
  rw [abs_mul,hh,one_mul] at hε
  unfold auxQ
  constructor <;> linarith only [hb,ht,hε,he]

theorem cost_joint {z θ η D W X E U B T ε fee x clip : ℝ}
    (hz : 0 < z) (ht : 3/4 ≤ θ) (hu : θ ≤ 1) (he : ε^2 = 1)
    {H C₀ : ℝ}
    (hk : fee - C₀ + m θ*z*(2.25*T^2 + 2.7*|T| + 10.2*|B| *|T|) ≤
      kShare z θ η B H) :
    let R := -z*(W+X+E+U)
    vCost z θ (9/20) R B ε T fee x X E clip - room z x B W U R D ≤
      real0 z θ W X D E U (clipK θ*clip) C₀ +
      imag0 z θ x B (2*K z-0.28) (kShare z θ η B H) - C z := by
  have hm : 0 ≤ m θ := by linarith only [(m_range ht hu).1]
  obtain ⟨h1,h2⟩ := signed_bounds he B T
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hm hz.le)
  have hm0 : M z 0 x (B-x) = -templ z x + wedge x B := by
    rw [M_low,show x+(B-x)=B by ring]
    unfold wedge
    ring
  dsimp only
  rw [real0_eq hz]
  unfold vCost room imag0
  rw [hm0]
  unfold baseL ci wedge bill clipK templ
  rw [mul_comm (24:ℝ) z, ← div_div]
  linarith only [h1,h3,hk]

theorem v_mid {θ : ℝ} (ht : 3/4 ≤ θ) (hu : θ ≤ 1) : LowerRow θ (9/20) := by
  intro z η W X D x B E U ε T fee R hz hq hw hw' hx hx' hd hd' hl h0 h1 he hr hi clip
  obtain ⟨hs,hs'⟩ := input_eta hi
  obtain ⟨H,Y,hH,hH',hY,hf⟩ := input_parts hz hq ht hu hx hx' hi B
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
  have hk : 1.39 ≤ 2*K z-0.28 := by linarith only [K_lower hz]
  have h2 := imag_bound hz.le hq ht hu hs hH hH' h0 h1 hk
    (le_refl (kShare z θ η B H))
  have h3 := real_bound hz hq ht hu hs hs' hd hd' hw hw' hx hx' hl hclip hY
  have h4 := corner_pay hz.le hq ht hu hs hs' hw hw' hx hx'
  have h5 := cost_joint (W:=W) (X:=X) (E:=E) (U:=U) (D:=D) (x:=x) (clip:=clip)
    hz ht hu he hf
  rw [hr]
  linarith only [h2,h3,h4,h5]

end Arbor.LowRow
end
end

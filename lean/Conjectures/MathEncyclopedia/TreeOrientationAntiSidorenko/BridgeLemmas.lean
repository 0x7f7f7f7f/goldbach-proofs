import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.BernsteinCert
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.ScalarMasterCubicG
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Base

section
namespace BridgeLemmas

open BernsteinCert ScalarMasterCubicG

noncomputable def qLim : ℝ := 49 / 120

noncomputable def muStar (z : ℝ) : ℝ :=
  if z < 1 / 10 then 43 / 100
  else if z < 1 / 5 then 4409 / 10000
  else 447 / 1000

noncomputable def muStarPiece (idx : Fin 3) : ℝ :=
  match idx with
  | ⟨0, _⟩ => 43 / 100
  | ⟨1, _⟩ => 4409 / 10000
  | ⟨2, _⟩ => 447 / 1000

noncomputable def rho0 (z : ℝ) : ℝ :=
  min (13 / 50) (min (3 / 10 - z / 5) ((1 - z) / 3))

noncomputable def SLeaf (z : ℝ) : ℝ := muStar z - rho0 z

noncomputable def cWLeafE (z : ℝ) : ℝ := max 0 ((9 / 20) * z ^ 2 - 65 / 10000)

noncomputable def cWLeafU (β μ z : ℝ) : ℝ := min ((3 / 10) * β) (β - μ + (9 / 20) * z ^ 2)

theorem lamE_half_eq : (1 / 2 : ℝ) * (2 - Real.sqrt (5 / 4)) = 1 - Real.sqrt 5 / 4 := by
  have hsq : Real.sqrt (5 / 4) = Real.sqrt 5 / 2 := by
    have h4 : Real.sqrt 4 = 2 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5), h4]
  rw [hsq]; ring

theorem lamE_half_gt : (44098 / 100000 : ℝ) < 1 - Real.sqrt 5 / 4 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  nlinarith

theorem active_leafE_excess_beta_half_pieces {z : ℝ} (hz0 : 0 ≤ z) :
    (z ≤ 1 / 10 → cWLeafE z ≤ (1 - Real.sqrt 5 / 4) - 43 / 100 + (9 / 20) * z ^ 2) ∧
    (1 / 10 ≤ z → z ≤ 1 / 5 →
      cWLeafE z ≤ (1 - Real.sqrt 5 / 4) - 4409 / 10000 + (9 / 20) * z ^ 2) ∧
    (1 / 5 ≤ z → z ≤ qLim →
      cWLeafE z ≤ (1 - Real.sqrt 5 / 4) - 447 / 1000 + (9 / 20) * z ^ 2) := by
  have hlam := lamE_half_gt
  refine ⟨?_, ?_, ?_⟩
  · intro _; unfold cWLeafE; apply max_le <;> nlinarith
  · intro h1 _; unfold cWLeafE; apply max_le <;> nlinarith
  · intro h1 _; unfold cWLeafE; apply max_le <;> nlinarith

theorem active_leafE_excess_beta_half {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ qLim) :
    cWLeafE z ≤ (1 - Real.sqrt 5 / 4) - muStar z + (9 / 20) * z ^ 2 := by
  have hp := active_leafE_excess_beta_half_pieces hz0
  unfold muStar
  split_ifs with h1 h2
  · exact hp.1 (le_of_lt h1)
  · exact hp.2.1 (le_of_not_gt h1) (le_of_lt h2)
  · exact hp.2.2 (le_of_not_gt h2) hz1

theorem active_leafE_excess_tauE {z : ℝ} (_hz0 : 0 ≤ z) (_hz1 : z ≤ qLim) :
    (21 / 50 : ℝ) < (29 / 20) * (2 - Real.sqrt 5 / 2) - muStar z + (9 / 20) * z ^ 2 := by
  have hlam := lamE_half_gt
  have h2 : (88196 / 100000 : ℝ) < 2 - Real.sqrt 5 / 2 := by linarith
  unfold muStar
  split_ifs with h1 h2' <;> nlinarith

theorem active_leafE_excess_ge_3_4 {β z : ℝ} (hβ : 3 / 4 ≤ β) (_hz0 : 0 ≤ z) (_hz1 : z ≤ qLim) :
    (3 / 10) * β < β * (2 - Real.sqrt 5 / 2) - muStar z + (9 / 20) * z ^ 2 := by
  have hlam := lamE_half_gt
  have hcoef : (58196 / 100000 : ℝ) < (2 - Real.sqrt 5 / 2) - 3 / 10 := by linarith
  have hβ_term : (3 / 4) * (58196 / 100000 : ℝ) < β * ((2 - Real.sqrt 5 / 2) - 3 / 10) := by
    nlinarith
  unfold muStar
  split_ifs with h1 h2 <;> nlinarith

noncomputable def KFork (z : ℝ) : ℝ :=
  max (2 / 3 + 1 / (12 * z))
    (max (1 / 6 + (5 / 6) * z + (625 / 126) * z ^ 2)
      (9294 / 10000 + (39 / 10) * max 0 (z - 3171 / 10000)))

theorem K_fork_ge_grid_lb {z0 z z1 : ℝ} (hz0 : 0 ≤ z0) (hz : 0 < z) (hlo : z0 ≤ z) (hhi : z ≤ z1) :
    max (2 / 3 + 1 / (12 * z1))
      (max (1 / 6 + (5 / 6) * z0 + (625 / 126) * z0 ^ 2)
        (9294 / 10000 + (39 / 10) * max 0 (z0 - 3171 / 10000))) ≤ KFork z := by
  unfold KFork
  have h1 : 2 / 3 + 1 / (12 * z1) ≤ 2 / 3 + 1 / (12 * z) := by
    have hdiv : 1 / (12 * z1) ≤ 1 / (12 * z) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have h2 : 1 / 6 + (5 / 6) * z0 + (625 / 126) * z0 ^ 2 ≤
      1 / 6 + (5 / 6) * z + (625 / 126) * z ^ 2 := by nlinarith
  have h3 : 9294 / 10000 + (39 / 10) * max 0 (z0 - 3171 / 10000) ≤
      9294 / 10000 + (39 / 10) * max 0 (z - 3171 / 10000) := by
    have hm : max 0 (z0 - 3171 / 10000) ≤ max 0 (z - 3171 / 10000) :=
      max_le_max le_rfl (by linarith)
    linarith
  exact max_le_max h1 (max_le_max h2 h3)

theorem am_gm_shifted_pair (D_i D_j lam_i lam_j : ℝ) :
    (1 + D_i - lam_i) * (1 + D_j - lam_j) ≤
      (1 + (D_i + D_j) / 2 - (lam_i + lam_j) / 2) ^ 2 := by
  nlinarith [sq_nonneg ((D_i - lam_i) - (D_j - lam_j))]

theorem neg_child_caseA_le_chi1 {lam_l H : ℝ} (hlam : lam_l ≤ 0) (hH : H ≤ 1 - lam_l) :
    Real.exp lam_l * (1 + H - lam_l) ≤ chi1 H := by
  by_cases hH0 : H ≤ 0
  · rw [chi1_eq_neg hH0]
    have h1 : 1 + H - lam_l ≤ Real.exp (H - lam_l) := by
      have := Real.add_one_le_exp (H - lam_l); linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos lam_l))
    rw [← Real.exp_add] at hmul
    have hexp : lam_l + (H - lam_l) = H := by ring
    rwa [hexp] at hmul
  · have hH_ge0 : 0 ≤ H := le_of_not_ge hH0
    by_cases hH1 : H ≤ 1
    · rw [chi1_eq_mid hH_ge0 hH1]
      have h1 : 1 - lam_l ≤ Real.exp (-lam_l) := by
        have := Real.add_one_le_exp (-lam_l); linarith
      have hlin : 1 + H - lam_l ≤ (1 + H) * (1 - lam_l) := by nlinarith
      have h2 : 1 + H - lam_l ≤ (1 + H) * Real.exp (-lam_l) :=
        le_trans hlin (mul_le_mul_of_nonneg_left h1 (by linarith))
      have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos lam_l))
      have hR : Real.exp lam_l * ((1 + H) * Real.exp (-lam_l)) = 1 + H := by
        calc
          Real.exp lam_l * ((1 + H) * Real.exp (-lam_l))
              = (1 + H) * (Real.exp lam_l * Real.exp (-lam_l)) := by ring
          _ = (1 + H) * Real.exp (lam_l + -lam_l) := by rw [← Real.exp_add]
          _ = 1 + H := by simp
      rwa [hR] at hmul
    · have hH_ge1 : 1 ≤ H := le_of_not_ge hH1
      rw [chi1_eq_hi hH_ge1]
      set s := -lam_l - (H - 1)
      have hs0 : 0 ≤ s := by dsimp [s]; linarith
      have h1 : 1 + s ≤ Real.exp s := by have := Real.add_one_le_exp s; linarith
      have hlin : 1 + H - lam_l ≤ 2 * H * (1 + s) := by dsimp [s]; nlinarith
      have h2 : 1 + H - lam_l ≤ 2 * H * Real.exp s :=
        le_trans hlin (mul_le_mul_of_nonneg_left h1 (by linarith))
      have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos lam_l))
      have hR : Real.exp lam_l * (2 * H * Real.exp s) = 2 * H * Real.exp (1 - H) := by
        calc
          Real.exp lam_l * (2 * H * Real.exp s)
              = 2 * H * (Real.exp lam_l * Real.exp s) := by ring
          _ = 2 * H * Real.exp (lam_l + s) := by rw [← Real.exp_add]
          _ = 2 * H * Real.exp (1 - H) := by dsimp [s]; congr 2; ring
      rwa [hR] at hmul

theorem neg_child_caseB_eq_psiB (lam_l H : ℝ) :
    Real.exp ((3 / 4) * lam_l) * (1 + H - lam_l) = psiB H lam_l := rfl

inductive CubicGTier where
  | half : CubicGTier
  | threeFifths : CubicGTier
  | thirteenTwentieths : CubicGTier
  deriving DecidableEq, Repr

noncomputable def CubicGTier.beta : CubicGTier → ℝ
  | .half => 1 / 2
  | .threeFifths => 3 / 5
  | .thirteenTwentieths => 13 / 20

def CubicGTier.AllowsNeg (tier : CubicGTier) (lam_l : ℝ) : Prop :=
  match tier with
  | .half => lam_l ≤ 1
  | .threeFifths => lam_l ≤ 1
  | .thirteenTwentieths => lam_l ≤ 0

noncomputable def CubicGTier.cU (tier : CubicGTier) (ell lam_l : ℝ) : ℝ :=
  if ell ≤ 0 then
    if lam_l ≤ 0 then 1 / 2 else 11 / 20
  else
    match tier with
    | .half => if lam_l ≤ 0 then 1 / 2 else 11 / 20
    | .threeFifths => if lam_l ≤ 0 then 11 / 20 else 13 / 20
    | .thirteenTwentieths => 21 / 20

noncomputable def cubicGPosFactor (tier : CubicGTier) (ell T : ℝ) : ℝ :=
  (if ell ≤ 0 then Real.exp (2 * ell) else Real.exp (2 * tier.beta * ell)) * (1 + T - ell) ^ 2

noncomputable def cubicGNegEnv (lam_l H : ℝ) : ℝ :=
  if lam_l ≤ 0 then chi1 H else psiB H lam_l

theorem cubicG_master_bound (tier : CubicGTier) {ell T lam_l H : ℝ}
    (hell_hi : ell ≤ 1) (hT_lo : -(1 - ell) ≤ T) (hT_hi : T ≤ 1 - ell)
    (hneg : tier.AllowsNeg lam_l) (hH_lo : -(1 - lam_l) ≤ H) (hH_hi : H ≤ 1 - lam_l) :
    cubicGPosFactor tier ell T * cubicGNegEnv lam_l H ≤
      rhsCubic (tier.cU ell lam_l) (max (-ell) 0) T H := by
  unfold cubicGPosFactor cubicGNegEnv CubicGTier.cU
  by_cases hell : ell ≤ 0
  · set w := -ell
    have hw : 0 ≤ w := by dsimp [w]; linarith
    have hmax : max (-ell) 0 = w := max_eq_left hw
    have h2e : 2 * ell = -2 * w := by dsimp [w]; ring
    have h1Te : 1 + T - ell = 1 + T + w := by dsimp [w]; ring
    have hTlo' : -(1 + w) ≤ T := by dsimp [w]; linarith
    have hThi' : T ≤ 1 + w := by dsimp [w]; linarith
    simp only [hell, ↓reduceIte]
    rw [hmax, h2e, h1Te]
    by_cases hl : lam_l ≤ 0
    · simp only [hl, ↓reduceIte]
      exact scalar_master_cubicG_partI_caseA hw hTlo' hThi'
    · have hl0 : 0 ≤ lam_l := le_of_not_ge hl
      have hl1 : lam_l ≤ 1 := by
        cases tier <;> dsimp [CubicGTier.AllowsNeg] at hneg <;> linarith
      simp only [hl, ↓reduceIte]
      exact scalar_master_cubicG_partI_caseB hw hTlo' hThi' hl0 hl1 hH_lo hH_hi
  · have hell0 : 0 ≤ ell := le_of_not_ge hell
    have hmax : max (-ell) 0 = 0 := max_eq_right (by linarith)
    simp only [hell, ↓reduceIte]
    rw [hmax, rhsCubic_zero]
    have hTlo' : -1 + ell ≤ T := by linarith
    cases tier with
    | half =>
      dsimp only
      have h2b : 2 * CubicGTier.half.beta * ell = ell := by unfold CubicGTier.beta; ring
      rw [h2b]
      by_cases hl : lam_l ≤ 0
      · simp only [hl, ↓reduceIte]
        exact scalar_master_cubicG_partII_half_A hell0 hell_hi hTlo' hT_hi
      · have hl0 : 0 ≤ lam_l := le_of_not_ge hl
        have hl1 : lam_l ≤ 1 := hneg
        simp only [hl, ↓reduceIte]
        exact scalar_master_cubicG_partII_half_B hell0 hell_hi hTlo' hT_hi hl0 hl1 hH_lo hH_hi
    | threeFifths =>
      dsimp only
      have h2b : 2 * CubicGTier.threeFifths.beta * ell = (6 / 5) * ell := by
        unfold CubicGTier.beta; ring
      rw [h2b]
      by_cases hl : lam_l ≤ 0
      · simp only [hl, ↓reduceIte]
        exact scalar_master_cubicG_partII_3_5_A hell0 hell_hi hTlo' hT_hi
      · have hl0 : 0 ≤ lam_l := le_of_not_ge hl
        have hl1 : lam_l ≤ 1 := hneg
        simp only [hl, ↓reduceIte]
        exact scalar_master_cubicG_partII_3_5_B hell0 hell_hi hTlo' hT_hi hl0 hl1 hH_lo hH_hi
    | thirteenTwentieths =>
      dsimp only
      have hl : lam_l ≤ 0 := hneg
      have h2b : 2 * CubicGTier.thirteenTwentieths.beta * ell = (13 / 10) * ell := by
        unfold CubicGTier.beta; ring
      rw [h2b]
      simp only [hl, ↓reduceIte]
      exact scalar_master_cubicG_partII_13_20_A hell0 hell_hi hTlo' hT_hi

noncomputable def cubicGParentM (tier : CubicGTier) (m_i lam_i m_j lam_j m_l lam_l : ℝ) : ℝ :=
  (if (lam_i + lam_j) / 2 ≤ 0 then (m_i - lam_i) + (m_j - lam_j)
   else (m_i - tier.beta * lam_i) + (m_j - tier.beta * lam_j)) +
  (if lam_l ≤ 0 then m_l - lam_l else m_l - (3 / 4) * lam_l)

theorem cubicG_three_child_product_bound (tier : CubicGTier)
    {m_i lam_i D_i m_j lam_j D_j m_l lam_l D_l : ℝ}
    (hDi_lo : -(1 - lam_i) ≤ D_i) (hDi_hi : D_i ≤ 1 - lam_i)
    (hDj_lo : -(1 - lam_j) ≤ D_j) (hDj_hi : D_j ≤ 1 - lam_j)
    (hneg : tier.AllowsNeg lam_l)
    (hDl_lo : -(1 - lam_l) ≤ D_l) (hDl_hi : D_l ≤ 1 - lam_l) :
    let ell := (lam_i + lam_j) / 2
    let T := (D_i + D_j) / 2
    let m_v := cubicGParentM tier m_i lam_i m_j lam_j m_l lam_l
    Real.exp (m_i + m_j + m_l - m_v) *
        (1 + D_i - lam_i) * (1 + D_j - lam_j) * (1 + D_l - lam_l) ≤
      rhsCubic (tier.cU ell lam_l) (max (-ell) 0) T D_l := by
  intro ell T m_v
  have hell_hi : ell ≤ 1 := by dsimp [ell]; linarith
  have hT_lo : -(1 - ell) ≤ T := by dsimp [ell, T]; linarith
  have hT_hi : T ≤ 1 - ell := by dsimp [ell, T]; linarith
  have hpos_pair : (1 + D_i - lam_i) * (1 + D_j - lam_j) ≤ (1 + T - ell) ^ 2 :=
    am_gm_shifted_pair D_i D_j lam_i lam_j
  have hDl_nn : 0 ≤ 1 + D_l - lam_l := by linarith

  have hexp_split :
      Real.exp (m_i + m_j + m_l - m_v) =
        (if ell ≤ 0 then Real.exp (2 * ell) else Real.exp (2 * tier.beta * ell)) *
        (if lam_l ≤ 0 then Real.exp lam_l else Real.exp ((3 / 4) * lam_l)) := by
    dsimp only [m_v, cubicGParentM]
    change Real.exp (m_i + m_j + m_l -
      ((if ell ≤ 0 then (m_i - lam_i) + (m_j - lam_j)
        else (m_i - tier.beta * lam_i) + (m_j - tier.beta * lam_j)) +
       (if lam_l ≤ 0 then m_l - lam_l else m_l - (3 / 4) * lam_l))) = _
    by_cases he : ell ≤ 0 <;> by_cases hl : lam_l ≤ 0 <;>
      simp only [he, hl, ↓reduceIte, ← Real.exp_add] <;>
      congr 1 <;> dsimp [ell] <;> ring
  have hpos_exp_nn : 0 ≤ (if ell ≤ 0 then Real.exp (2 * ell) else Real.exp (2 * tier.beta * ell)) := by
    split_ifs <;> exact le_of_lt (Real.exp_pos _)
  have hneg_factor :
      (if lam_l ≤ 0 then Real.exp lam_l else Real.exp ((3 / 4) * lam_l)) * (1 + D_l - lam_l) ≤
        cubicGNegEnv lam_l D_l := by
    unfold cubicGNegEnv
    split_ifs with hl
    · exact neg_child_caseA_le_chi1 hl hDl_hi
    · exact le_of_eq (neg_child_caseB_eq_psiB lam_l D_l)
  have hneg_factor_nn :
      0 ≤ (if lam_l ≤ 0 then Real.exp lam_l else Real.exp ((3 / 4) * lam_l)) * (1 + D_l - lam_l) := by
    have : 0 ≤ (if lam_l ≤ 0 then Real.exp lam_l else Real.exp ((3 / 4) * lam_l)) := by
      split_ifs <;> exact le_of_lt (Real.exp_pos _)
    exact mul_nonneg this hDl_nn
  have hstep1 :
      Real.exp (m_i + m_j + m_l - m_v) *
          (1 + D_i - lam_i) * (1 + D_j - lam_j) * (1 + D_l - lam_l) ≤
        cubicGPosFactor tier ell T * cubicGNegEnv lam_l D_l := by
    rw [hexp_split]
    unfold cubicGPosFactor
    set Epos := if ell ≤ 0 then Real.exp (2 * ell) else Real.exp (2 * tier.beta * ell)
    set Eneg := if lam_l ≤ 0 then Real.exp lam_l else Real.exp ((3 / 4) * lam_l)
    have hrearr :
        Epos * Eneg * (1 + D_i - lam_i) * (1 + D_j - lam_j) * (1 + D_l - lam_l) =
          (Epos * ((1 + D_i - lam_i) * (1 + D_j - lam_j))) * (Eneg * (1 + D_l - lam_l)) := by ring
    rw [hrearr]
    have hA : Epos * ((1 + D_i - lam_i) * (1 + D_j - lam_j)) ≤ Epos * (1 + T - ell) ^ 2 :=
      mul_le_mul_of_nonneg_left hpos_pair hpos_exp_nn
    have hEpos_sq_nn : 0 ≤ Epos * (1 + T - ell) ^ 2 := mul_nonneg hpos_exp_nn (sq_nonneg _)
    calc
      Epos * ((1 + D_i - lam_i) * (1 + D_j - lam_j)) * (Eneg * (1 + D_l - lam_l))
          ≤ Epos * (1 + T - ell) ^ 2 * (Eneg * (1 + D_l - lam_l)) :=
        mul_le_mul_of_nonneg_right hA hneg_factor_nn
      _ ≤ Epos * (1 + T - ell) ^ 2 * cubicGNegEnv lam_l D_l :=
        mul_le_mul_of_nonneg_left hneg_factor hEpos_sq_nn
  exact le_trans hstep1 (cubicG_master_bound tier hell_hi hT_lo hT_hi hneg hDl_lo hDl_hi)

end BridgeLemmas
end

import Conjectures.EdgePublic.GeoOptimalLatticeDegeneration.Defs

namespace Long173.Theta
open MeasureTheory Real Filter Topology Set Metric
open scoped ComplexConjugate
noncomputable section

def term (a σ : ℝ) (z : ℂ) (n : ℤ) := jacobiTheta₂_term n z (⟨σ,a⟩:ℂ)
def lead (a σ : ℝ) (z : ℂ) := term a σ z 1 + term a σ z (-1)
def tail (a σ : ℝ) (z : ℂ) (s : ℤ) :=
  ∑' k : ℕ, term a σ z (s * (k + 2))

theorem qpos (a : ℝ) : 0 < q a := Real.exp_pos _

theorem qBound (a : ℝ) (ha : 1 ≤ a) : q a ≤ 1/2 := by
  rw [q, neg_mul, Real.exp_neg, inv_le_comm₀ (by positivity) (by norm_num)]
  have h := mul_le_mul_of_nonneg_left ha Real.pi_pos.le
  norm_num
  linarith [Real.add_one_le_exp (π*a), Real.pi_gt_three]

theorem geom (a : ℝ) (ha : 1 ≤ a) :
    HasSum (fun k : ℕ => q a ^ (k+2)) ((1-q a)⁻¹ * q a ^ 2) := by
  simp_rw [pow_add]
  exact (hasSum_geometric_of_lt_one (qpos a).le
    (show q a < 1 by linarith [qBound a ha])).mul_right _

theorem termBound (a σ : ℝ) (z : ℂ) (ha : 1 ≤ a) (hz : |z.im| ≤ a/2)
    (s : ℤ) (hs : s = 1 ∨ s = -1) (k : ℕ) :
    ‖term a σ z (s * (k+2))‖ ≤ q a ^ (k+2) := by
  have ha' : 0 < a := by linarith
  have hs' : |(s:ℝ)| = 1 := by rcases hs with rfl|rfl <;> norm_num
  have hsq : (s:ℝ)^2 = 1 := by rw [← sq_abs,hs',one_pow]
  apply (norm_jacobiTheta₂_term_le ha' hz (τ := ⟨σ,a⟩) le_rfl _).trans
  rw [q, ← Real.exp_nat_mul, Real.exp_le_exp]
  push_cast
  rw [abs_mul, hs', abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)+2), mul_pow, hsq]
  linarith [show 0 ≤ π*a*((k:ℝ)+2)*k by positivity]

theorem tailSum (a σ : ℝ) (z : ℂ) (ha : 1 ≤ a) (hz : |z.im| ≤ a/2)
    (s : ℤ) (hs : s = 1 ∨ s = -1) :
    HasSum (fun k : ℕ => term a σ z (s * (k+2))) (tail a σ z s) :=
  (Summable.of_norm_bounded (geom a ha).summable (termBound a σ z ha hz s hs)).hasSum

theorem tailBound (a σ : ℝ) (z : ℂ) (ha : 1 ≤ a) (hz : |z.im| ≤ a/2)
    (s : ℤ) (hs : s = 1 ∨ s = -1) : ‖tail a σ z s‖ ≤ 2 * q a ^ 2 := by
  apply le_trans ((tailSum a σ z ha hz s hs).norm_le_of_bounded
    (geom a ha) (termBound a σ z ha hz s hs))
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [inv_le_comm₀ (by linarith [qBound a ha]) (by norm_num)]
  linarith [qBound a ha]

theorem series (a σ : ℝ) (z : ℂ) (ha : 1 ≤ a) (hz : |z.im| ≤ a/2) :
    θ a σ z = 1 + lead a σ z + (tail a σ z 1 + tail a σ z (-1)) := by
  have hp : HasSum (fun k : ℕ => term a σ z k)
      (tail a σ z 1 + (1 + term a σ z 1)) := by
    have h : HasSum (fun k : ℕ => term a σ z ((k+2 : ℕ) : ℤ)) (tail a σ z 1) := by
      simpa only [one_mul, Nat.cast_add, Nat.cast_ofNat] using
        tailSum a σ z ha hz 1 (.inl rfl)
    have h0 : term a σ z 0 = 1 := by simp [term, jacobiTheta₂_term]
    simpa [Finset.sum_range_succ, h0] using
      (hasSum_nat_add_iff (f := fun k : ℕ => term a σ z k) 2).mp h
  have hn : HasSum (fun k : ℕ => term a σ z (-(k+1 : ℤ)))
      (tail a σ z (-1) + term a σ z (-1)) := by
    have h : HasSum (fun k : ℕ => term a σ z (-(((k+1 : ℕ) : ℤ)+1)))
        (tail a σ z (-1)) := by
      refine (tailSum a σ z ha hz (-1) (.inr rfl)).congr_fun ?_
      intro k
      push_cast
      congr 1
      ring
    simpa using (hasSum_nat_add_iff (f := fun k : ℕ => term a σ z (-(k+1 : ℤ))) 1).mp h
  have he : HasSum (term a σ z)
      ((tail a σ z 1 + (1 + term a σ z 1)) + (tail a σ z (-1) + term a σ z (-1))) := by
    refine (hp.int_rec hn).congr_fun ?_
    intro n
    cases n <;> simp
    congr 1
    omega
  change (∑' n : ℤ, term a σ z n) = _
  rw [he.tsum_eq, lead]
  ring

theorem expand (a σ : ℝ) (z : ℂ) (ha : 1 ≤ a) (hz : |z.im| ≤ a/2) :
    ‖θ a σ z - (1 + lead a σ z)‖ ≤ 4 * q a ^ 2 := by
  rw [series a σ z ha hz, add_sub_cancel_left]
  apply (norm_add_le _ _).trans
  linarith [tailBound a σ z ha hz 1 (.inl rfl),tailBound a σ z ha hz (-1) (.inr rfl)]

theorem leadFormula (a σ : ℝ) (z : ℂ) :
    lead a σ z = (q a : ℂ) * Complex.exp (((π*σ : ℝ) : ℂ) * Complex.I) *
      (2 * Complex.cos (2 * π * z)) := by
  have he : Complex.exp ((π:ℂ)*Complex.I*(⟨σ,a⟩:ℂ)) =
      (q a : ℂ) * Complex.exp (((π*σ : ℝ) : ℂ) * Complex.I) := by
    rw [q, Complex.ofReal_exp, ← Complex.exp_add, Complex.mk_eq_add_mul_I]
    push_cast
    congr 1
    linear_combination (π:ℂ) * (a:ℂ) * Complex.I_sq
  rw [← he, lead]
  simp only [term, jacobiTheta₂_term, Int.cast_one, Int.cast_neg, neg_sq, one_pow, mul_one,
    mul_neg, neg_mul, Complex.exp_add]
  rw [show 2 * (π:ℂ)*Complex.I*z = (2*π*z)*Complex.I by ring, ← neg_mul,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

theorem leadCancel (a σ : ℝ) (z : ℂ) :
    ‖lead a σ z + conj (lead a σ (conj z))‖ =
     2 * |cos (π*σ)| * ‖lead a σ z‖ := by
  let p := Complex.exp (((π*σ : ℝ) : ℂ) * Complex.I)
  have he : p + conj p = ((2*cos (π*σ) : ℝ) : ℂ) := by
    unfold p
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [map_add, map_mul,
      Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have h1 : lead a σ z + conj (lead a σ (conj z)) =
      (p + conj p) * ((q a:ℂ) * (2 * Complex.cos (2 * π * z))) := by
    rw [leadFormula, leadFormula]
    simp only [map_mul, Complex.conj_ofReal, map_ofNat, ← Complex.cos_conj, starRingEnd_self_apply]
    unfold p
    ring
  rw [h1, norm_mul, he, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos,
    leadFormula]
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem leadBound (a σ : ℝ) (z : ℂ) (S : ℝ) (ha : 1 ≤ a) (hz : |z.im| ≤ S) :
    ‖lead a σ z‖ ≤ 2 * exp (-π * (a - 2*S)) := by
  have ha' : 0 < a := by linarith
  have hp : ‖term a σ z 1‖ ≤ exp (-π * (a - 2*S)) := by
    simpa [term] using norm_jacobiTheta₂_term_le ha' hz (τ := ⟨σ,a⟩) le_rfl 1
  have hn : ‖term a σ z (-1)‖ ≤ exp (-π * (a - 2*S)) := by
    simpa [term] using norm_jacobiTheta₂_term_le ha' hz (τ := ⟨σ,a⟩) le_rfl (-1)
  exact (norm_add_le _ _).trans (by linarith)

def A : ℝ := 2 * exp (40 * π) + 6

theorem Abound : 6 ≤ A := by unfold A; linarith [Real.exp_pos (40*π)]

theorem qsq (a : ℝ) (ha : 1 ≤ a) : q a ^ 2 ≤ q a := by
  nlinarith [qpos a, qBound a ha]

theorem thetaErr (a σ : ℝ) (z : ℂ) (S : ℝ) (ha : 1 ≤ a) (hz : |z.im| ≤ S)
    (hs : S ≤ a/2) :
    ‖θ a σ z - 1‖ ≤ 2 * exp (-π * (a - 2*S)) + 4 * q a ^ 2 := by
  have he : θ a σ z - 1 = lead a σ z + (θ a σ z - (1 + lead a σ z)) := by abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (leadBound a σ z S ha hz)
    (expand a σ z ha (hz.trans hs)))

theorem leadLocal (a σ : ℝ) (z : ℂ) (ha : 128 ≤ a) (hz : ‖z‖ ≤ 20) :
    ‖lead a σ z‖ ≤ A * q a := by
  have h := leadBound a σ z 20 (by linarith) ((Complex.abs_im_le_norm z).trans hz)
  rw [show -π * (a - 2*20) = 40*π + -π*a by ring, Real.exp_add] at h
  unfold A q
  linarith [Real.exp_pos (-π*a)]

theorem thetaLocal (a σ : ℝ) (z : ℂ) (ha : 128 ≤ a) (hz : ‖z‖ ≤ 20) :
    ‖θ a σ z - 1‖ ≤ A * q a := by
  have h := thetaErr a σ z 20 (by linarith) ((Complex.abs_im_le_norm z).trans hz) (by linarith)
  rw [show -π * (a - 2*20) = 40*π + -π*a by ring, Real.exp_add] at h
  have hq := qsq a (by linarith)
  unfold A q at *
  linarith [Real.exp_pos (-π*a)]

theorem thetaWide (a σ : ℝ) (z : ℂ) (ha : 128 ≤ a) (hz : ‖z‖ ≤ 3*a/8) :
    ‖θ a σ z - 1‖ ≤ A * exp (-π*a/4) := by
  have h := thetaErr a σ z (3*a/8) (by linarith) ((Complex.abs_im_le_norm z).trans hz)
    (by linarith)
  rw [show -π * (a - 2*(3*a/8)) = -π*a/4 by ring] at h
  have hq : q a ^ 2 ≤ exp (-π*a/4) :=
    (qsq a (by linarith)).trans (Real.exp_le_exp.mpr (by
      have : 0 < a := by linarith
      linarith [show 0 < π*a by positivity]))
  linarith [mul_le_mul_of_nonneg_right Abound (Real.exp_pos (-π*a/4)).le]

theorem smallProd (v w : ℂ) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hv : ‖v - 1‖ ≤ A * p) (hw : ‖w - 1‖ ≤ A * p) :
    ‖v * conj w - 1‖ ≤ (A^2 + 2*A + 8) * p := by
  have he : v * conj w - 1 =
      ((v - 1) + conj (w-1)) + (v-1) * conj (w-1) := by
    rw [map_sub, map_one]
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  apply le_trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [norm_mul, Complex.norm_conj]
  have hh := mul_le_mul hv hw (norm_nonneg _) (by linarith [norm_nonneg (v-1)])
  have hl : p^2 ≤ p := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg A)]

theorem centerProduct (a σ : ℝ) (z : ℂ) (ha : 128 ≤ a) (hz : ‖z‖ ≤ 16) :
    ‖V a σ z 0 - 1‖ ≤ (A^2 + 2*A + 8) * mass a σ := by
  have h1 : 1 ≤ a := by linarith
  have h2 : ‖z‖ ≤ 20 := by linarith
  have h3 : ‖conj z‖ ≤ 20 := by rwa [Complex.norm_conj]
  have he : V a σ z 0 - 1 =
      (lead a σ z + conj (lead a σ (conj z))) +
      ((θ a σ z - (1 + lead a σ z)) + conj (θ a σ (conj z) - (1 + lead a σ (conj z)))) +
      (θ a σ z - 1) * conj (θ a σ (conj z) - 1) := by
    simp only [V,map_zero,mul_zero,add_zero,map_sub,map_add,map_one]
    ring
  have hlead : ‖lead a σ z + conj (lead a σ (conj z))‖ ≤ 2*A*mass a σ := by
    rw [leadCancel]
    have hc : q a * |cos (π*σ)| ≤ mass a σ :=
      le_add_of_nonneg_right (mul_nonneg (by linarith) (sq_nonneg _))
    linarith [mul_le_mul_of_nonneg_left hc (by linarith [Abound] : 0 ≤ 2*A),
      mul_le_mul_of_nonneg_left (leadLocal a σ z ha h2) (abs_nonneg (cos (π*σ)))]
  have hq : q a^2 ≤ mass a σ := by
    unfold mass
    linarith [mul_nonneg (qpos a).le (abs_nonneg (cos (π*σ))),
      mul_le_mul_of_nonneg_right h1 (sq_nonneg (q a))]
  have herr (w : ℂ) (hw : ‖w‖ ≤ 20) :
      ‖θ a σ w - (1 + lead a σ w)‖ ≤ 4 * mass a σ :=
    (expand a σ w h1 ((Complex.abs_im_le_norm w).trans (by linarith))).trans
      (mul_le_mul_of_nonneg_left hq (by norm_num))
  have hv : ‖θ a σ z - 1‖ * ‖θ a σ (conj z) - 1‖ ≤ A^2 * mass a σ :=
    (mul_le_mul (thetaLocal a σ z ha h2) (thetaLocal a σ (conj z) ha h3)
      (norm_nonneg _) (mul_nonneg (by linarith [Abound]) (qpos _).le)).trans
        (by rw [← sq, mul_pow]; exact mul_le_mul_of_nonneg_left hq (sq_nonneg _))
  rw [he]
  apply (norm_add_le _ _).trans
  apply le_trans (add_le_add (norm_add_le _ _) le_rfl)
  apply le_trans (add_le_add (add_le_add le_rfl (norm_add_le _ _)) le_rfl)
  rw [Complex.norm_conj, norm_mul, Complex.norm_conj]
  linarith [herr z h2,herr (conj z) h3]

theorem evenU (a σ x w : ℝ) (hx : x = 0 ∨ x = 1/2) : U a σ x w = U a σ x (-w) := by
  have he : θ a σ ((x:ℂ) + Complex.I * (w:ℂ)) =
      θ a σ ((x:ℂ) + Complex.I * ((-w:ℝ):ℂ)) := by
    unfold θ
    rw [← jacobiTheta₂_neg_left]
    rcases hx with rfl|rfl
    · simp
    · rw [show ((1/2:ℝ):ℂ) + Complex.I * ((-w:ℝ):ℂ) =
          -(((1/2:ℝ):ℂ) + Complex.I * (w:ℂ)) + 1 by push_cast; ring,
        jacobiTheta₂_add_left]
  rw [U,U,he,neg_sq]

theorem realCell (a σ x w : ℝ) (ha : 1 ≤ a) (hw : w ∈ cell a) :
    U a σ x w ≤ 7 * exp (-π*w^2/a) := by
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hz : |((x:ℂ) + Complex.I * (w:ℂ)).im| ≤ a/2 := by
    simp
    exact abs_le.mpr ⟨by linarith [hw.1],hw.2⟩
  have hh := thetaErr a σ _ (a/2) ha hz le_rfl
  rw [show a - 2*(a/2)=0 by ring, mul_zero, Real.exp_zero] at hh
  have h := norm_le_norm_sub_add (θ a σ ((x:ℂ) + Complex.I * (w:ℂ))) 1
  rw [norm_one] at h
  linarith [qsq a ha, qBound a ha]

theorem bounds : ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ a : ℝ in atTop, ∀ σ : ℝ, good a σ K := by
  have hk : 7 ≤ A^2 + 2*A + 8 := by linarith [sq_nonneg A, Abound]
  refine ⟨A^2 + 2*A + 8, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (128:ℝ)] with a ha
  intro σ
  have ha1 : 1 ≤ a := by linarith
  have hadd (v w : ℂ) : ‖v + Complex.I*w‖ ≤ ‖v‖ + ‖w‖ := by
    simpa using norm_add_le v (Complex.I*w)
  refine ⟨?_, fun z hz => centerProduct a σ z ha hz, ?_, ?_, evenU a σ⟩
  · intro z w hz hw
    unfold V
    apply smallProd _ _ _ (qpos a).le (by linarith [qBound a ha1])
    · exact thetaLocal a σ _ ha ((hadd z w).trans (by linarith))
    · exact thetaLocal a σ _ ha ((hadd _ _).trans
        (by rw [Complex.norm_conj,Complex.norm_conj]; linarith))
  · intro z w hz hw
    unfold V
    apply smallProd _ _ _ (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (by linarith [mul_pos Real.pi_pos (by linarith : 0 < a)]))
    · exact thetaWide a σ _ ha ((hadd z w).trans (by linarith))
    · exact thetaWide a σ _ ha ((hadd _ _).trans
        (by rw [Complex.norm_conj,Complex.norm_conj]; linarith))
  · intro x w hw
    exact (realCell a σ x w ha1 hw).trans (mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le)

theorem leadReal (a σ x w : ℝ) :
    (lead a σ ((x:ℂ) + Complex.I*(w:ℂ))).re =
      2*q a*(cos (π*σ)*cos (2*π*x)*cosh (2*π*w) +
        sin (π*σ)*sin (2*π*x)*sinh (2*π*w)) := by
  rw [leadFormula, Complex.exp_mul_I,
      show (2:ℂ)*π*((x:ℂ)+Complex.I*(w:ℂ)) =
        ((2*π*x:ℝ):ℂ) + ((2*π*w:ℝ):ℂ)*Complex.I by push_cast; ring,
      Complex.cos_add, Complex.sin_mul_I, Complex.cos_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

theorem normLinear (v : ℂ) : |‖1 + v‖ - (1 + v.re)| ≤ ‖v‖^2 / 2 := by
  have hl : 1 + v.re ≤ ‖1 + v‖ := by simpa using Complex.re_le_norm (1 + v)
  have he : ‖1 + v‖^2 = 1 + ‖v‖^2 + 2 * v.re := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
    simp
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith [sq_nonneg (‖1 + v‖ - 1)]

theorem axis (a σ x : ℝ) (ha : 128 ≤ a) :
    |U a σ x 0 - (1 + 2*q a*cos (π*σ)*cos (2*π*x))| ≤ 6*q a^2 := by
  have h1 : 1 ≤ a := by linarith
  have hr : (lead a σ (x:ℂ)).re = 2*q a*cos (π*σ)*cos (2*π*x) := by
    simpa [mul_assoc] using leadReal a σ x 0
  have hb : ‖lead a σ (x:ℂ)‖ ≤ 2*q a := by
    simpa [q] using leadBound a σ (x:ℂ) 0 h1 (by simp)
  have ht := expand a σ (x:ℂ) h1 (by simp; linarith)
  have hu : U a σ x 0 = ‖θ a σ (x:ℂ)‖ := by simp [U]
  rw [hu, ← hr]
  apply (abs_sub_le _ ‖1 + lead a σ (x:ℂ)‖ _).trans
  have hn := (abs_norm_sub_norm_le _ _).trans ht
  linarith [normLinear (lead a σ (x:ℂ)), pow_le_pow_left₀ (norm_nonneg _) hb 2]

theorem zeroEst (a σ : ℝ) (ha : 128 ≤ a) :
    |U a σ 0 0 - (1 + 2*q a*cos (π*σ))| ≤ 6*q a^2 := by
  simpa using axis a σ 0 ha

theorem halfEst (a σ : ℝ) (ha : 128 ≤ a) :
    |U a σ (1/2) 0 - (1 - 2*q a*cos (π*σ))| ≤ 6*q a^2 := by
  simpa only [show (2:ℝ)*π*(1/2)=π by ring, Real.cos_pi, mul_neg_one, sub_eq_add_neg] using axis a σ (1/2) ha

theorem quarterReal (a σ w : ℝ) :
    (lead a σ (((1/4:ℝ):ℂ) + Complex.I*(w:ℂ))).re =
      2*q a*(sin (π*σ)*sinh (2*π*w)) := by
  rw [leadReal, show (2:ℝ)*π*(1/4)=π/2 by ring, Real.cos_pi_div_two,
    Real.sin_pi_div_two, mul_zero, zero_mul, zero_add, mul_one]

theorem chooseHeight (a σ : ℝ) (ha : 128 ≤ a) (hs : 1/2 ≤ |sin (π*σ)|) :
    ∃ w : ℝ, |w| = a*q a ∧ π*a*q a ≤ sin (π*σ)*sinh (2*π*w) := by
  have hp : 0 < a*q a := mul_pos (by linarith) (qpos _)
  have h := Real.self_le_sinh_iff.mpr (show 0 ≤ 2*π*(a*q a) by positivity)
  have h1 := mul_le_mul hs h (by positivity) (abs_nonneg (sin (π*σ)))
  rcases le_total 0 (sin (π*σ)) with hσ|hσ
  · rw [abs_of_nonneg hσ] at h1
    exact ⟨a*q a, abs_of_pos hp, by linarith⟩
  · rw [abs_of_nonpos hσ] at h1
    refine ⟨-(a*q a), by rw [abs_neg, abs_of_pos hp], ?_⟩
    rw [mul_neg, Real.sinh_neg]
    linarith

theorem gain (a σ w : ℝ) (ha : 128 ≤ a) (hw : |w| = a*q a)
    (hs : π*a*q a ≤ sin (π*σ)*sinh (2*π*w)) :
    1 + (11/2)*(a*q a^2) ≤ ‖θ a σ (((1/4:ℝ):ℂ) + Complex.I*(w:ℂ))‖ := by
  let z := ((1/4:ℝ):ℂ) + Complex.I*(w:ℂ)
  have hp : 0 < a := by linarith
  have hz : |z.im| ≤ a/2 := by
    have he : z.im = w := by simp [z]
    rw [he,hw]
    linarith [mul_le_mul_of_nonneg_left (qBound a (by linarith)) hp.le]
  have hr : (lead a σ z).re = 2*q a*(sin (π*σ)*sinh (2*π*w)) := quarterReal _ _ _
  have h1 := (abs_norm_sub_norm_le _ _).trans (expand a σ z (by linarith) hz)
  have h2 : 1 + (lead a σ z).re ≤ ‖1 + lead a σ z‖ := by
    simpa using Complex.re_le_norm (1 + lead a σ z)
  have h3 : 2*π*a*q a^2 ≤ (lead a σ z).re := by
    rw [hr]
    linarith [mul_le_mul_of_nonneg_left hs (qpos a).le]
  change _ ≤ ‖θ a σ z‖
  linarith [(abs_le.mp h1).1, sq_nonneg (q a),
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le (show 0 ≤ a*q a^2 by positivity),
    mul_le_mul_of_nonneg_right ha (sq_nonneg (q a))]

theorem smallQ (a : ℝ) (ha : 128 ≤ a) : a*q a^2 ≤ 1/128 := by
  have hp : 0 < a := by linarith
  have h1 : a ≤ exp (π*a) := by
    linarith [Real.add_one_le_exp (π*a), mul_le_mul_of_nonneg_right Real.pi_gt_three.le hp.le]
  have hq : a * q a ≤ 1 := by
    rw [q, neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
    exact h1
  have h2 : q a ≤ 1/128 := by
    linarith [mul_le_mul_of_nonneg_right ha (qpos a).le]
  linarith [mul_le_mul_of_nonneg_right hq (qpos a).le]

theorem pay (b : ℝ) (hb : 0 ≤ b) (hs : b ≤ 1/128) :
    1 + b ≤ (1 + (11/2)*b) * exp (-π*b) := by
  have he : 1 - 4*b ≤ exp (-π*b) := by
    linarith [Real.add_one_le_exp (-π*b), mul_le_mul_of_nonneg_right Real.pi_lt_four.le hb]
  apply le_trans _ (mul_le_mul_of_nonneg_left he (show 0 ≤ 1 + (11/2)*b by positivity))
  nlinarith [mul_le_mul_of_nonneg_right hs hb]

theorem quarterEst (a σ : ℝ) (ha : 128 ≤ a) (hs : 1/2 ≤ |sin (π*σ)|) :
    ∃ w : ℝ, |w| = a*q a ∧ 1+a*q a^2 ≤ U a σ (1/4) w := by
  obtain ⟨w,hw,hg⟩ := chooseHeight a σ ha hs
  have hp : 0 < a := by linarith
  have he : -π*w^2/a = -π*(a*q a^2) := by
    rw [← sq_abs, hw]
    field_simp
  refine ⟨w,hw,?_⟩
  rw [U,he]
  exact (pay _ (by positivity) (smallQ a ha)).trans
    (mul_le_mul_of_nonneg_right (gain a σ w ha hw hg) (Real.exp_pos _).le)

theorem trialHigh (a σ b : ℝ) (ha : 128 ≤ a)
    (h : ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ w ∈ cell a, U a σ y w ≤ b) :
    1 + a*q a^2 - 6*q a^2 ≤ b := by
  have hp : 0 < a := by linarith
  have hq := qpos a
  by_cases hs : 1/2 ≤ |sin (π*σ)|
  · obtain ⟨w,hw,h1⟩ := quarterEst a σ ha hs
    have h2 : |w| ≤ a/2 := by
      rw [hw]
      linarith [mul_le_mul_of_nonneg_left (qBound a (by linarith)) hp.le]
    have hw' : w ∈ cell a := ⟨by linarith [(abs_le.mp h2).1],(abs_le.mp h2).2⟩
    linarith [h (1/4) (by constructor <;> norm_num) w hw', sq_nonneg (q a)]
  have hc : 1/2 ≤ |cos (π*σ)| := by
    by_contra! hbad
    have hs' := pow_le_pow_left₀ (abs_nonneg _) (le_of_not_ge hs) 2
    have hc' := pow_le_pow_left₀ (abs_nonneg _) hbad.le 2
    rw [sq_abs] at hs' hc'
    linarith [Real.sin_sq_add_cos_sq (π*σ)]
  have h0 : 0 ∈ cell a := ⟨by linarith,by linarith⟩
  have h1 : a ≤ exp (π*a) := by
    linarith [Real.add_one_le_exp (π*a), mul_le_mul_of_nonneg_right Real.pi_gt_three.le hp.le]
  have h2 : a * q a ≤ 1 := by
    rw [q, neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
    exact h1
  have h3 : a*q a^2 ≤ q a := by linarith [mul_le_mul_of_nonneg_right h2 hq.le]
  rcases le_total 0 (cos (π*σ)) with hh|hh
  · rw [abs_of_nonneg hh] at hc
    linarith [h 0 (by constructor <;> norm_num) 0 h0, (abs_le.mp (zeroEst a σ ha)).1,
      mul_le_mul_of_nonneg_left hc hq.le]
  · rw [abs_of_nonpos hh] at hc
    linarith [h (1/2) (by constructor <;> norm_num) 0 h0, (abs_le.mp (halfEst a σ ha)).1,
      mul_le_mul_of_nonneg_left hc hq.le]

theorem trialLow (a σ : ℝ) (ha : 128 ≤ a) :
    U a σ 0 0 ≤ 1 - 2*q a*|cos (π*σ)| + 6*q a^2 ∨
    U a σ (1/2) 0 ≤ 1 - 2*q a*|cos (π*σ)| + 6*q a^2 := by
  rcases le_total 0 (cos (π*σ)) with hh|hh
  · rw [abs_of_nonneg hh]
    exact Or.inr (by linarith [(abs_le.mp (halfEst a σ ha)).2])
  · rw [abs_of_nonpos hh]
    exact Or.inl (by linarith [(abs_le.mp (zeroEst a σ ha)).2])

theorem expGap (a σ b t : ℝ) (ha : 128 ≤ a) (hb : exp b ≤ 7)
    (hi : 1 + a*q a^2 - 6*q a^2 ≤ exp b)
    (hl : exp t ≤ 1 - 2*q a*|cos (π*σ)| + 6*q a^2) :
    mass a σ / 64 ≤ b - t := by
  have hq := mul_nonneg (qpos a).le (abs_nonneg (cos (π*σ)))
  have hp := mul_le_mul_of_nonneg_right ha (sq_nonneg (q a))
  have ht : exp t ≤ exp b := by linarith [sq_nonneg (q a)]
  have ht' : 0 ≤ b - t := sub_nonneg.mpr (Real.exp_le_exp.mp ht)
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t-b)) (Real.exp_pos b).le
  rw [← Real.exp_add, sub_add_cancel] at hh
  have hlo : exp b - exp t ≤ 7*(b-t) := by
    linarith [mul_le_mul_of_nonneg_right hb ht']
  unfold mass
  linarith [sq_nonneg (q a)]

theorem witness (a σ D ε : ℝ) (ha : 128 ≤ a) (he : 0 < ε) (he' : ε < 1)
    (H : ℂ → ℂ) (W : ℝ → ℝ) (hp : profile a σ D ε H W) (x : ℝ)
    (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hm : ∀ y ∈ Set.Icc (0:ℝ) 1, (H (y:ℂ)).re ≤ (H (x:ℂ)).re) :
    mass a σ / 64 ≤ (H (x:ℂ)).re - (H 0).re ∨
    mass a σ / 64 ≤ (H (x:ℂ)).re - (H (1/2)).re := by
  obtain ⟨_,_,_,hw0,hw1,hv⟩ := hp
  have hpa : 0 < a := by linarith
  have hu (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) : exp (H (y:ℂ)).re ≤ U a σ y (W y) := by
    have h := (hv y hy).2.2 (W y) (by rw [sub_self,abs_zero]; positivity)
    simpa using h
  have hcell : W x ∈ cell a := by
    obtain ⟨hl,hr⟩ := abs_le.mp (hv x hx).1
    exact ⟨by linarith, by linarith⟩
  have hb : exp (H (x:ℂ)).re ≤ 7 := by
    apply (hu x hx).trans
    apply (realCell a σ x _ (by linarith) hcell).trans
    exact mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)) hpa.le))
  have hi : 1 + a*q a^2 - 6*q a^2 ≤ exp (H (x:ℂ)).re := by
    apply trialHigh a σ _ ha
    intro y hy w hw
    apply ((hv y hy).2.1 w hw).trans
    have hπ : 0 < π - ε := by linarith [Real.pi_gt_three]
    exact Real.exp_le_exp.mpr ((sub_le_self _ (by positivity)).trans (hm y hy))
  rcases trialLow a σ ha with h|h
  · left
    have h0 := hu 0 (by constructor <;> norm_num)
    rw [hw0, Complex.ofReal_zero] at h0
    exact expGap a σ _ _ ha hb hi (h0.trans h)
  · right
    have h1 := hu (1/2) (by constructor <;> norm_num)
    rw [hw1, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at h1
    exact expGap a σ _ _ ha hb hi (h1.trans h)

end
end Long173.Theta

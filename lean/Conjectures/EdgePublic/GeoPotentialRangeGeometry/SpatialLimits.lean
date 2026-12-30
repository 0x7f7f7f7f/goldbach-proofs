import Conjectures.EdgePublic.GeoPotentialRangeGeometry.RangeAPI

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PotentialRange
variable {d : ℕ} {s l u : ℝ}

theorem dyadic_mass_bound {ι : Type} [Fintype ι] (a w : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hw : ∀ i, 0 ≤ w i)
    {β p D : ℝ} (hp : 0 ≤ p) (hβ : p < β) (hD : 0 < D)
    (count : ∀ R : ℝ, 1 ≤ R → (∑ i, if a i ≤ R then w i else 0) ≤ D * R ^ p) :
    (∑ i, w i / (1+a i)^β) ≤ D * 2^β * (1 - 2^(p-β))⁻¹ := by
  classical
  have hβ' : 0 ≤ β := hp.trans hβ.le
  have ex (i : ι) : ∃ k : ℕ, a i < (2:ℝ)^k :=
    pow_unbounded_of_one_lt _ (by norm_num)
  let t : ι → ℕ := fun i => Nat.find (ex i)
  have ht (i : ι) : a i < (2:ℝ)^t i := Nat.find_spec (ex i)
  have ht' (i : ι) : (2:ℝ)^t i ≤ 2*(1+a i) := by
    cases hi : t i with
    | zero => simp only [pow_zero]; linarith [ha i]
    | succ k =>
      have hl : (2:ℝ)^k ≤ a i := not_lt.mp (Nat.find_min (ex i)
        (show k < t i by omega))
      rw [pow_succ]
      linarith only [hl]
  let S := univ.image t
  let q := (2:ℝ)^(p-β)
  have hq : 0 ≤ q := by unfold q; positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hβ)
  have hm : ∀ i ∈ (univ : Finset ι), t i ∈ S := fun _ hi => mem_image_of_mem t hi
  rw [← sum_fiberwise_of_maps_to hm]
  refine le_trans (b := ∑ k ∈ S, D * 2^β * q^k) (sum_le_sum ?_) ?_
  · intro k _
    let R := (2:ℝ)^k
    have hR1 : 1 ≤ R := one_le_pow₀ (by norm_num)
    have hR : 0 < R := by positivity
    let T := univ.filter fun i => t i = k
    have hsum : (∑ i ∈ T, w i) ≤ D * R^p := by
      unfold T
      rw [sum_filter]
      refine le_trans (sum_le_sum ?_) (count R hR1)
      intro i _
      by_cases hi : t i = k
      · have hle : a i ≤ R := by unfold R; rw [← hi]; exact (ht i).le
        rw [ite_eq_left hi, ite_eq_left hle]
      · rw [ite_eq_right hi]
        split
        · exact hw _
        · exact le_rfl
    have hterm (i : ι) (hi : i ∈ T) :
        w i / (1+a i)^β ≤ w i * (2^β / R^β) := by
      have hr : R ≤ 2*(1+a i) := by unfold R; rw [← (mem_filter.mp hi).2]; exact ht' i
      rw [← mul_one_div (w i)]
      refine mul_le_mul_of_nonneg_left ?_ (hw i)
      have hai := ha i
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← Real.mul_rpow (by norm_num)
        (by positivity : 0 ≤ 1+a i)]
      exact Real.rpow_le_rpow hR.le hr hβ'
    refine (sum_le_sum hterm).trans ?_
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right hsum (by positivity : 0 ≤ (2:ℝ)^β / R^β)).trans ?_
    have he : q^k = R^p / R^β := by
      unfold q
      rw [← Real.rpow_mul_natCast (by norm_num), mul_comm,
        Real.rpow_natCast_mul (by norm_num), Real.rpow_sub hR]
    rw [he]
    exact le_of_eq (by ring)
  · rw [← mul_sum]
    have hs := (summable_geometric_of_lt_one hq hq1).sum_le_tsum S
      (fun k _ => pow_nonneg hq k)
    rw [tsum_geometric_of_lt_one hq hq1] at hs
    exact mul_le_mul_of_nonneg_left hs (by positivity)

theorem Scene.Kpos (P : Scene d s l u) : 0 < P.K := zero_lt_one.trans_le P.hc.2.2.1

theorem Scene.m_nonneg (P : Scene d s l u) (i : Fin P.N) : 0 ≤ P.m i := by
  unfold m
  split
  · exact div_nonneg (Real.rpow_nonneg (bias_positive _ _).le _) P.Kpos.le
  · exact le_rfl

theorem mass_tail {P : ℕ → Scene d s l u} (hm : MassBounds P) :
    ∃ D : ℝ, 0 < D ∧ ∀ n, (∑ i, (P n).m i / (1+‖(P n).z i‖)^(2*d+1)) ≤ D := by
  obtain ⟨D,hD,hc⟩ := hm
  refine ⟨D*2^(2*d+1)*(1-(2:ℝ)⁻¹)⁻¹,
    mul_pos (by positivity) (by norm_num), ?_⟩
  intro n
  have h := dyadic_mass_bound (fun i => ‖(P n).z i‖) (P n).m (fun _ => norm_nonneg _) (P n).m_nonneg
    (Nat.cast_nonneg (2*d)) (by exact_mod_cast (show 2*d < 2*d+1 by omega) :
      ((2*d:ℕ):ℝ)<((2*d+1:ℕ):ℝ)) hD
    (fun R hR => by simpa only [Real.rpow_natCast] using (hc n).1 R hR)
  rw [show ((2*d:ℕ):ℝ) - ((2*d+1:ℕ):ℝ) = -1 by push_cast; ring,
      Real.rpow_neg_one] at h
  simpa only [Real.rpow_natCast] using h

theorem Scene.coarse_count (P : Scene d s l u) (hu : 0 < u) {R : ℝ} (hR : 1 ≤ R) :
    (∑ i, if chord P.o (P.x i) / P.h ≤ R then (1:ℝ) else 0) ≤
    ((u+1)*(R+1)^d)*P.K := by
  apply coarse_mass hu.le hR P.hc P.ho
  · intro i
    split <;> norm_num
  · intro i hi
    exact by_contra fun hn => hi (ite_eq_right hn)
theorem Scene.m_count (P : Scene d s l u) (hu : 0 < u) (hsd : s < (d:ℝ))
    (R : ℝ) (hR : 1 ≤ R) :
    (∑ i, if ‖P.z i‖ ≤ R then P.m i else 0) ≤ ((u+1)*((2:ℝ)^d)^2)*R^(2*d) := by
  let w := fun i => if chord P.o (P.x i) / P.h ≤ R then (1:ℝ) else 0
  have hw (i : Fin P.N) : 0 ≤ w i := by unfold w; split <;> norm_num
  have hr := zero_lt_one.trans_le hR
  have hp := P.Kpos
  have hterm (i : Fin P.N) :
      (if ‖P.z i‖ ≤ R then P.m i else 0) ≤ w i * ((2*R)^d/P.K) := by
    have hnn := mul_nonneg (hw i) (by positivity : 0 ≤ (2*R)^d/P.K)
    by_cases hi : ‖P.z i‖ ≤ R
    · rw [ite_eq_left hi]
      by_cases ho : chord P.o (P.x i) < 2
      · have h1 := bias_one_le P.h (P.z i)
        have hch : chord P.o (P.x i) / P.h ≤ R := by
          rw [P.chord_site i ho]
          exact (div_le_self (norm_nonneg _) h1).trans hi
        have hb : bias P.h (P.z i) ≤ 2*R := by
          have h2 := mul_le_of_le_one_left (norm_nonneg (P.z i)) P.hh
          linarith only [h2, hR, hi, P.bias_upper (P.z i)]
        simp only [w, m, ite_eq_left hch, ite_eq_left ho, one_mul]
        refine div_le_div_of_nonneg_right ?_ hp.le
        refine (Real.rpow_le_rpow_of_exponent_le h1 hsd.le).trans ?_
        rw [Real.rpow_natCast]
        exact pow_le_pow_left₀ (bias_positive _ _).le hb d
      · simpa only [m, ite_eq_right ho] using hnn
    · rw [ite_eq_right hi]
      exact hnn
  have hsum := sum_le_sum (s := univ) (fun i _ => hterm i)
  rw [← sum_mul] at hsum
  have hm := hsum.trans (mul_le_mul_of_nonneg_right
    (P.coarse_count hu hR) (by positivity))
  have hle : (u+1)*(R+1)^d*P.K ≤ (u+1)*(2*R)^d*P.K := by
    gcongr
    linarith
  refine hm.trans ((mul_le_mul_of_nonneg_right hle (by positivity)).trans ?_)
  apply le_of_eq
  rw [show 2*d = d*2 by omega, pow_mul, mul_pow]
  field_simp

theorem mass_bounds (P : ℕ → Scene d s l u) (hu : 0 < u) (hsd : s < (d:ℝ)) :
    MassBounds P := by
  let D := (u+1)*((2:ℝ)^d)^2
  have hD : 0 < D := by unfold D; positivity
  have hp : ((2*d:ℕ):ℝ) < ((4*d+10:ℕ):ℝ) := by exact_mod_cast (show 2*d < 4*d+10 by omega)
  let C := D * (2:ℝ)^((4*d+10:ℕ):ℝ) *
    (1 - (2:ℝ)^(((2*d:ℕ):ℝ)-((4*d+10:ℕ):ℝ)))⁻¹
  refine ⟨max D C, hD.trans_le (le_max_left _ _), ?_⟩
  intro n
  constructor
  · intro R hR
    exact ((P n).m_count hu hsd R hR).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by have := zero_lt_one.trans_le hR; positivity))
  · have h := dyadic_mass_bound (fun i => ‖(P n).z i‖) (P n).m (fun _ => norm_nonneg _)
      (P n).m_nonneg (Nat.cast_nonneg (2*d)) hp hD
      (fun R hR => by simpa only [Real.rpow_natCast] using (P n).m_count hu hsd R hR)
    refine le_trans ?_ (le_max_right D C)
    simpa only [C, Real.rpow_natCast] using h

end PotentialRange
end

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PotentialRange
variable {d : ℕ} {s l u : ℝ}

namespace SpatialTests

/- Radial tents are compactly supported and 1-Lipschitz. The lower tent
vanishes beyond the half ball, and the upper tent dominates the indicator
of the ball of radius two. Neither test depends on the scene. -/
def tent (R : ℝ) (z : Flat d) : ℝ := max 0 (R - ‖z‖)

theorem tent_nn (R : ℝ) (z : Flat d) : 0 ≤ tent R z := le_max_left _ _

theorem tent_zero {R : ℝ} {z : Flat d} (h : R ≤ ‖z‖) : tent R z = 0 :=
  max_eq_left (sub_nonpos.mpr h)

theorem tent_cont (R : ℝ) : Continuous (tent (d := d) R) := by
  unfold tent
  fun_prop

theorem tent_compact (R : ℝ) : HasCompactSupport (tent (d := d) R) := by
  apply HasCompactSupport.intro' (isCompact_closedBall (0 : Flat d) R)
    Metric.isClosed_closedBall
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
  exact tent_zero hz.le

theorem tent_int (R : ℝ) : Integrable (tent (d := d) R) :=
  (tent_cont R).integrable_of_hasCompactSupport (tent_compact R)

def area (d : ℕ) (R : ℝ) : ℝ := ∫ z : Flat d, tent R z

theorem area_pos {R : ℝ} (hR : 0 < R) : 0 < area d R := by
  apply (tent_cont R).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (x := (0 : Flat d)) (tent_compact R) (tent_nn R)
  simpa [tent, max_eq_right hR.le] using hR.ne'

theorem tent_diff (R : ℝ) (v w : Flat d) :
    |tent R (v+w) - tent R w| ≤ ‖v‖ := by
  have hw : ‖w‖ ≤ ‖v+w‖ + ‖v‖ := by
    simpa only [add_sub_cancel_left] using norm_sub_le (v+w) v
  have h₁ := norm_add_le v w
  have h₂ := norm_nonneg v
  unfold tent
  rw [abs_le]
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

/- Move the weight from the site to the displacement using the support of
either nonzero term. This gives one estimate valid even for distant sites. -/
theorem tent_weight {R a : ℝ} (hR : 0 < R) (ha : 1 ≤ a) (p : ℕ) (v w : Flat d) :
    |tent R (v+w) - tent R w| * a * (1+‖w‖)^p ≤
      (1+R)^p * (1 + a*‖v‖)^(p+1) := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  by_cases h : ‖w‖ ≤ R + ‖v‖
  · have hw : 1 + ‖w‖ ≤ (1+R) * (1 + a*‖v‖) := by
      nlinarith only [h, mul_le_mul_of_nonneg_right ha (norm_nonneg v),
        show 0 ≤ R*a*‖v‖ by positivity]
    have hdiff : |tent R (v+w) - tent R w| * a ≤ 1 + a*‖v‖ := by
      linarith only [mul_le_mul_of_nonneg_right (tent_diff R v w) ha0.le]
    calc
      _ ≤ (1 + a*‖v‖) * ((1+R)*(1+a*‖v‖))^p :=
        mul_le_mul hdiff (pow_le_pow_left₀ (by positivity) hw p) (by positivity) (by positivity)
      _ = _ := by rw [mul_pow, pow_succ]; ring
  · have hw : ‖w‖ ≤ ‖v+w‖ + ‖v‖ := by
      simpa only [add_sub_cancel_left] using norm_sub_le (v+w) v
    rw [tent_zero (show R ≤ ‖v+w‖ by linarith),
      tent_zero (show R ≤ ‖w‖ by linarith [norm_nonneg v]), sub_self, abs_zero, zero_mul, zero_mul]
    positivity

def tail (v : Flat d) : ℝ := 1/(1 + ‖v‖)^(2*d+8)

theorem tail_int : Integrable (tail (d := d)) := by
  have hf : Module.finrank ℝ (Flat d) = d := by simp [Flat]
  have hg := integrable_one_add_norm (μ := (volume : Measure (Flat d)))
    (r := ((2*d+8 : ℕ) : ℝ)) (by rw [hf]; norm_cast; omega)
  have heq (v : Flat d) : (1 + ‖v‖)^(-((2*d+8 : ℕ) : ℝ)) = tail v := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, tail, one_div]
  simpa only [heq] using hg

theorem point_bound {R a C : ℝ} (hR : 0 < R) (ha : 1 ≤ a) (hC : 0 < C)
    (v w : Flat d) {J : ℝ} (hJ : |J| ≤ C * (a^d / (1+a*‖v‖)^(4*d+10))) :
    |(tent R (v+w) - tent R w) * J| * a * (1+‖w‖)^(2*d+1) ≤
      C * (1+R)^(2*d+1) * a^d * tail (a • v) := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have h₁ : 0 < 1+a*‖v‖ := by positivity
  rw [abs_mul, tail, norm_smul, Real.norm_eq_abs, abs_of_pos ha0]
  calc
    _ = (|tent R (v+w) - tent R w| * a * (1+‖w‖)^(2*d+1)) * |J| := by ring
    _ ≤ ((1+R)^(2*d+1) * (1 + a*‖v‖)^(2*d+1+1)) *
        (C * (a^d / (1+a*‖v‖)^(4*d+10))) :=
      mul_le_mul (tent_weight hR ha _ v w) hJ (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [show 4*d+10 = (2*d+1+1)+(2*d+8) by omega, pow_add (1+a*‖v‖) (2*d+1+1) (2*d+8)]
      field_simp

def smeared (χ : Window d) (j : ℕ) (R : ℝ) (w : Flat d) : ℝ :=
  ∫ z, tent R z * χ.J j (z-w)

theorem smear_error {χ : Window d} (H : Decay s χ) {R : ℝ} (hR : 0 < R)
    (j : ℕ) (w : Flat d) :
    smeared χ j R w - tent R w = ∫ v, (tent R (v+w) - tent R w) * χ.J j v := by
  have hc : Continuous (fun v : Flat d => tent R (v+w) * χ.J j v) :=
    ((tent_cont R).comp (continuous_id.add continuous_const)).mul (H.contJ j)
  have hi : Integrable (fun v : Flat d => tent R (v+w) * χ.J j v) := by
    refine ((H.intJ j).abs.const_mul R).mono' hc.aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tent_nn R (v+w))]
    exact mul_le_mul_of_nonneg_right
      (max_le hR.le (sub_le_self R (norm_nonneg _))) (abs_nonneg _)
  unfold smeared
  rw [← integral_add_right_eq_self (fun z => tent R z * χ.J j (z-w)) w]
  simp only [add_sub_cancel_right, sub_mul]
  rw [integral_sub hi ((H.intJ j).const_mul _), integral_const_mul, H.massJ, mul_one]

theorem smear_bound {χ : Window d} (H : Decay s χ) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, ∀ w : Flat d,
      |smeared χ j R w - tent R w| ≤ C / (2:ℝ)^j / (1+‖w‖)^(2*d+1) := by
  obtain ⟨B,hB,hJ⟩ := H.boundJ
  have ht : 0 ≤ ∫ v : Flat d, tail v :=
    integral_nonneg (fun v => by unfold tail; positivity)
  refine ⟨B * (1+R)^(2*d+1) * (∫ v : Flat d, tail v), by positivity, fun j w => ?_⟩
  let a := (2:ℝ)^j
  have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  let g := fun v => (tent R (v+w) - tent R w) * χ.J j v
  have hw : 0 < (1+‖w‖)^(2*d+1) := by positivity
  have hf : Module.finrank ℝ (Flat d) = d := by simp [Flat]
  rw [le_div_iff₀ hw, le_div_iff₀ ha0, mul_right_comm, smear_error H hR]
  calc
    _ = ‖∫ v, g v * a * (1+‖w‖)^(2*d+1)‖ := by
      rw [integral_mul_const, integral_mul_const, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos ha0, abs_of_pos hw]
    _ ≤ ∫ v : Flat d, B * (1+R)^(2*d+1) * a^d * tail (a • v) := by
      refine norm_integral_le_of_norm_le ((tail_int.comp_smul ha0.ne').const_mul _) ?_
      filter_upwards with v
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos ha0, abs_of_pos hw]
      exact point_bound hR ha hB v w (hJ j v)
    _ = _ := by
      rw [integral_const_mul,
        Measure.integral_comp_smul_of_nonneg volume tail a (hR := ha0.le), hf, smul_eq_mul,
        mul_assoc _ (a^d), mul_inv_cancel_left₀ (pow_ne_zero d ha0.ne')]

def sample (P : Scene d s l u) (f : Flat d → ℝ) : ℝ := ∑ i, P.m i * f (P.z i)

theorem sample_integral {χ : Window d} (H : Decay s χ)
    (j : ℕ) (R : ℝ) (P : Scene d s l u) :
    (∫ z, P.avg (χ.J j) z * tent R z) = sample P (smeared χ j R) := by
  have hi (i : Fin P.N) :
      Integrable (fun z => P.m i * χ.J j (z-P.z i) * tent R z) := by
    have hc : Continuous (fun z => P.m i * χ.J j (z-P.z i)) :=
      continuous_const.mul ((H.contJ j).comp (continuous_id.sub continuous_const))
    exact (hc.mul (tent_cont R)).integrable_of_hasCompactSupport (tent_compact R).mul_left
  simp only [Scene.avg, sum_mul, sample]
  rw [integral_finsetSum univ (fun i _ => hi i)]
  refine sum_congr rfl (fun i _ => ?_)
  rw [smeared, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  ring

theorem balanced_test {χ : Window d} (H : Decay s χ)
    {P : ℕ → Scene d s l u} {c b : ℝ} (bal : Balanced P χ c b)
    (j : ℕ) {R ε : ℝ} (hR : 0 < R) (he : 0 < ε) :
    ∀ᶠ n in atTop, |c * sample (P n) (smeared χ j R) -
      b * (P n).lam * area d R| ≤ ε * area d R := by
  filter_upwards [bal j (1+R) (by linarith) ε he] with n hn
  have hc : Continuous ((P n).avg (χ.J j)) := by
    unfold Scene.avg
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul
      ((H.contJ j).comp (continuous_id.sub continuous_const)))
  have hi : Integrable (fun z => (P n).avg (χ.J j) z * tent R z) :=
    (hc.mul (tent_cont R)).integrable_of_hasCompactSupport (tent_compact R).mul_left
  let f := fun z => c * ((P n).avg (χ.J j) z * tent R z) - b * (P n).lam * tent R z
  have h : ‖∫ z, f z‖ ≤ ∫ z : Flat d, ε * tent R z := by
    refine norm_integral_le_of_norm_le ((tent_int R).const_mul ε) ?_
    filter_upwards with z
    unfold f
    rw [← mul_assoc, ← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (tent_nn _ _)]
    by_cases hz : ‖z‖ ≤ R
    · have hz' : z ∈ frBall d (1+R) := by
        rw [frBall, Metric.mem_closedBall, dist_zero_right]
        linarith
      exact mul_le_mul_of_nonneg_right (hn z hz') (tent_nn _ _)
    · rw [tent_zero (le_of_not_ge hz), mul_zero, mul_zero]
  unfold f at h
  rw [integral_sub (hi.const_mul c) ((tent_int R).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, Real.norm_eq_abs,
    sample_integral H] at h
  exact h

theorem sample_error (P : Scene d s l u) {f g : Flat d → ℝ} {D A : ℝ} (hA : 0 ≤ A)
    (hm : (∑ i, P.m i / (1+‖P.z i‖)^(2*d+1)) ≤ D)
    (hg : ∀ z, |g z - f z| ≤ A / (1+‖z‖)^(2*d+1)) :
    |sample P g - sample P f| ≤ A * D := by
  unfold sample
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm hA)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (P.m_nonneg i)]
  refine (mul_le_mul_of_nonneg_left (hg _) (P.m_nonneg i)).trans_eq ?_
  ring

/- Choose one frequency before taking the late-scene limit. There is no
simultaneous convergence assumption on a growing family of frequencies. -/
theorem sample_limit {χ : Window d} (H : Decay s χ)
    {P : ℕ → Scene d s l u} {c b D : ℝ} (hc : 0 < c)
    (hm : ∀ n, (∑ i, (P n).m i / (1+‖(P n).z i‖)^(2*d+1)) ≤ D)
    (bal : Balanced P χ c b) {R ε : ℝ} (hR : 0 < R) (he : 0 < ε) :
    ∀ᶠ n in atTop, |c * sample (P n) (tent R) - b * (P n).lam * area d R| ≤ ε := by
  obtain ⟨C,hC,hj⟩ := smear_bound H hR
  have hI : 0 < area d R := area_pos hR
  obtain ⟨j,hj'⟩ := pow_unbounded_of_one_lt (2*c*C*D/ε) (by norm_num : (1:ℝ) < 2)
  have hsmall : c * (C / (2:ℝ)^j * D) ≤ ε/2 := by
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ he).mp hj']
  filter_upwards [balanced_test H bal j hR (show 0 < (ε/2)/area d R by positivity)] with n hn
  rw [div_mul_cancel₀ _ hI.ne'] at hn
  have hest := sample_error (P n) (by positivity : 0 ≤ C / (2:ℝ)^j) (hm n) (hj j)
  have hab : |c * sample (P n) (tent R) - c * sample (P n) (smeared χ j R)| ≤ ε/2 := by
    rw [← mul_sub, abs_mul, abs_of_pos hc, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left hest hc.le).trans hsmall
  exact (abs_sub_le _ (c * sample (P n) (smeared χ j R)) _).trans
    ((add_le_add hab hn).trans_eq (add_halves ε))

/- The chart estimate 1 ≤ bias ≤ 2 on sites in a cap of radius at most h
suffices. This avoids taking a second limit in h for the site weights. -/
theorem weight_pair {B : ℝ} (hb : 1 ≤ B) (hb' : B ≤ 2) (s : ℝ) :
    B^s ≤ (2:ℝ)^|s| ∧ 1 ≤ (2:ℝ)^|s| * B^s := by
  have hb0 : 0 < B := zero_lt_one.trans_le hb
  have aux (t : ℝ) (ht : t ≤ |s|) : B^t ≤ (2:ℝ)^|s| :=
    (Real.rpow_le_rpow_of_exponent_le hb ht).trans
      (Real.rpow_le_rpow hb0.le hb' (abs_nonneg s))
  refine ⟨aux s (le_abs_self s), ?_⟩
  have hneg := aux (-s) (neg_le_abs s)
  rw [Real.rpow_neg hb0.le, inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hb0 s)] at hneg
  simpa only [mul_comm] using hneg

theorem sample_lower (P : Scene d s l u) {r : ℝ} (hr : P.h/2 < r) (hr' : r ≤ P.h) :
    sample P (tent (1/2)) * P.K ≤ (2:ℝ)^|s| * population P.x P.o r := by
  unfold sample population
  rw [sum_mul, mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : chord P.o (P.x i) ≤ r
  · have hclose := hi.trans (hr'.trans P.hh)
    have h₂ : chord P.o (P.x i) < 2 := hclose.trans_lt (by norm_num)
    have hw := (weight_pair (bias_one_le _ _) (P.site_close i hclose).1 s).1
    have ht : tent (1/2) (P.z i) ≤ 1 :=
      max_le zero_le_one ((sub_le_self _ (norm_nonneg _)).trans (by norm_num))
    rw [ite_eq_left hi, mul_one]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (P.m_nonneg i) ht) P.Kpos.le).trans ?_
    rw [Scene.m, ite_eq_left h₂, div_mul_cancel₀ _ P.Kpos.ne']
    exact hw
  · rw [ite_eq_right hi, mul_zero, Scene.m]
    split_ifs with hj
    · have hc : 1/2 ≤ ‖P.z i‖ := by
        have hgt : 1/2 ≤ chord P.o (P.x i) / P.h :=
          (le_div_iff₀ P.hc.1).mpr (by linarith)
        rw [P.chord_site i hj] at hgt
        exact hgt.trans (div_le_self (norm_nonneg _) (bias_one_le _ _))
      rw [tent_zero hc, mul_zero, zero_mul]
    · rw [zero_mul, zero_mul]

theorem sample_upper (P : Scene d s l u) {r : ℝ} (hr : r ≤ P.h) :
    population P.x P.o r ≤ (2:ℝ)^|s| * sample P (tent 3) * P.K := by
  unfold sample population
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun i _ => ?_
  have hM : 0 ≤ (2:ℝ)^|s| := by positivity
  by_cases hi : chord P.o (P.x i) ≤ r
  · have hclose := hi.trans (hr.trans P.hh)
    have h₂ : chord P.o (P.x i) < 2 := hclose.trans_lt (by norm_num)
    have hnorm : ‖P.z i‖ ≤ 2 := by
      have ha := (P.site_close i hclose).2
      have hb := (div_le_one P.hc.1).mpr (hi.trans hr)
      linarith only [ha,hb]
    have ht : 1 ≤ tent 3 (P.z i) := le_max_of_le_right (by linarith)
    have hw := (weight_pair (bias_one_le _ _) (P.site_close i hclose).1 s).2
    rw [ite_eq_left hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (P.m_nonneg i) ht) hM) P.Kpos.le)
    rw [Scene.m, ite_eq_left h₂, mul_assoc, div_mul_cancel₀ _ P.Kpos.ne']
    exact hw
  · rw [ite_eq_right hi]
    exact mul_nonneg (mul_nonneg hM (mul_nonneg (P.m_nonneg i) (tent_nn _ _))) P.Kpos.le

theorem cap_estimate (P : Scene d s l u) {r L U : ℝ}
    (hL : 0 < L) (hU : 0 < U) (hr : P.h/2 < r) (hr' : r ≤ P.h)
    (hlo : L ≤ sample P (tent (1/2))) (hhi : sample P (tent 3) ≤ U) :
    L / (2:ℝ)^|s| * ((P.N:ℝ)*r^d) ≤ population P.x P.o r ∧
    population P.x P.o r ≤ (2:ℝ)^|s| * U * 2^d * ((P.N:ℝ)*r^d) := by
  have hM : 0 < (2:ℝ)^|s| := by positivity
  have hr0 : 0 < r := (half_pos P.hc.1).trans hr
  have hK : (P.N:ℝ) * r^d ≤ P.K :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hr' _) (Nat.cast_nonneg _)
  have hK' : P.K ≤ (P.N:ℝ) * (2*r)^d :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ P.hc.1.le (by linarith only [hr]) _)
      (Nat.cast_nonneg _)
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hM, mul_comm (population _ _ _)]
    exact (mul_le_mul hlo hK (by positivity) (hL.le.trans hlo)).trans (sample_lower P hr hr')
  · refine (sample_upper P hr').trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hhi hM.le) hK'
      P.Kpos.le (mul_pos hM hU).le).trans_eq ?_
    rw [mul_pow]
    ring

theorem from_decay (χ : Window d) (H : Decay s χ) : Spatial s χ := by
  intro c b lo hi hc hb hlo hhi
  have hI : 0 < area d (1/2) := area_pos (by norm_num)
  have hJ : 0 < area d 3 := area_pos (by norm_num)
  let L := b * lo * area d (1/2) / 2 / c
  let U := 2 * b * hi * area d 3 / c
  have hL : 0 < L := by unfold L; positivity
  have hU : 0 < U := by unfold U; positivity
  refine ⟨L / (2:ℝ)^|s|, (2:ℝ)^|s| * U * 2^d, by positivity, by positivity, ?_⟩
  intro l u _ _ P _ hm bal hlam
  obtain ⟨D,_,ht⟩ := mass_tail hm
  have ha := sample_limit H hc ht bal (R := 1/2) (by norm_num)
    (show 0 < b*lo * area d (1/2) / 2 by positivity)
  have he := sample_limit H hc ht bal (R := 3) (by norm_num)
    (show 0 < b*hi * area d 3 by positivity)
  filter_upwards [ha,he,hlam] with n hn hn' hlam'
  intro r hr hr'
  refine cap_estimate (P n) hL hU hr hr' ?_ ?_
  · unfold L
    rw [div_le_iff₀ hc]
    have ha' := mul_le_mul_of_nonneg_left hlam'.1 (mul_pos hb hI).le
    linarith only [ha',(abs_le.mp hn).1]
  · unfold U
    rw [le_div_iff₀ hc]
    have he' := mul_le_mul_of_nonneg_left hlam'.2 (mul_pos hb hJ).le
    linarith only [he',(abs_le.mp hn').2]

end SpatialTests

/-- Section H uses the kernel bounds and mass normalization from Decay.
The terminal implication itself holds without restrictions on the exponent. -/
theorem spatial_general (_hd : 2 ≤ d) (_hs : -2 < s) (_hsd : s < (d:ℝ))
    (χ : Window d) (decay : Decay s χ) : Spatial s χ :=
  SpatialTests.from_decay χ decay

end PotentialRange
end

noncomputable section
open MeasureTheory

namespace PotentialRange

/-- The localized quadratic form and the positive background term. -/
def frEnergy {d : ℕ} (χ : Window d) (s a : ℝ) (f : Flat d → ℝ) (j : ℕ) (R : ℝ) : ℝ :=
  (1/2) * frForm (χ.A s j) (fun z => χ.cut R z * f z) +
    a * (∫ z, χ.cut R z ^ 2 * f z)

end PotentialRange
end

/-!
Uniform physical-space estimates used in the localization step.
Scaling the integrable weight on the whole space bounds its exterior mass.
-/

noncomputable section
open Filter Topology MeasureTheory
namespace PotentialRange
namespace UniformKernel
variable {d : ℕ} {s : ℝ}

theorem weight_int (hsd : s < (d:ℝ)) : Integrable (frWeight s : Flat d → ℝ) := by
  have hp : (Module.finrank ℝ (Flat d) : ℝ) < 2*(d:ℝ)-s := by
    rw [show Module.finrank ℝ (Flat d) = d by simp [Flat]]
    linarith
  unfold frWeight
  rw [show -2*(d:ℝ)+s = -(2*(d:ℝ)-s) by ring]
  exact integrable_one_add_norm hp

theorem weight_rescale (hsd : s < (d:ℝ)) {R : ℝ} (hR : 0 < R)
    {z : Flat d} (hz : R ≤ ‖z‖) :
    let p := -2*(d:ℝ)+s
    frWeight s z ≤ (2:ℝ)^(-p) * R^p * frWeight s (R⁻¹ • z) := by
  intro p
  have hp : p ≤ 0 := by unfold p; linarith [Nat.cast_nonneg (α := ℝ) d]
  have h : R / 2 * (1 + ‖R⁻¹ • z‖) ≤ 1 + ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), div_mul_eq_mul_div,
      mul_add, mul_inv_cancel_left₀ hR.ne']
    linarith only [hz]
  have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) h hp
  rw [Real.mul_rpow (by positivity) (by positivity), Real.div_rpow hR.le (by norm_num),
    div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), mul_comm (R^p)] at hpow
  exact hpow

theorem weight_tail (hsd : s < (d:ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      (∫ z in {z : Flat d | R ≤ ‖z‖}, frWeight s z) ≤ C * R^(s-(d:ℝ)) := by
  let p := -2*(d:ℝ)+s
  let w := (frWeight s : Flat d → ℝ)
  have hw := weight_int hsd
  have hn (z : Flat d) : 0 ≤ w z := by unfold w frWeight; positivity
  have hi : 0 ≤ ∫ z, w z := integral_nonneg hn
  refine ⟨1 + (2:ℝ)^(-p) * (∫ z, w z), by positivity, fun R hR => ?_⟩
  have hp := zero_lt_one.trans_le hR
  let g (z : Flat d) := (2:ℝ)^(-p) * R^p * w (R⁻¹ • z)
  have hg : Integrable g := (hw.comp_smul (inv_ne_zero hp.ne')).const_mul _
  calc
    _ ≤ ∫ z in {z : Flat d | R ≤ ‖z‖}, g z :=
      setIntegral_mono_on hw.integrableOn hg.integrableOn
        (measurableSet_le measurable_const measurable_norm) (fun _ hz => weight_rescale hsd hp hz)
    _ ≤ ∫ z, g z := setIntegral_le_integral hg (ae_of_all _ (fun z =>
      mul_nonneg (by positivity) (hn _)))
    _ = ((2:ℝ)^(-p) * (∫ z, w z)) * R^(s-(d:ℝ)) := by
      unfold g
      rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume w hp.le,
        show Module.finrank ℝ (Flat d) = d by simp [Flat], smul_eq_mul,
        show s-(d:ℝ) = p + (d:ℝ) by unfold p; ring,
        Real.rpow_add hp p (d:ℝ), Real.rpow_natCast]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

end UniformKernel

theorem uniform_A_tail {d : ℕ} {s : ℝ} (_hd : 2 ≤ d) (hsd : s < (d:ℝ))
    (χ : Window d) (hdec : Decay s χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (R : ℝ), 1 ≤ R →
      (∫ z in {z : Flat d | R ≤ ‖z‖}, |χ.A s j z|) ≤ C * R^(s-(d:ℝ)) := by
  obtain ⟨B,hB,hb⟩ := hdec.tailA
  obtain ⟨D,hD,ht⟩ := UniformKernel.weight_tail hsd
  refine ⟨B*D, mul_pos hB hD, fun j R hR => ?_⟩
  calc
    _ ≤ ∫ z in {z : Flat d | R ≤ ‖z‖}, B * frWeight s z :=
      setIntegral_mono_on (hdec.intA j).abs.integrableOn
        ((UniformKernel.weight_int hsd).const_mul B).integrableOn
        (measurableSet_le measurable_const measurable_norm) (fun z hz => hb j z (hR.trans hz))
    _ ≤ _ := by
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (ht R hR) hB.le

theorem uniform_env_int {d : ℕ} (_hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, Integrable (frEnv j : Flat d → ℝ) ∧
      (∫ z : Flat d, frEnv j z) ≤ C := by
  let q := 4*d + 10
  let g (z : Flat d) := (1 + ‖z‖)^(-(q:ℝ))
  have hf : Module.finrank ℝ (Flat d) = d := by simp [Flat]
  have hg : Integrable g := by
    apply integrable_one_add_norm
    rw [hf]
    exact_mod_cast (show d < q by unfold q; omega)
  have hn : 0 ≤ ∫ z, g z := integral_nonneg (fun z => by unfold g; positivity)
  refine ⟨1 + ∫ z, g z, by positivity, fun j => ?_⟩
  let a := (2:ℝ)^j
  have ha : 0 < a := by unfold a; positivity
  have he : (frEnv j : Flat d → ℝ) = fun z => a^d * g (a • z) := by
    funext z
    unfold g
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, Real.rpow_neg (by positivity),
      Real.rpow_natCast, ← div_eq_mul_inv]
    rfl
  rw [he]
  refine ⟨(hg.comp_smul ha.ne').const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume g a (hR := ha.le),
    hf, smul_eq_mul, mul_inv_cancel_left₀ (pow_ne_zero d ha.ne')]
  exact le_add_of_nonneg_left zero_le_one

namespace UniformKernel
variable {d : ℕ} {R M : ℝ}

theorem swap (a f : Flat d → ℝ) (z : Flat d) :
    frConv a f z = ∫ w, a w * f (z-w) := by
  unfold frConv
  rw [← integral_sub_left_eq_self (fun w => a (z-w) * f w) volume z]
  simp only [sub_sub_cancel]

theorem inner_cut (χ : Window d) (hR : 1 ≤ R) {z w : Flat d}
    (hz : z ∈ frBall d (2*R)) (hw : ‖w‖ < R) : χ.cut (4*R) (z-w) = 1 := by
  rw [frBall, Metric.mem_closedBall, dist_zero_right] at hz
  have hp : 0 < 4*R := by linarith
  apply χ.inner
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_eq_div,
    div_le_one hp]
  linarith only [norm_sub_le z w, hz, hw, hR]

theorem error_le (χ : Window d) (hR : 1 ≤ R) {a f : Flat d → ℝ}
    (ha : Integrable a) (hf : Measurable f) (hb : ∀ z, |f z| ≤ M)
    {z : Flat d} (hz : z ∈ frBall d (2*R)) :
    |frConv a (fun w => χ.cut (4*R) w * f w) z - frConv a f z| ≤
      (∫ w in {w : Flat d | R ≤ ‖w‖}, |a w|) * M := by
  have hm : Measurable (fun w => f (z-w)) :=
    hf.comp (measurable_const.sub measurable_id)
  have hχ : Measurable (fun w => χ.cut (4*R) (z-w)) := by
    unfold Window.cut
    exact χ.smooth.continuous.measurable.comp (by fun_prop)
  have hi : Integrable (fun w => a w * f (z-w)) :=
    ha.mul_bdd (c := M) hm.aestronglyMeasurable
      (ae_of_all _ (fun w => by rw [Real.norm_eq_abs]; exact hb _))
  have hi' : Integrable (fun w => a w * (χ.cut (4*R) (z-w) * f (z-w))) := by
    refine ha.mul_bdd (c := M) (hχ.mul hm).aestronglyMeasurable ?_
    filter_upwards with w
    simp only [Window.cut, Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (χ.nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (χ.bound _)).trans (hb _)
  let S := {w : Flat d | R ≤ ‖w‖}
  have hs : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  rw [swap, swap, ← integral_sub hi' hi, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ w, (S.indicator (fun u => |a u|)) w * M := by
      refine norm_integral_le_of_norm_le ((ha.abs.indicator hs).mul_const M) ?_
      filter_upwards with w
      by_cases hw : w ∈ S
      · rw [Set.indicator_of_mem hw, Real.norm_eq_abs, ← mul_sub, ← sub_one_mul,
          abs_mul, abs_mul]
        have ht : |χ.cut (4*R) (z-w) - 1| ≤ 1 :=
          abs_le.mpr ⟨by linarith only [show 0 ≤ χ.cut (4*R) (z-w) from χ.nonneg _],
            by linarith only [show χ.cut (4*R) (z-w) ≤ 1 from χ.bound _]⟩
        exact mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_left (abs_nonneg _) ht).trans (hb _)) (abs_nonneg _)
      · rw [Set.indicator_of_notMem hw, inner_cut χ hR hz (not_le.mp hw)]
        simp
    _ = _ := by rw [integral_mul_const, integral_indicator hs]

end UniformKernel

theorem replace_cutoff {d : ℕ} {s : ℝ} (hd : 2 ≤ d) (hsd : s < (d:ℝ))
    (χ : Window d) (hdec : Decay s χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (R M : ℝ), 1 ≤ R → 0 < M →
      ∀ f : Flat d → ℝ, Measurable f → (∀ z, |f z| ≤ M) → ∀ z ∈ frBall d (2*R),
        |frConv (χ.A s j) (fun w => χ.cut (4*R) w * f w) z - frConv (χ.A s j) f z| ≤
          C * M * R^(s-(d:ℝ)) := by
  obtain ⟨C,hC,h⟩ := uniform_A_tail hd hsd χ hdec
  refine ⟨C,hC,fun j R M hR hM f hf hb z hz => ?_⟩
  rw [mul_right_comm C M]
  exact (UniformKernel.error_le χ hR (hdec.intA j) hf hb hz).trans
    (mul_le_mul_of_nonneg_right (h j R hR) hM.le)

end PotentialRange
end

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PotentialRange
variable {d : ℕ}

private theorem contact_env_nonneg (j : ℕ) (z : Flat d) : 0 ≤ frEnv j z := by
  unfold frEnv
  positivity

/-- The exterior estimate is independent of the frequency index. -/
private theorem contact_env_far {R : ℝ} (hR : 1 ≤ R) (j : ℕ)
    {z w : Flat d} (hz : ‖z‖ ≤ 2*R) (hw : 4*R < ‖w‖) :
    frEnv j (z-w) ≤ (4:ℝ)^(4*d+10) / (1+‖w‖)^(4*d+10) := by
  have ht : ‖w‖ ≤ ‖z‖ + ‖z-w‖ := by simpa using norm_sub_le z (z-w)
  have he : 1 + ‖w‖ ≤ 4 * ‖z-w‖ := by linarith
  let a := (2:ℝ)^j
  have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
  have hp : 0 < a := zero_lt_one.trans_le ha
  have he' : a * (1+‖w‖) ≤ 4 * (1+a*‖z-w‖) := by
    linarith only [mul_le_mul_of_nonneg_left he hp.le]
  unfold frEnv
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ ha (show d ≤ 4*d+10 by omega)) (by positivity)).trans ?_
  rw [← mul_pow, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) he' _

variable {s l u : ℝ}

private theorem contact_bound (P : Scene d s l u) {R M B : ℝ} (hR : 1 ≤ R) (hM : 0 < M)
    (j : ℕ) (henv : Integrable (frEnv j : Flat d → ℝ)) (he : (∫ z : Flat d, frEnv j z) ≤ B) :
    (∫ z in frBall d (2*R), P.clip M z * P.avg (frEnv j) z) ≤
      M * (B * (∑ i, if ‖P.z i‖ ≤ 4*R then P.m i else 0) +
        volume.real (frBall d (2*R)) * ((4:ℝ)^(4*d+10) *
          ∑ i, P.m i / (1+‖P.z i‖)^(4*d+10))) := by
  let w (i : Fin P.N) := if ‖P.z i‖ ≤ 4*R then P.m i else 0
  let U (i : Fin P.N) (z : Flat d) := w i * frEnv j (z - P.z i)
  let L (z : Flat d) := ∑ i, U i z
  let D := (4:ℝ)^(4*d+10) * ∑ i, P.m i / (1+‖P.z i‖)^(4*d+10)
  have hw (i : Fin P.N) : 0 ≤ w i := by
    unfold w
    split
    · exact P.m_nonneg i
    · exact le_rfl
  have hi : ∀ i ∈ (univ : Finset (Fin P.N)), Integrable (U i) :=
    fun i _ => (henv.comp_sub_right (P.z i)).const_mul (w i)
  have hL : Integrable L := integrable_finsetSum univ hi
  have hpos (z : Flat d) : 0 ≤ L z :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (contact_env_nonneg j _)
  have hest : (∫ z in frBall d (2*R), L z) ≤ B * ∑ i, w i := by
    refine (setIntegral_le_integral hL (Eventually.of_forall hpos)).trans ?_
    unfold L
    rw [integral_finsetSum univ hi, mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold U
    rw [integral_const_mul, integral_sub_right_eq_self (frEnv j) (P.z i), mul_comm B]
    exact mul_le_mul_of_nonneg_left he (hw i)
  have hpt (z : Flat d) (hz : z ∈ frBall d (2*R)) : P.avg (frEnv j) z ≤ L z + D := by
    have hz' : ‖z‖ ≤ 2*R := by
      simpa only [frBall, Metric.mem_closedBall, dist_zero_right] using hz
    unfold Scene.avg L D
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    dsimp only [U, w]
    have hm := P.m_nonneg i
    split
    · exact le_add_of_nonneg_right (by positivity)
    · rename_i hfar
      rw [zero_mul, zero_add]
      refine (mul_le_mul_of_nonneg_left (contact_env_far hR j hz' (lt_of_not_ge hfar)) hm).trans ?_
      exact le_of_eq (by ring)
  have havg (z : Flat d) : 0 ≤ P.avg (frEnv j) z :=
    sum_nonneg fun i _ => mul_nonneg (P.m_nonneg i) (contact_env_nonneg j _)
  have hl : IntegrableOn L (frBall d (2*R)) := hL.integrableOn
  have hd : IntegrableOn (fun _ : Flat d => D) (frBall d (2*R)) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have hmaj : IntegrableOn (fun z => M * (L z + D)) (frBall d (2*R)) :=
    (hl.add hd).const_mul M
  calc
    _ ≤ ∫ z in frBall d (2*R), M * (L z + D) := by
      apply integral_mono_of_nonneg _ hmaj
      · filter_upwards [ae_restrict_mem (show MeasurableSet (frBall d (2*R)) from
          measurableSet_closedBall)] with z hz
        exact (mul_le_mul_of_nonneg_right
          (show P.clip M z ≤ M from max_le hM.le (min_le_left _ _)) (havg z)).trans
            (mul_le_mul_of_nonneg_left (hpt z hz) hM.le)
      · exact Eventually.of_forall fun z => mul_nonneg (le_max_left _ _) (havg z)
    _ ≤ _ := by
      rw [integral_const_mul, integral_add hl hd, setIntegral_const, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add hest le_rfl) hM.le

/-- A coarse polynomial growth estimate, uniform in the scene and frequency. -/
theorem uniform_contact {P : ℕ → Scene d s l u} (hd : 2 ≤ d) (hm : MassBounds P)
    {M : ℝ} (hM : 0 < M)
    (henv : ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, Integrable (frEnv j : Flat d → ℝ) ∧
      (∫ z : Flat d, frEnv j z) ≤ C) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n j : ℕ) (R : ℝ), 1 ≤ R →
      (∫ z in frBall d (2*R), (P n).clip M z * (P n).avg (frEnv j) z) ≤ C * R^(2*d) := by
  obtain ⟨D, hD, hmass⟩ := hm
  obtain ⟨B, hB, he⟩ := henv
  let _ : NeZero d := ⟨by omega⟩
  let V := volume.real (Metric.ball (0 : Flat d) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨M * (B * D * 4^(2*d) + 2^d * V * (4^(4*d+10) * D)), by positivity, ?_⟩
  intro n j R hR
  have hr := zero_lt_one.trans_le hR
  have hv : volume.real (frBall d (2*R)) = (2*R)^d * V := by
    unfold frBall V
    rw [Measure.addHaar_real_closedBall volume _ (by positivity), finrank_euclideanSpace_fin]
  refine (contact_bound (P n) hR hM j (he j).1 (he j).2).trans ?_
  rw [hv]
  calc
    _ ≤ M * (B * (D * (4*R)^(2*d)) +
          (2*R)^d * V * (4^(4*d+10) * D)) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left ((hmass n).1 _ (by linarith)) hB.le)
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hmass n).2 (by positivity)) (by positivity))) hM.le
    _ ≤ M * (B * (D * (4*R)^(2*d)) +
          (2^d * R^(2*d)) * V * (4^(4*d+10) * D)) := by
      rw [mul_pow 2 R]
      gcongr
      omega
    _ = _ := by rw [mul_pow 4 R]; ring

end PotentialRange
end

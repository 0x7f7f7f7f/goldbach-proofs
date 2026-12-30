import Conjectures.EdgePublic.GeoPotentialRangeGeometry.RangeAPI
import Conjectures.EdgePublic.GeoPotentialRangeGeometry.Core
import Conjectures.EdgePublic.GeoPotentialRangeGeometry.ClipBounds

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PotentialRange.Contact
variable {d : ℕ} {s q r t : ℝ}

/-- A normalized integrable majorant. Its mass is independent of radius and center. -/
def base (q : ℝ) (x : Flat d) : ℝ :=
  (frBall d 1).indicator (fun v => ‖v‖^(-q)) x

def profile (q r : ℝ) (a z : Flat d) : ℝ :=
  base q (r⁻¹ • (z-a)) / r^d

def mass (d : ℕ) (q : ℝ) : ℝ := ∫ z : Flat d, base q z

theorem base_nn (q : ℝ) (x : Flat d) : 0 ≤ base q x :=
  Set.indicator_nonneg (fun _ _ => by positivity) _

theorem profile_nn (q : ℝ) (hr : 0 < r) (a z : Flat d) :
    0 ≤ profile q r a z := div_nonneg (base_nn _ _) (by positivity)

theorem mass_nn (d : ℕ) (q : ℝ) : 0 ≤ mass d q := integral_nonneg (base_nn q)

theorem profile_value (q : ℝ) (hr : 0 < r) {a z : Flat d} (ht : ‖z-a‖ ≤ r) :
    profile q r a z = (‖z-a‖ / r)^(-q) / r^d := by
  have he : ‖r⁻¹ • (z-a)‖ = ‖z-a‖ / r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), div_eq_inv_mul]
  have hm : r⁻¹ • (z-a) ∈ frBall d 1 := by
    rw [frBall, Metric.mem_closedBall, dist_zero_right, he]
    exact (div_le_one hr).mpr ht
  rw [profile, base, Set.indicator_of_mem hm, he]

theorem profile_int (hd : 2 ≤ d) (hq : q < (d:ℝ)) (hr : 0 < r) (a : Flat d) :
    Integrable (profile q r a) := by
  have hf : LocallyIntegrable (fun v : Flat d => ‖v‖^(-q)) volume := by
    refine locallyIntegrable_of_norm_le_rpow (C := (1:ℝ)) (α := q) ?_ ?_ ?_
      (Measurable.aestronglyMeasurable (by fun_prop))
    · simpa [Flat] using (show 1 ≤ d by omega)
    · simpa [Flat] using hq
    · exact Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul]
  have hb : Integrable (base (d := d) q) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (hf.integrableOn_isCompact (isCompact_closedBall 0 1))
  unfold profile
  simpa only [sub_eq_add_neg] using
    (((hb.comp_smul (inv_ne_zero hr.ne')).comp_add_right (-a)).div_const (r^d))

theorem profile_mass (q : ℝ) (hr : 0 < r) (a : Flat d) :
    (∫ z, profile q r a z) = mass d q := by
  simp only [profile, sub_eq_add_neg]
  rw [integral_div, integral_add_right_eq_self (fun z : Flat d => base q (r⁻¹ • z)) (-a),
    Measure.integral_comp_inv_smul_of_nonneg volume (base q) hr.le, smul_eq_mul]
  simp only [Flat, finrank_euclideanSpace, Fintype.card_fin]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ hr.ne')

def packet (J : ℕ) (v : Flat d) : ℝ := ∑ j ∈ range J, frEnv j v

def cap (d J : ℕ) : ℝ := ∑ j ∈ range J, ((2:ℝ)^j)^d

theorem packet_nn (J : ℕ) (v : Flat d) : 0 ≤ packet J v := by
  unfold packet frEnv
  exact sum_nonneg fun _ _ => by positivity

theorem packet_cap (J : ℕ) (v : Flat d) : packet J v ≤ cap d J := by
  refine sum_le_sum fun j _ => ?_
  unfold frEnv
  exact div_le_self (by positivity) (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))

private theorem packet_term (hd : 2 ≤ d) (ht : 0 < t) (j : ℕ) :
    (((2:ℝ)^j)^d / (1+(2:ℝ)^j*t)^(4*d+10)) * t^d * (1+t)^(3*d) ≤
    2/(1+(2:ℝ)^j*t) - 2/(1+(2:ℝ)^(j+1)*t) := by
  let a := (2:ℝ)^j*t
  have ha : 0 < a := by unfold a; positivity
  have hta : t ≤ a := le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num))
  have h1 : 1 ≤ 1+a := by linarith
  have hsmall : a^d ≤ a*(1+a)^d := by
    calc
      _ = a*a^(d-1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      _ ≤ a*(1+a)^d := by
        exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ ha.le (by linarith) _).trans
          (pow_le_pow_right₀ h1 (by omega))) ha.le
  rw [div_mul_eq_mul_div, ← mul_pow, div_mul_eq_mul_div, pow_succ _ j,
    show (2:ℝ)^j*2*t = 2*a by unfold a; ring]
  change a^d * (1+t)^(3*d) / (1+a)^(4*d+10) ≤ 2/(1+a)-2/(1+2*a)
  calc
    _ ≤ a / (1+a)^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ ≤ a*(1+a)^d * (1+a)^(3*d) * (1+a)^2 := by gcongr
        _ = a*(1+a)^(d+3*d+2) := by rw [pow_add, pow_add]; ring
        _ ≤ a*(1+a)^(4*d+10) := by gcongr <;> omega
    _ ≤ _ := by
      field_simp
      nlinarith

/-- A telescoping bound simultaneously controls the singularity and the tail. -/
theorem packet_decay (hd : 2 ≤ d) (J : ℕ) {v : Flat d} (hv : 0 < ‖v‖) :
    packet J v * ‖v‖^d * (1+‖v‖)^(3*d) ≤ 2 := by
  let f := fun j : ℕ => 2/(1+(2:ℝ)^j*‖v‖)
  unfold packet frEnv
  rw [sum_mul, sum_mul]
  calc
    _ ≤ ∑ j ∈ range J, (f j - f (j+1)) := sum_le_sum fun j _ => packet_term hd hv j
    _ = f 0 - f J := sum_range_sub' f _
    _ ≤ 2 := by
      apply le_trans (sub_le_self _ (by unfold f; positivity))
      exact div_le_self (by norm_num) (le_add_of_nonneg_right (by positivity))

theorem packet_local (hd : 2 ≤ d) (J : ℕ) {v : Flat d} (hv : 0 < ‖v‖) :
    packet J v * ‖v‖^d ≤ 2 :=
  (le_mul_of_one_le_right (mul_nonneg (packet_nn _ _) (by positivity))
    (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg v)))).trans (packet_decay hd J hv)

theorem packet_profile (hd : 2 ≤ d) (hq : (d:ℝ)-1 ≤ q) (J : ℕ)
    (hr : 0 < r) {a z : Flat d} (ht : 0 < ‖z-a‖) (htr : ‖z-a‖ ≤ r) :
    packet J (z-a) * (‖z-a‖ / r) ≤ 2 * profile q r a z := by
  rw [profile_value q hr htr]
  have hx := div_pos ht hr
  calc
    _ ≤ (2/‖z-a‖^d) * (‖z-a‖ / r) :=
      mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr (packet_local hd _ ht)) hx.le
    _ = 2 * ((‖z-a‖ / r)^((1:ℝ)-d) / r^d) := by
      rw [Real.rpow_sub hx, Real.rpow_one, Real.rpow_natCast, div_pow]
      field_simp
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity))
        (by norm_num)
      exact Real.rpow_le_rpow_of_exponent_ge hx ((div_le_one hr).mpr htr) (by linarith)

end PotentialRange.Contact
end

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PotentialRange.Contact
variable {d : ℕ} {s q r D B A : ℝ}

theorem kernel_change (s : ℝ) (hr : 0 < r) (hD : 0 < D) :
    kernel s D - kernel s r = r^(-s) * (kernel s (D/r) - kernel s 1) := by
  unfold kernel
  split_ifs with hs h0
  · rw [Real.div_rpow hD.le hr.le, Real.one_rpow]
    field_simp
  · subst s
    rw [Real.log_div hD.ne' hr.ne']
    simp
    ring
  · rw [Real.div_rpow hD.le hr.le, Real.one_rpow]
    field_simp

theorem kernel_far (s : ℝ) (hD : 1 ≤ D) : kernel s D ≤ kernel s 1 := by
  unfold kernel
  split_ifs with hs h0
  · rw [Real.one_rpow]
    exact Real.rpow_le_one_of_one_le_of_nonpos hD (neg_nonpos.mpr hs.le)
  · simp [Real.log_nonneg hD]
  · rw [Real.one_rpow, neg_le_neg_iff]
    exact Real.one_le_rpow hD (by linarith)

theorem kernel_close (hsq : s ≤ q) (h1 : 1 ≤ q) (hD : 0 < D) (hD1 : D ≤ 1) :
    kernel s D ≤ D^(-q) := by
  unfold kernel
  split_ifs with hs h0
  · exact Real.rpow_le_rpow_of_exponent_ge hD hD1 (neg_le_neg hsq)
  · rw [← Real.log_inv]
    refine (Real.log_le_sub_one_of_pos (inv_pos.mpr hD)).trans ?_
    refine (sub_le_self _ zero_le_one).trans ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hD hD1 (by linarith)
  · exact (neg_nonpos.mpr (Real.rpow_nonneg hD.le _)).trans (Real.rpow_nonneg hD.le _)

theorem kernel_lip (s : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ D : ℝ, 1/2 ≤ D → D ≤ 1 →
      kernel s D - kernel s 1 ≤ A * (1-D) := by
  have hn : ∀ x ∈ Set.Icc ((1:ℝ)/2) 1, id x ≠ 0 :=
    fun x hx => ne_of_gt (lt_of_lt_of_le (by norm_num) hx.1)
  have hc : ContDiffOn ℝ 1 (kernel s) (Set.Icc (1/2) 1) := by
    change ContDiffOn ℝ 1 (fun x => kernel s x) _
    unfold kernel
    split_ifs
    · exact contDiffOn_id.rpow_const_of_ne hn
    · exact (contDiffOn_id.log hn).neg
    · exact (contDiffOn_id.rpow_const_of_ne hn).neg
  obtain ⟨K, hK⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine ⟨(K:ℝ)+1, by positivity, fun D hD hD1 => ?_⟩
  have he := hK.dist_le_mul D ⟨hD,hD1⟩ 1 (by constructor <;> norm_num)
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm D 1, abs_of_nonneg (sub_nonneg.mpr hD1)] at he
  exact (le_abs_self _).trans (he.trans
    (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hD1)))

/-- If the new distance is small in relation to the old one, the power
profile absorbs the entire increment, including a possible logarithm. -/
theorem kernel_bump (hsq : s ≤ q) (h1 : 1 ≤ q) (hr : 0 < r) (hD : 0 < D)
    (hDr : D ≤ r) :
    kernel s D - kernel s r ≤ r^(-s) * (2 * (D/r)^(-q)) := by
  rw [kernel_change s hr hD]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hk : -1 ≤ kernel s 1 := by unfold kernel; split_ifs <;> simp
  have hx := div_pos hD hr
  have h := (div_le_one hr).mpr hDr
  have hp : 1 ≤ (D/r)^(-q) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx h (by linarith)
  linarith [kernel_close hsq h1 hx h]

def bump (q A B r : ℝ) (a b z : Flat d) : ℝ :=
  (2*A) * profile q r a z + (4*2^d*B^d) * profile q (B*r) b z

theorem bump_int (hd : 2 ≤ d) (hq : q < (d:ℝ)) (A : ℝ) (hB : 0 < B)
    (hr : 0 < r) (a b : Flat d) : Integrable (bump q A B r a b) :=
  ((profile_int hd hq hr a).const_mul _).add
    ((profile_int hd hq (mul_pos hB hr) b).const_mul _)

theorem bump_mass (q A : ℝ) (hB : 0 < B) (hr : 0 < r) (a b : Flat d)
    (hd : 2 ≤ d) (hq : q < (d:ℝ)) :
    (∫ z, bump q A B r a b z) = (2*A+4*2^d*B^d)*mass d q := by
  unfold bump
  rw [integral_add ((profile_int hd hq hr a).const_mul _)
    ((profile_int hd hq (mul_pos hB hr) b).const_mul _), integral_const_mul,
    integral_const_mul, profile_mass q hr, profile_mass q (mul_pos hB hr), add_mul]

theorem bump_nn (q : ℝ) (hA : 0 < A) (hB : 0 < B) (hr : 0 < r) (a b z : Flat d) :
    0 ≤ bump q A B r a b z := by
  exact add_nonneg (mul_nonneg (by positivity) (profile_nn q hr _ _))
    (mul_nonneg (by positivity) (profile_nn q (mul_pos hB hr) _ _))

private theorem pair_far (hd : 2 ≤ d) (hsq : s ≤ q) (h1 : 1 ≤ q)
    (hr : 0 < r) (hD : 0 < D) (hDr : D ≤ r) (hB : 0 < B) (J : ℕ)
    {a b z : Flat d} (hrz : r ≤ 2*‖z-a‖) (hwb : 0 < ‖z-b‖) (hw : ‖z-b‖ ≤ B*D) :
    packet J (z-a) * (kernel s D - kernel s r) ≤
      r^(-s)*((4*2^d*B^d) * profile q (B*r) b z) := by
  have ht : 0 < ‖z-a‖ := by linarith
  have hBr := mul_pos hB hr
  have hm : packet J (z-a) ≤ 2*2^d / r^d := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ packet J (z-a) * (2*‖z-a‖)^d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrz _) (packet_nn _ _)
      _ = packet J (z-a) * ‖z-a‖^d * 2^d := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (packet_local hd _ ht) (by positivity)
  have hx : ‖z-b‖ / (B*r) ≤ D/r := by
    rw [div_le_div_iff₀ hBr hr]
    exact (mul_le_mul_of_nonneg_right hw hr.le).trans_eq (by ring)
  have he := Real.rpow_le_rpow_of_nonpos (div_pos hwb hBr) hx (show -q ≤ 0 by linarith)
  rw [profile_value q hBr (hw.trans (mul_le_mul_of_nonneg_left hDr hB.le))]
  calc
    _ ≤ packet J (z-a) * (r^(-s) * (2 * (D/r)^(-q))) :=
      mul_le_mul_of_nonneg_left (kernel_bump hsq h1 hr hD hDr) (packet_nn _ _)
    _ ≤ (2*2^d / r^d) * (r^(-s) * (2 * (‖z-b‖ / (B*r))^(-q))) := by
      exact mul_le_mul hm (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left he (by norm_num)) (by positivity)) (by positivity)
        (by positivity)
    _ = _ := by rw [mul_pow]; field_simp; ring

theorem pair_bound (hd : 2 ≤ d) (hsq : s ≤ q) (hdq : (d:ℝ)-1 ≤ q)
    (hA : 0 < A) (hLip : ∀ x : ℝ, 1/2 ≤ x → x ≤ 1 →
      kernel s x - kernel s 1 ≤ A*(1-x))
    (hr : 0 < r) (hD : 0 < D) (hB : 0 < B) (J : ℕ)
    {a b z : Flat d} (ht : 0 < ‖z-a‖) (hrz : r ≤ D+‖z-a‖)
    (hwb : 0 < ‖z-b‖) (hw : ‖z-b‖ ≤ B*D) :
    packet J (z-a) * (kernel s D - kernel s r) ≤ r^(-s) * bump q A B r a b z := by
  have h1 : 1 ≤ q := by linarith [show (2:ℝ) ≤ d by exact_mod_cast hd]
  rcases le_total r D with hDr | hDr
  · rw [kernel_change s hr hD]
    have hx := kernel_far s ((one_le_div hr).mpr hDr)
    exact (mul_nonpos_of_nonneg_of_nonpos (packet_nn _ _)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx))).trans
      (mul_nonneg (by positivity) (bump_nn q hA hB hr a b z))
  rcases le_total r (2*‖z-a‖) with hr2 | hr2
  · refine (pair_far hd hsq h1 hr hD hDr hB J hr2 hwb hw).trans ?_
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (mul_nonneg (by positivity) (profile_nn _ hr _ _))) (by positivity)
  have hx := hLip (D/r) ((le_div_iff₀ hr).mpr (by linarith)) ((div_le_one hr).mpr hDr)
  have hy : 1-D/r ≤ ‖z-a‖/r := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hr]
    linarith
  rw [kernel_change s hr hD]
  calc
    _ ≤ packet J (z-a) * (r^(-s)*(A*(‖z-a‖/r))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hx.trans (mul_le_mul_of_nonneg_left hy hA.le)) (by positivity)) (packet_nn _ _)
    _ = r^(-s)*(A*(packet J (z-a)*(‖z-a‖/r))) := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (mul_le_mul_of_nonneg_left (packet_profile hd hdq J hr ht (by linarith)) hA.le).trans ?_
      rw [← mul_assoc, mul_comm A]
      exact le_add_of_nonneg_right
        (mul_nonneg (by positivity) (profile_nn _ (mul_pos hB hr) _ _))

end PotentialRange.Contact
end

noncomputable section
open Finset Filter Topology
namespace PotentialRange

/- Finite cutoff indices j and geometrically expanding windows k. The data n
are sent to infinity only after fixing finitely many frequencies and windows. -/
theorem finite_contact_iteration (w : ℕ → ℝ) (u v : ℕ → ℕ → ℕ → ℝ) {B : ℝ}
    (hw : ∀ n, 0 ≤ w n) (lower : ∀ n j, w n ≤ u n j 0)
    (growth : ∀ j, ∃ G : ℝ, ∀ n k, u n j k ≤ G)
    (bound : ∀ n j k, v n j k ≤ B)
    (step : ∀ j k, ∀ᶠ n in atTop, u n j k ≤ v n j k + (1/2)*u n j (k+1))
    (contact : ∀ k, ∃ C : ℝ, ∀ J : ℕ, ∀ᶠ n in atTop, (∑ j ∈ range J, v n j k) ≤ C) :
    Tendsto w atTop (𝓝 0) := by
  let q := (1:ℝ)/2
  have ht (a : ℝ) : Tendsto (fun m : ℕ => q^m * a) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num [q] : 0 ≤ q)
      (by norm_num [q])).mul_const a
  let D := 2*B+1
  have uniform (j k : ℕ) : ∀ᶠ n in atTop, u n j k ≤ D := by
    obtain ⟨G,hg⟩ := growth j
    have aux (m k : ℕ) : ∀ᶠ n in atTop, u n j k ≤ 2*B + q^m*(G-2*B) := by
      induction m generalizing k with
      | zero =>
        refine Eventually.of_forall fun n => ?_
        rw [pow_zero, one_mul]
        linarith only [hg n k]
      | succ m ih =>
        filter_upwards [step j k, ih (k+1)] with n hn hn'
        rw [pow_succ]
        unfold q at *
        linarith only [hn, hn', bound n j k]
    obtain ⟨m,hm⟩ := ((ht (G-2*B)).eventually_lt_const zero_lt_one).exists
    filter_upwards [aux m k] with n hn
    unfold D
    linarith only [hn,hm]
  have averaged (m k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ J in atTop, ∀ᶠ n in atTop,
        (∑ j ∈ range J, u n j k) ≤ (J:ℝ) * (q^m * D + δ) := by
    induction m generalizing k with
    | zero =>
      refine Eventually.of_forall fun J => ?_
      have hu : ∀ᶠ n in atTop, ∀ j ∈ range J, u n j k ≤ D :=
        (eventually_all_finset _).mpr (fun j _ => uniform j k)
      filter_upwards [hu] with n hn
      have hsum := sum_le_sum hn
      simp only [sum_const, card_range, nsmul_eq_mul] at hsum
      rw [pow_zero, one_mul]
      exact hsum.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ.le) (Nat.cast_nonneg J))
    | succ m ih =>
      obtain ⟨T,hT⟩ := contact k
      have hlarge : ∀ᶠ J : ℕ in atTop, T ≤ (J:ℝ)*(δ/2) :=
        (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < δ/2)).eventually
          (eventually_ge_atTop T)
      filter_upwards [ih (k+1), hlarge] with J hJ hJ'
      have hs : ∀ᶠ n in atTop, ∀ j ∈ range J,
          u n j k ≤ v n j k + (1/2)*u n j (k+1) :=
        (eventually_all_finset _).mpr (fun j _ => step j k)
      filter_upwards [hs, hJ, hT J] with n hn hn' hn''
      have hsum := sum_le_sum hn
      rw [sum_add_distrib, ← mul_sum] at hsum
      rw [pow_succ]
      unfold q at *
      linarith only [hsum, hn', hn'', hJ']
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨m,hm⟩ := ((ht D).eventually_lt_const (by linarith : 0 < ε/2)).exists
  obtain ⟨J,hJ,hp⟩ := ((averaged m 0 (ε/2) (by linarith)).and (eventually_gt_atTop 0)).exists
  filter_upwards [hJ] with n hn
  have hsum := sum_le_sum (s := range J) (fun j _ => lower n j)
  simp only [sum_const, card_range, nsmul_eq_mul] at hsum
  have hw' := le_of_mul_le_mul_left (hsum.trans hn) (by exact_mod_cast hp : 0 < (J:ℝ))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hw n)]
  linarith only [hm,hw']

theorem scale_contact_iteration {p : ℕ} (w : ℕ → ℝ)
    (E V : ℕ → ℕ → ℝ → ℝ) {a B R : ℝ} (ha : 0 < a) (hr : 1 ≤ R)
    (hw : ∀ n, 0 ≤ w n) (lower : ∀ n j, a*w n ≤ E n j R)
    (growth : ∀ j, ∃ G : ℝ, ∀ n T, R ≤ T → E n j T ≤ G * T^p)
    (bound : ∀ n j T, R ≤ T → V n j T ≤ B * T^p)
    (step : ∀ j T, R ≤ T → ∀ᶠ n in atTop,
        E n j T ≤ V n j T + (1/(2*4^p))*E n j (4*T))
    (contact : ∀ T, R ≤ T → ∃ C : ℝ, ∀ J : ℕ, ∀ᶠ n in atTop, (∑ j ∈ range J, V n j T) ≤ C) :
    Tendsto w atTop (𝓝 0) := by
  let T (k : ℕ) := (4:ℝ)^k * R
  have hR := zero_lt_one.trans_le hr
  have ht (k : ℕ) : R ≤ T k :=
    le_mul_of_one_le_left hR.le (one_le_pow₀ (by norm_num))
  have hp (k : ℕ) : 0 < T k ^ p := pow_pos (hR.trans_le (ht k)) _
  let u (n j k : ℕ) := E n j (T k) / (T k)^p
  let v (n j k : ℕ) := V n j (T k) / (T k)^p
  have hv : Tendsto (fun n => a*w n/R^p) atTop (𝓝 0) := by
    apply finite_contact_iteration _ u v (B := B)
    · intro n
      exact div_nonneg (mul_nonneg ha.le (hw n)) (by positivity)
    · intro n j
      simpa only [u, T, pow_zero, one_mul] using div_le_div_of_nonneg_right
        (lower n j) (show 0 ≤ R^p by positivity)
    · intro j
      obtain ⟨G,hG⟩ := growth j
      exact ⟨G, fun n k => (div_le_iff₀ (hp k)).mpr (hG n _ (ht k))⟩
    · intro n j k
      exact (div_le_iff₀ (hp k)).mpr (bound n j _ (ht k))
    · intro j k
      filter_upwards [step j _ (ht k)] with n hn
      unfold u v
      rw [show T (k+1) = 4*T k by unfold T; rw [pow_succ]; ring]
      refine (div_le_div_of_nonneg_right hn (hp k).le).trans (le_of_eq ?_)
      rw [mul_pow]
      ring
    · intro k
      obtain ⟨C,hC⟩ := contact _ (ht k)
      refine ⟨C / (T k)^p, fun J => ?_⟩
      filter_upwards [hC J] with n hn
      unfold v
      rw [← sum_div]
      exact div_le_div_of_nonneg_right hn (hp k).le
  have ht' := (hv.mul_const (R^p)).div_const a
  have he : (fun n => a*w n / R^p * R^p / a) = w := by
    funext n
    field_simp
  rw [he, zero_mul, zero_div] at ht'
  exact ht'

end PotentialRange
end

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PotentialRange.Contact
variable {d : ℕ} {s l u R L : ℝ} {J : ℕ}

def links (P : Scene d s l u) (L : ℝ) (i : Fin P.N) :=
  (closeSites P.x (P.x i) P.h L).erase i

def sep (P : Scene d s l u) (i j : Fin P.N) : ℝ := chord (P.x i) (P.x j) / P.h

def dst (P : Scene d s l u) (i : Fin P.N) (z : Flat d) : ℝ :=
  chord (P.chart.act z) (P.x i) / P.h

def field (P : Scene d s l u) (L : ℝ) (i : Fin P.N) :=
  rayField s P.h L P.a P.x (P.x i)

def funds (P : Scene d s l u) (L : ℝ) (i : Fin P.N) :=
  budget s P.h L d P.N P.o (P.x i)

/-- Constants fixed before choosing a packet length or a scene. -/
structure Data (d : ℕ) (s l u : ℝ) where
  hd : 2 ≤ d
  hs : -2 < s
  q : ℝ
  hsq : s ≤ q
  hdq : (d:ℝ)-1 ≤ q
  hq : q < (d:ℝ)
  h₀ : ℝ
  hh : 0 < h₀
  L : ℝ
  hL : 1 ≤ L
  A : ℝ
  hA : 0 < A
  hLip : ∀ x : ℝ, 1/2 ≤ x → x ≤ 1 → kernel s x - kernel s 1 ≤ A*(1-x)
  C : ℝ
  hC : 0 < C
  U : ℝ
  hU : 0 < U
  move : ∀ P : Scene d s l u, P.h ≤ h₀ → ∀ i, ∀ z, dst P i z ≤ 1 →
    |field P L i (P.chart.act z) - field P L i (P.x i)| ≤ C * funds P L i * dst P i z
  total : ∀ P : Scene d s l u, P.h ≤ h₀ → ∀ i,
    (∑ j ∈ links P L i, (sep P i j)^(-s)) ≤ U * funds P L i

theorem data_exists (hd : 2 ≤ d) (hs : -2 < s) (hsd : s < (d:ℝ))
    (hu : 0 < u) (transport : CapTransport d s l u) : Nonempty (Data d s l u) := by
  obtain ⟨h₀,L,C,hh,hL,hC,H⟩ := transport
  obtain ⟨A,hA,hLip⟩ := kernel_lip s
  obtain ⟨U,hU,T⟩ := neighbor_budget (d := d) (s := s) (l := l) hu hL hC
  refine ⟨⟨hd,hs,max s ((d:ℝ)-1),le_max_left _ _,le_max_right _ _,max_lt hsd (by linarith),
    h₀,hh,L,hL,A,hA,hLip,C,hC,U,hU,?_,?_⟩⟩
  · intro P hc i z hz
    have ht := (H P.hn P.hb P.hc hc P.ho P.ha (P.x i) (P.hb.1.1 i)).2
      (P.chart.act z) (P.chart.unit z)
    rw [chord_symm (P.x i)] at ht
    exact ht hz
  · intro P hc i
    have ht := (H P.hn P.hb P.hc hc P.ho P.ha (P.x i) (P.hb.1.1 i)).1
    refine le_trans ?_ (T P i ht)
    let S := closeSites P.x (P.x i) P.h (L+1)
    have hs' : links P L i ⊆ S := by
      intro j hj
      obtain ⟨_,hj'⟩ := mem_erase.mp hj
      simp only [S, closeSites, mem_filter, mem_univ, true_and] at hj' ⊢
      linarith
    calc
      _ ≤ ∑ j ∈ S, (sep P i j)^(-s) := by
        refine sum_le_sum_of_subset_of_nonneg hs' fun j _ _ => ?_
        exact Real.rpow_nonneg (div_nonneg (chord_nn _ _) P.hc.1.le) _
      _ ≤ _ := sum_le_sum fun _ _ => le_add_of_nonneg_right (le_max_left _ _)

variable {P : Scene d s l u} {i j : Fin P.N} {z : Flat d} {X : Data d s l u}

structure Ready (X : Data d s l u) (P : Scene d s l u) (R : ℝ) (J : ℕ) : Prop where
  hR : 1 ≤ R
  small : P.h ≤ X.h₀
  zoom : (R+1+32*X.L)*P.h ≤ 1
  extra : penalty s (X.L+(R+1)) ≤ P.K
  self : cap d J * (penalty s (R+1)+1) ≤ P.K

theorem ready_eventually (X : Data d s l u) {Q : ℕ → Scene d s l u}
    (hQ : Crash Q) (hR : 1 ≤ R) (J : ℕ) : ∀ᶠ n in atTop, Ready X (Q n) R J := by
  have hz : Tendsto (fun n => (R+1+32*X.L)*(Q n).h) atTop (𝓝 0) := by
    simpa using hQ.1.const_mul (R+1+32*X.L)
  filter_upwards [hQ.1.eventually (ge_mem_nhds X.hh), hz.eventually (ge_mem_nhds zero_lt_one),
    hQ.2.eventually (eventually_ge_atTop (penalty s (X.L+(R+1)))),
    hQ.2.eventually (eventually_ge_atTop (cap d J*(penalty s (R+1)+1)))] with n h₁ h₂ h₃ h₄
  exact ⟨hR,h₁,h₂,h₃,h₄⟩

structure Site (P : Scene d s l u) (R : ℝ) (i : Fin P.N) : Prop where
  live : chord P.o (P.x i) < 2
  bound : ‖P.z i‖ ≤ R+1

theorem site_dist (hi : Site P R i) : chord P.o (P.x i)/P.h ≤ R+1 := by
  rw [P.chord_site i hi.live]
  exact (div_le_self (norm_nonneg _) (bias_one_le _ _)).trans hi.bound

theorem site_funds (h : Ready X P R J) (hi : Site P R i) :
    funds P X.L i ≤ 2*P.K := by
  have he := penalty_le s
    (add_nonneg (zero_le_one.trans X.hL) (div_nonneg (chord_nn P.o (P.x i)) P.hc.1.le))
    (show X.L+chord P.o (P.x i)/P.h ≤ X.L+(R+1) by linarith [site_dist hi])
  change P.K + _ ≤ _
  linarith [h.extra]

theorem link_sep (X : Data d s l u) (hj : j ∈ links P X.L i) :
    0 < sep P i j := by
  have hne := (mem_erase.mp hj).1.symm
  exact div_pos (chord_pos ((minimizer_injective X.hd X.hs P.hb).ne hne)) P.hc.1

theorem close_site (h : Ready X P R J) (hi : Site P R i)
    (hj : sep P i j ≤ 32*X.L) : chord P.o (P.x j) ≤ 1 := by
  have hc : chord P.o (P.x j)/P.h ≤ R+1+32*X.L :=
    (scale_triangle _ _ _ P.hc.1).trans (add_le_add (site_dist hi) hj)
  exact ((div_le_iff₀ P.hc.1).mp hc).trans h.zoom

theorem sep_self (P : Scene d s l u) (i : Fin P.N) : sep P i i = 0 := by
  rw [sep, chord_self, zero_div]

theorem site_dst (hi : Site P R i) (z : Flat d) :
    dst P i z ≤ ‖z-P.z i‖ := by
  rw [dst, ← P.lift i hi.live, P.chart.scaled]
  exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le
    (bias_one_le _ _) (bias_one_le _ _))

theorem site_bias (h : Ready X P R J) (hz : z ∈ frBall d R) : bias P.h z ≤ 2 := by
  have he : ‖z‖ ≤ R := by simpa [frBall, Metric.mem_closedBall] using hz
  have hle : ‖z‖*P.h ≤ 1 := (mul_le_mul_of_nonneg_right
    (show ‖z‖ ≤ R+1+32*X.L by linarith [X.hL]) P.hc.1.le).trans h.zoom
  linarith [P.bias_upper z]

theorem site_scaled (h : Ready X P R J) (hi : Site P R i) (hz : z ∈ frBall d R)
    (ha : ∀ k, P.chart.act z ≠ P.x k) (hj : sep P i j ≤ 32*X.L) :
    0 < dst P j z ∧ 0 < ‖z-P.z j‖ ∧ ‖z-P.z j‖ ≤ 4 * dst P j z := by
  have hc := close_site h hi hj
  have h2 := P.lift j (hc.trans_lt (by norm_num))
  have he : dst P j z = ‖z-P.z j‖ / (bias P.h z * bias P.h (P.z j)) := by
    rw [dst, ← h2, P.chart.scaled]
  have hp : 0 < dst P j z := div_pos (chord_pos (ha j)) P.hc.1
  have he' := (eq_div_iff (mul_pos (bias_positive _ _) (bias_positive _ _)).ne').mp he
  rw [← he']
  refine ⟨hp,mul_pos hp (mul_pos (bias_positive _ _) (bias_positive _ _)),?_⟩
  rw [mul_comm 4]
  refine mul_le_mul_of_nonneg_left ?_ hp.le
  exact (mul_le_mul (site_bias h hz) (P.site_close j hc).1 (bias_positive _ _).le
    (by norm_num)).trans (by norm_num)

theorem link_close (hj : j ∈ links P L i) : sep P i j ≤ 32*L :=
  (mem_filter.mp (mem_erase.mp hj).2).2

theorem sep_move (hi : Site P R i) (j : Fin P.N) (z : Flat d) :
    sep P i j ≤ dst P j z + ‖z-P.z i‖ := by
  have he := scale_triangle (P.x i) (P.chart.act z) (P.x j) P.hc.1
  rw [chord_symm (P.x i) (P.chart.act z), add_comm] at he
  exact he.trans (add_le_add le_rfl (site_dst hi z))

end PotentialRange.Contact
end

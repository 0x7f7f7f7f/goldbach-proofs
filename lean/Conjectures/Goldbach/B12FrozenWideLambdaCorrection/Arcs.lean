import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.First

open Finset Filter MeasureTheory Topology
noncomputable section
namespace FWL

namespace Arcs

theorem range_shift {A : Type*} [AddCommMonoid A] (v : ℕ → A) (n : ℕ) :
    ∑ m ∈ Icc 1 n, v m = ∑ j ∈ range n, v (j + 1) := by
  rw [show Icc 1 n = Ico 1 (n + 1) by ext; simp, sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

theorem phase_int {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1/2)
    {j : ℕ} {s : ℝ} (hs : (j : ℝ) ≤ |s|) :
    ‖∫ t in -w..w, E (s * t)‖ ≤ ((j : ℝ) + 1)⁻¹ := by
  by_cases hj : j = 0
  · subst j
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 1) (fun t _ => (fw_norm _).le)).trans ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ w - -w)]
    norm_num
    linarith
  have h1 : 1 ≤ (j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  have hs0 : s ≠ 0 := abs_pos.mp (by linarith)
  let c := ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
  have he (t : ℝ) : E (s * t) = Complex.exp (c * (t : ℂ)) := by
    unfold E c
    congr 1
    push_cast
    ring
  simp_rw [he]
  rw [integral_exp_mul_complex hc, ← he, ← he, norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr hc)).mpr
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  have hnum := norm_sub_le (E (s*w)) (E (s* -w))
  rw [fw_norm,fw_norm] at hnum
  unfold c
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  exact (mul_le_mul_of_nonneg_right hnum (by positivity : 0 ≤ (j:ℝ) + 1)).trans <|
    (show ((1:ℝ)+1) * (j+1) ≤ 2 * 3 * (j:ℝ) by linarith).trans <|
      mul_le_mul (by linarith only [Real.pi_gt_three]) hs (by positivity) (by positivity)

def packet (n : ℕ) (v : ℕ → ℂ) (s : ℕ → ℝ) (t : ℝ) :=
  ∑ j ∈ range n, v j * E (s j * t)

theorem packet_cont (n : ℕ) (v : ℕ → ℂ) (s : ℕ → ℝ) :
    Continuous (packet n v s) := by
  unfold packet
  exact continuous_finsetSum _ fun j _ =>
    continuous_const.mul (fw_cont.comp (continuous_const.mul continuous_id))

theorem packet_int {w T : ℝ} {n : ℕ} (hw : 0 ≤ w) (hw' : w ≤ 1/2)
    (v : ℕ → ℂ) (s : ℕ → ℝ) (hv : ∀ j < n, ‖v j‖ ≤ T)
    (hs : ∀ j < n, (j : ℝ) ≤ |s j|) :
    ‖∫ t in -w..w, packet n v s t‖ ≤ T * Elementary.harmonicBox n := by
  have hc (j : ℕ) : Continuous (fun t : ℝ => v j * E (s j * t)) :=
    continuous_const.mul (fw_cont.comp (continuous_const.mul continuous_id))
  unfold packet Elementary.harmonicBox
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hc j).intervalIntegrable _ _),
    range_shift, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  rw [intervalIntegral.integral_const_mul, norm_mul, Nat.cast_succ]
  exact mul_le_mul (hv _ (mem_range.mp hj)) (phase_int hw hw' (hs _ (mem_range.mp hj)))
    (norm_nonneg _) ((norm_nonneg _).trans (hv _ (mem_range.mp hj)))

theorem geom (n : ℕ) (t : ℝ) : V n t * (1 - E t) = E t - E ((n + 1 : ℝ) * t) := by
  induction n with
  | zero => simp [V]
  | succ n ih =>
    unfold V at ih ⊢
    rw [sum_Icc_succ_top (by omega), add_mul, ih, Nat.cast_succ,
      mul_sub, mul_one, ← fw_add, add_mul ((n:ℝ) + 1) 1, one_mul]
    ring

/-- Abel summation separates positive frequencies from nonpositive frequencies.
The latter are reversed, so both sums have the same harmonic majorant. -/
theorem packet_eq (g : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    V n t * wave g n t * E (-(n : ℝ) * t) =
      packet n (fun j => pref g n - pref g j) (fun j => (j:ℝ) + 1) t +
      packet n (fun j => pref g (n-1-j)) (fun j => -(j:ℝ)) t := by
  have h₁ :
      packet n (fun j => pref g n - pref g j) (fun j => (j:ℝ) + 1) t =
      pref g n * V n t - E t * poly (pref g) n t := by
    unfold packet V poly
    rw [range_shift, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.cast_succ, add_mul, one_mul, fw_add]
    ring
  have h₂ :
      packet n (fun j => pref g (n-1-j)) (fun j => -(j:ℝ)) t =
      E t * E (-(n:ℝ) * t) * poly (pref g) n t := by
    unfold packet poly
    rw [mul_sum, ← sum_range_reflect
      (fun j => E t * E (-(n:ℝ) * t) * (pref g j * E ((j:ℝ) * t))) n]
    refine sum_congr rfl fun j hj => ?_
    have hjn := mem_range.mp hj
    rw [Nat.cast_sub (by omega : j ≤ n-1), Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one, mul_left_comm (E t * _), ← fw_add, ← fw_add]
    congr 2
    ring
  have hz : E ((n : ℝ) * t) * E (-(n:ℝ) * t) = 1 := by
    rw [← fw_add, show (n:ℝ) * t + - (n:ℝ) * t = 0 by ring, fw_zero]
  have ht : E (((n:ℝ)+1) * t) * E (-(n:ℝ) * t) = E t := by
    rw [← fw_add, show ((n:ℝ)+1) * t + - (n:ℝ) * t = t by ring]
  rw [h₁,h₂,wave_abel,mul_add,← mul_assoc (V n t) (1-E t),geom]
  linear_combination V n t * pref g n * hz - poly (pref g) n t * ht

theorem harmonic_small : ∀ᶠ n : ℕ in atTop, 3 * Elementary.harmonicBox n ≤ L n := by
  have ht : Tendsto (fun n : ℕ => Real.log n / L n) atTop (𝓝 0) := by
    have hh := (isLittleO_log_rpow_rpow_atTop (1 : ℕ)
      (show (0 : ℝ) < 1 / 100000 by norm_num)).tendsto_div_nhds_zero
    simpa only [L, Real.rpow_one, Nat.cast_one, Function.comp_def] using
      hh.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [good_eventually, ht.eventually_lt_const (show (0:ℝ) < 1 / 6 by norm_num)]
    with n h hn
  have h₁ : Elementary.harmonicBox n ≤ 1 + Real.log (n : ℝ) := by
    simpa only [Elementary.harmonicBox, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
      Rat.cast_natCast] using harmonic_le_one_add_log n
  have h₂ := (div_lt_iff₀ (zero_lt_one.trans_le h.one)).mp hn
  linarith only [h.big, h₁, h₂]

end Arcs

theorem kernel_transfer :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ w : ℝ, 0 ≤ w → w ≤ 1 / 2 →
    ∀ (g : ℕ → ℂ) (T : ℝ), 0 ≤ T →
     (∀ x ≤ n, ‖∑ m ∈ Icc 1 x, g m‖ ≤ T) →
     ‖∫ β in -w..w, V n β * (∑ m ∈ Icc 1 n, g m * E ((m : ℝ) * β)) *
       E (-(n : ℝ) * β)‖ ≤ L n * T := by
  filter_upwards [Arcs.harmonic_small] with n hn
  intro w hw hw' g T hT hg
  change ‖∫ t in -w..w, V n t * wave g n t * E (-(n : ℝ) * t)‖ ≤ _
  simp_rw [Arcs.packet_eq]
  rw [intervalIntegral.integral_add ((Arcs.packet_cont _ _ _).intervalIntegrable _ _)
    ((Arcs.packet_cont _ _ _).intervalIntegrable _ _)]
  refine (norm_add_le _ _).trans <| le_trans (add_le_add
    (Arcs.packet_int (T := 2 * T) hw hw' _ _ ?_ ?_)
    (Arcs.packet_int (T := T) hw hw' _ _ ?_ ?_)) ?_
  · intro j hj
    exact (norm_sub_le _ _).trans ((add_le_add (hg n le_rfl) (hg j hj.le)).trans
      (by rw [two_mul]))
  · intro j _
    exact (le_add_of_nonneg_right zero_le_one).trans (le_abs_self _)
  · intro j _
    exact hg _ (by omega)
  · intro j _
    rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg j)]
  · exact (le_of_eq (by ring : 2 * T * Elementary.harmonicBox n + T * Elementary.harmonicBox n =
      3 * Elementary.harmonicBox n * T)).trans (mul_le_mul_of_nonneg_right hn hT)

namespace Arcs

def numerators (q : ℕ) : Finset ℕ := (range (q+1)).filter (fun a => a.Coprime q)

theorem num_mem {q a : ℕ} : a ∈ numerators q ↔ a ≤ q ∧ Nat.Coprime a q := by
  simp [numerators]

def arc (n q a : ℕ) : Set ℝ :=
  Set.Icc ((a:ℝ) / q - width n q) ((a:ℝ) / q + width n q)

theorem arc_mem {n q a : ℕ} {t : ℝ} :
    t ∈ arc n q a ↔ |t - (a:ℝ) / q| ≤ width n q := by
  rw [arc, Set.mem_Icc,abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem W_mem {n : ℕ} {t : ℝ} :
    t ∈ W n ↔ ∃ q ∈ Icc 1 (Q n), ∃ a ∈ numerators q, t ∈ arc n q a := by
  constructor
  · rintro ⟨q,a,hq,hq',ha,hc,ht⟩
    exact ⟨q,mem_Icc.mpr ⟨hq,hq'⟩,a,num_mem.mpr ⟨ha,hc⟩,arc_mem.mpr ht⟩
  · rintro ⟨q,hq,a,ha,ht⟩
    exact ⟨q,a,(mem_Icc.mp hq).1,(mem_Icc.mp hq).2,
      (num_mem.mp ha).1,(num_mem.mp ha).2,arc_mem.mp ht⟩

theorem separation {n : ℕ} (h : Good n) :
    2 * (H n:ℝ) * (Q n:ℝ) < (n:ℝ) := by
  have hL := zero_lt_one.trans_le h.one
  have hp : 0 < (Q n:ℝ) := by exact_mod_cast h.qpos
  have hu : 1 ≤ (U n:ℝ) := by exact_mod_cast h.upos
  have h₂ : 2 * L n ^ 4 < M n := by
    have h₀ : 2 < L n := by linarith only [h.big]
    calc
      _ < L n * L n ^ 4 := mul_lt_mul_of_pos_right h₀ (by positivity)
      _ = L n ^ 5 := by ring
      _ ≤ L n ^ 100 := pow_le_pow_right₀ h.one (by decide)
      _ ≤ M n := h.l_m
  calc
    _ ≤ 2 * (Q n * L n ^ 4) * (Q n:ℝ) := by gcongr; exact H_upper h
    _ = (Q n:ℝ)^2 * (2 * L n ^ 4) := by ring
    _ < (Q n:ℝ)^2 * M n := mul_lt_mul_of_pos_left h₂ (by positivity)
    _ ≤ U n * (Q n:ℝ)^2 * M n :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hu) h.m_pos.le
    _ ≤ _ := h.u_q

theorem close {n q p a : ℕ} {t : ℝ} (h : Good n) (hq : 0 < q) (hp : p ≤ Q n)
    (ht : t ∈ arc n q a) :
    |t * q * p - (a:ℝ) * p| < 1/2 := by
  have h₀ : 0 < (n:ℝ) := h.real_pos
  have hq' : 0 < (q:ℝ) := by positivity
  have he : (t - (a:ℝ) / q) * q * p = t * q * p - (a:ℝ) * p := by
    field_simp
  rw [← he,abs_mul,abs_mul,abs_of_pos hq',abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p)]
  refine lt_of_le_of_lt
    (mul_le_mul (mul_le_mul_of_nonneg_right (arc_mem.mp ht) hq'.le)
      (Nat.cast_le.mpr hp) (Nat.cast_nonneg _) (mul_nonneg (width_nonneg _ _) hq'.le)) ?_
  rw [width, show (H n:ℝ) / ((q:ℝ) * n) * q * Q n = H n * (Q n:ℝ) / n by field_simp]
  rw [div_lt_iff₀ h₀]
  linarith only [separation h]

/-- Two reduced fractions in the same enlarged arc must coincide:
after clearing denominators the determinant has modulus less than one. -/
theorem unique {n q p a b : ℕ} {t : ℝ} (h : Good n)
    (hq : q ∈ Icc 1 (Q n)) (hp : p ∈ Icc 1 (Q n))
    (ha : a ∈ numerators q) (hb : b ∈ numerators p)
    (ht : t ∈ arc n q a) (hu : t ∈ arc n p b) :
    q = p ∧ a = b := by
  obtain ⟨hq0,hq₁⟩ := mem_Icc.mp hq
  obtain ⟨hp0,hp₁⟩ := mem_Icc.mp hp
  obtain ⟨ht₁,ht₂⟩ := abs_lt.mp (close h hq0 hp₁ ht)
  obtain ⟨hu₁,hu₂⟩ := abs_lt.mp (close h hp0 hq₁ hu)
  have hab : a * p < b * q + 1 := by
    exact_mod_cast (show (a:ℝ) * p < b * (q:ℝ) + 1 by linarith only [ht₁,hu₂])
  have hba : b * q < a * p + 1 := by
    exact_mod_cast (show (b:ℝ) * q < a * (p:ℝ) + 1 by linarith only [hu₁,ht₂])
  have he : a * p = b * q := by omega
  have hqp : q = p := by
    refine Nat.dvd_antisymm ((num_mem.mp ha).2.symm.dvd_of_dvd_mul_left ?_)
      ((num_mem.mp hb).2.symm.dvd_of_dvd_mul_left ?_)
    · rw [he]
      exact dvd_mul_left _ _
    · rw [← he]
      exact dvd_mul_left _ _
  subst p
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hq0 he⟩

theorem indicator {n : ℕ} (h : Good n) (F : ℝ → ℂ) (t : ℝ) :
    (W n).indicator F t =
      ∑ q ∈ Icc 1 (Q n), ∑ a ∈ numerators q, (arc n q a).indicator F t := by
  by_cases ht : t ∈ W n
  · rw [Set.indicator_of_mem ht]
    obtain ⟨q,hq,a,ha,hta⟩ := W_mem.mp ht
    rw [sum_eq_single_of_mem q hq, sum_eq_single_of_mem a ha, Set.indicator_of_mem hta]
    · intro b hb hne
      exact Set.indicator_of_notMem (fun htb => hne (unique h hq hq hb ha htb hta).2) F
    · intro p hp hne
      refine sum_eq_zero fun b hb => ?_
      exact Set.indicator_of_notMem (fun htb => hne (unique h hp hq hb ha htb hta).1) F
  · rw [Set.indicator_of_notMem ht]
    refine Eq.symm <| sum_eq_zero fun q hq => sum_eq_zero fun a ha => ?_
    exact Set.indicator_of_notMem (fun hta => ht (W_mem.mpr ⟨q,hq,a,ha,hta⟩)) F

theorem int_split {n : ℕ} (h : Good n) {F : ℝ → ℂ} (hF : Continuous F) :
    (∫ t in (0:ℝ)..1, (W n).indicator F t) =
      ∑ q ∈ Icc 1 (Q n), ∑ a ∈ numerators q,
        ∫ t in (0:ℝ)..1, (arc n q a).indicator F t := by
  have hi (q a : ℕ) :
      IntervalIntegrable ((arc n q a).indicator F) volume (0:ℝ) 1 := by
    rw [intervalIntegrable_iff]
    exact (intervalIntegrable_iff.mp (hF.intervalIntegrable _ _)).indicator measurableSet_Icc
  have hs (q : ℕ) : IntervalIntegrable
      (fun t => ∑ a ∈ numerators q, (arc n q a).indicator F t) volume (0 : ℝ) 1 := by
    exact ⟨integrable_finsetSum (numerators q) (f := fun a => (arc n q a).indicator F)
        (fun a _ => (hi q a).1),
      integrable_finsetSum (numerators q) (f := fun a => (arc n q a).indicator F)
        (fun a _ => (hi q a).2)⟩
  simp_rw [indicator h F]
  rw [intervalIntegral.integral_finsetSum (fun q _ => hs q)]
  exact sum_congr rfl fun q _ => intervalIntegral.integral_finsetSum (fun a _ => hi q a)

theorem int_inside {x w : ℝ} (hw : 0 ≤ w) (hx : w ≤ x) (hx' : x + w ≤ 1)
    (F : ℝ → ℂ) :
    (∫ t in (0:ℝ)..1, (Set.Icc (x-w) (x+w)).indicator F t) =
    ∫ t in -w..w, F (x+t) := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    setIntegral_indicator measurableSet_Icc, Set.Icc_inter_Icc,
    sup_eq_right.mpr (sub_nonneg.mpr hx), inf_eq_right.mpr hx',
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_comp_add_left,
    intervalIntegral.integral_of_le (by linarith : x + -w ≤ x + w), sub_eq_add_neg]

theorem int_ends {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1)
    {F : ℝ → ℂ} (hF : Continuous F) (hp : Function.Periodic F 1) :
    (∫ t in (0:ℝ)..1, (Set.Icc (0-w) (0+w)).indicator F t) +
    (∫ t in (0:ℝ)..1, (Set.Icc (1-w) (1+w)).indicator F t) =
    ∫ t in -w..w, F t := by
  have h₁ : (∫ t in (0:ℝ)..1, (Set.Icc (0-w) (0+w)).indicator F t) =
      ∫ t in (0:ℝ)..w, F t := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator measurableSet_Icc, Set.Icc_inter_Icc, zero_add,
      sup_eq_left.mpr (by linarith : 0-w ≤ 0), inf_eq_right.mpr hw',
      integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hw]
  have h₂ : (∫ t in (0:ℝ)..1, (Set.Icc (1-w) (1+w)).indicator F t) =
      ∫ t in -w..0, F t := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator measurableSet_Icc, Set.Icc_inter_Icc,
      sup_eq_right.mpr (sub_nonneg.mpr hw'), inf_eq_left.mpr (le_add_of_nonneg_right hw),
      integral_Icc_eq_integral_Ioc]
    calc
      _ = ∫ t in -w..0, F (1+t) := by
        rw [intervalIntegral.integral_comp_add_left, add_zero, sub_eq_add_neg,
          intervalIntegral.integral_of_le (by linarith : 1 + -w ≤ 1)]
      _ = _ := intervalIntegral.integral_congr fun t _ => by rw [add_comm, hp t]
  rw [h₁, h₂, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _)
    (hF.intervalIntegrable _ _)

theorem int_row {n q : ℕ} (h : Good n) (hq : 0 < q)
    {F : ℝ → ℂ} (hF : Continuous F) (hp : Function.Periodic F 1) :
    (∑ a ∈ numerators q, ∫ t in (0:ℝ)..1, (arc n q a).indicator F t) =
    ∑ a ∈ units q, ∫ t in -(width n q)..width n q, F ((a:ℝ) / q + t) := by
  have hw := width_nonneg n q
  by_cases hq₁ : q = 1
  · subst q
    rw [show numerators 1 = {0,1} by decide, show units 1 = {0} by decide,
      sum_insert (by simp), sum_singleton, sum_singleton]
    simpa only [arc, Nat.cast_zero,Nat.cast_one,div_one,zero_add] using
      int_ends hw ((width_small h (by decide : 0 < 1)).trans (by norm_num)) hF hp
  have he : numerators q = units q := by
    ext a
    rw [num_mem, units, mem_filter, mem_range]
    refine ⟨fun ha => ⟨lt_of_le_of_ne ha.1 ?_,ha.2⟩, fun ha => ⟨ha.1.le,ha.2⟩⟩
    rintro rfl
    exact hq₁ ((Nat.coprime_self _).mp ha.2)
  rw [he]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨haq,hca⟩ := unit_mem ha
  have ha0 : 0 < a := Nat.pos_of_ne_zero fun he => by
    subst a
    exact hq₁ ((Nat.coprime_zero_left _).mp hca)
  have hwq : width n q * q ≤ 1 := by
    have hn := h.real_pos
    rw [show width n q * (q:ℝ) = width n 1 by
      unfold width; rw [Nat.cast_one]; field_simp]
    exact (width_small h (by decide : 0 < 1)).trans (by norm_num)
  refine int_inside hw ((le_div_iff₀ (by positivity)).mpr (hwq.trans (by exact_mod_cast ha0))) ?_ F
  rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
  have h₁ : (a:ℝ) + 1 ≤ q := by exact_mod_cast haq
  linarith only [h₁,hwq]

end Arcs

theorem eventually_arcs :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ F : ℝ → ℂ, Continuous F → Function.Periodic F 1 →
     (∫ t in (0:ℝ)..1, (W n).indicator F t) =
     ∑ q ∈ Icc 1 (Q n), ∑ r ∈ units q,
       ∫ β in -(width n q)..width n q, F ((r : ℝ) / q + β) := by
  filter_upwards [good_eventually] with n hn
  intro F hF hp
  rw [Arcs.int_split hn hF]
  exact sum_congr rfl fun q hq => Arcs.int_row hn (mem_Icc.mp hq).1 hF hp

end FWL

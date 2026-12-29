import Mathlib
import Conjectures.TriangleLogSaving.Uv02.UVMobius
import Conjectures.TriangleLogSaving.Uv02.UVStrip

open Finset
open ArithmeticFunction Filter Finset
open scoped Topology

/-!
# Primitive triples in normalized cells

Each cell specifies one class modulo (4,2,2) and three left-closed,
right-open intervals. The count uses the actual integer triples of UVStrip.
-/

namespace UVPrimitive

structure Cell where
  u : ℤ
  v : ℤ
  σ : ℤ
  l : ℝ
  h : ℝ
  x : ℝ
  y : ℝ
  a : ℝ
  b : ℝ

structure Valid (P : Cell) (B : ℝ) : Prop where
  bound : 1 ≤ B
  parity : Odd P.u ∨ Odd P.v
  lpos : 0 < P.l
  lord : P.l ≤ P.h
  hle : P.h ≤ B
  xpos : 0 < P.x
  xord : P.x ≤ P.y
  yle : P.y ≤ B
  age : -B ≤ P.a
  aord : P.a ≤ P.b
  ble : P.b ≤ B

noncomputable def volume (P : Cell) : ℝ := (P.h - P.l) * (P.y - P.x) * (P.b - P.a)

noncomputable def common (P : Cell) (M Q : ℝ) (d : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  UVStrip.box d P.u P.v P.σ (1 / Real.sqrt 2) Q (Q / M) P.l P.h P.x P.y P.a P.b

def factor (z : ℤ × ℤ × ℤ) : ℕ := Int.gcd z.1 z.2.1

noncomputable def primitive (P : Cell) (M Q : ℝ) : Finset (ℤ × ℤ × ℤ) :=
  (common P M Q 1).filter fun z => factor z = 1

noncomputable def mass (P : Cell) (M Q : ℝ) : ℝ :=
  ((primitive P M Q).card : ℝ) / (Q * (Q * (Q / M)))

noncomputable def weighted (P : Cell) (M Q : ℝ) (d : ℕ) : ℝ :=
  if Odd d then (moebius d : ℝ) * (common P M Q d).card else 0

variable {P : Cell} {M Q B : ℝ} {d : ℕ} {t r s : ℤ}

theorem mem_primitive (hM : 0 < M) (hQ : 0 < Q) :
    (t,r,s) ∈ primitive P M Q ↔
      (t ≡ P.u [ZMOD 4] ∧ (t : ℝ) / Q ∈ Set.Ico P.l P.h) ∧
      (r ≡ P.v [ZMOD 2] ∧ s ≡ P.σ [ZMOD 2] ∧ (r : ℝ) / Q ∈ Set.Ico P.x P.y ∧
        ((1 / Real.sqrt 2) * r - s) / (Q / M) ∈ Set.Ico P.a P.b) ∧ Int.gcd t r = 1 := by
  rw [primitive, mem_filter, common, UVStrip.mem_box (by decide : Odd 1) hQ (div_pos hQ hM)]
  simp only [Nat.cast_one, one_dvd, true_and, factor, and_assoc]

theorem divisor_sum (n : ℕ) :
    (∑ d ∈ n.divisors, (moebius d : ℝ)) = if n = 1 then 1 else 0 := by
  have h : (∑ d ∈ n.divisors, moebius d) = if n = 1 then 1 else 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  rw [← Int.cast_sum, h]
  split <;> simp

theorem dvd_factor :
    d ∣ factor (t,r,s) ↔ (d : ℤ) ∣ t ∧ (d : ℤ) ∣ r := by
  rw [factor, Int.gcd_def, Nat.dvd_gcd_iff, Int.natCast_dvd, Int.natCast_dvd]

theorem common_eq_filter (P : Cell) (hM : 0 < M) (hQ : 0 < Q) (hd : Odd d) :
    common P M Q d = (common P M Q 1).filter (fun z => d ∣ factor z) := by
  ext ⟨i,j,k⟩
  rw [mem_filter, common, common, UVStrip.mem_box hd hQ (div_pos hQ hM),
    UVStrip.mem_box (by decide : Odd 1) hQ (div_pos hQ hM), dvd_factor]
  simp only [Nat.cast_one, one_dvd, true_and]
  exact ⟨fun ⟨⟨a,b⟩,c,e⟩ => ⟨⟨b,e⟩,a,c⟩, fun ⟨⟨b,e⟩,a,c⟩ => ⟨⟨a,b⟩,c,e⟩⟩

private theorem odd_common (hp : Odd P.u ∨ Odd P.v) (ht : t ≡ P.u [ZMOD 4])
    (hr : r ≡ P.v [ZMOD 2]) (dt : (d : ℤ) ∣ t) (dr : (d : ℤ) ∣ r) : Odd d := by
  by_contra hn
  have e := Nat.not_odd_iff.mp hn
  have he : (2 : ℤ) ∣ d := by omega
  have t2 := he.trans dt
  have r2 := he.trans dr
  rw [Int.ModEq] at ht hr
  rcases hp with ⟨w, hw⟩ | ⟨w, hw⟩ <;> omega

theorem divisors_filter (hP : Valid P B) (hM : 0 < M) (hQ : 0 < Q)
    {z : ℤ × ℤ × ℤ} (hz : z ∈ common P M Q 1) :
    ((Icc 1 ⌊B * Q⌋₊).filter (fun d => Odd d ∧ d ∣ factor z)) = (factor z).divisors := by
  obtain ⟨t,r,s⟩ := z
  have odd : Odd (1 : ℕ) := by decide
  have pos := UVStrip.box_pos odd hQ (div_pos hQ hM) hP.lpos hP.xpos hz
  have hn : factor (t,r,s) ≠ 0 := (Int.gcd_pos_of_ne_zero_left r (by omega : t ≠ 0)).ne'
  obtain ⟨⟨_, ht, _, lt⟩, _, hr, _⟩ := (UVStrip.mem_box odd hQ (div_pos hQ hM)).mp hz
  ext d
  rw [mem_filter, mem_Icc, Nat.mem_divisors]
  refine ⟨fun h => ⟨h.2.2, hn⟩, ?_⟩
  rintro ⟨hd, _⟩
  obtain ⟨dt, dr⟩ := dvd_factor.mp hd
  have hp := odd_common hP.parity ht hr dt dr
  have dp : 1 ≤ d := by obtain ⟨w, hw⟩ := hp; omega
  refine ⟨⟨dp, Nat.le_floor ?_⟩, hp, hd⟩
  have td : (d : ℤ) ≤ t := Int.le_of_dvd (by omega) dt
  exact (show (d : ℝ) ≤ t by exact_mod_cast td).trans
    (((div_lt_iff₀ hQ).mp lt).le.trans (mul_le_mul_of_nonneg_right hP.hle hQ.le))

/-- Finite odd Möbius inversion for a single parity class. -/
theorem inversion (hP : Valid P B) (hM : 0 < M) (hQ : 0 < Q) :
    ((primitive P M Q).card : ℝ) = ∑ d ∈ Icc 1 ⌊B * Q⌋₊, weighted P M Q d := by
  calc
    _ = ∑ z ∈ common P M Q 1, if factor z = 1 then (1 : ℝ) else 0 := by
      rw [← sum_filter]
      simp [primitive]
    _ = ∑ z ∈ common P M Q 1, ∑ d ∈ Icc 1 ⌊B * Q⌋₊,
        if Odd d ∧ d ∣ factor z then (moebius d : ℝ) else 0 := by
      refine sum_congr rfl fun z hz => ?_
      rw [← sum_filter, divisors_filter hP hM hQ hz, divisor_sum]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      by_cases hd : Odd d
      · simp only [hd, true_and, weighted, ite_true, ← sum_filter, ← common_eq_filter P hM hQ hd,
          sum_const, nsmul_eq_mul, mul_comm]
      · simp [weighted, hd]

private theorem weighted_error {n V W : ℝ} (d : ℕ) (hn : 0 ≤ W)
    (h : Odd d → |n - V / (d : ℝ)^2| ≤ W / d) :
    |(if Odd d then (moebius d : ℝ) * n else 0) - V * UVMobius.term d| ≤ W * (d : ℝ)⁻¹ := by
  rw [← div_eq_mul_inv]
  by_cases hd : Odd d
  · rw [ite_eq_left hd, UVMobius.term, ite_eq_left hd,
      show (moebius d : ℝ) * n - V * (moebius d / (d : ℝ)^2) =
        (moebius d : ℝ) * (n - V / (d : ℝ)^2) by ring, abs_mul]
    have hm : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
    exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans (h hd)
  · rw [ite_eq_right hd, UVMobius.term, ite_eq_right hd, mul_zero, sub_zero, abs_zero]
    positivity

/-- The coefficient of the odd Möbius series before division by QV. -/
noncomputable def main (P : Cell) (M Q : ℝ) : ℝ :=
  Q * (Q * (Q / M)) / 16 * volume P

noncomputable def scale (B M Q : ℝ) : ℝ :=
  B^2 * Q * Real.sqrt (Q * (Q / M))

theorem single_bound (hP : Valid P B) (hM : 1 ≤ M) (hQ : Real.sqrt M ≤ Q) (hQM : Q ≤ M)
    (hd : d ∈ Icc 1 ⌊B * Q⌋₊) :
    |weighted P M Q d - main P M Q * UVMobius.term d| ≤
      35 * scale B M Q * (d : ℝ)⁻¹ := by
  have hQ0 := (Real.sqrt_nonneg M).trans hQ
  have hb : 0 ≤ B := zero_le_one.trans hP.bound
  have hdQ : (d : ℝ) ≤ B * Q :=
    (Nat.cast_le.mpr (mem_Icc.mp hd).2).trans (Nat.floor_le (mul_nonneg hb hQ0))
  rw [weighted]
  apply weighted_error d (by unfold scale; positivity)
  intro hod
  rw [show main P M Q / (d : ℝ)^2 =
      Q * (Q * (Q / M)) / (16 * (d : ℝ)^2) * ((P.h - P.l) * (P.y - P.x) * (P.b - P.a))
        by unfold main volume; ring,
    show 35 * scale B M Q / d =
      35 * B^2 * (Q / d) * Real.sqrt (Q * (Q / M)) by unfold scale; ring]
  exact UVStrip.box_bound hM hQ hQM hP.bound hod hdQ hP.lord
    (by linarith only [hP.hle, hP.lpos]) hP.xord (by linarith only [hP.yle, hP.xpos])
    hP.aord (by linarith only [hP.age, hP.ble]) P.u P.v P.σ

private theorem series_error (f : ℕ → ℝ) {D : ℕ} (hD : 0 < D) {A W : ℝ}
    (hW : 0 ≤ W) (hf : ∀ d ∈ Icc 1 D, |f d - A * UVMobius.term d| ≤ W * (d : ℝ)⁻¹) :
    |(∑ d ∈ Icc 1 D, f d) - A * (8 / Real.pi^2)| ≤
      W * (1 + Real.log D) + |A| * (1 / (D : ℝ)) := by
  have e : |(∑ d ∈ Icc 1 D, f d) - A * (∑ d ∈ Icc 1 D, UVMobius.term d)| ≤
      W * (1 + Real.log D) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hf).trans ?_)
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ hW
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      using harmonic_le_one_add_log D
  refine (abs_sub_le _ (A * (∑ d ∈ Icc 1 D, UVMobius.term d)) _).trans (add_le_add e ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (UVMobius.abs_sum_Icc_sub_le hD) (abs_nonneg A)

theorem volume_bounds (hP : Valid P B) : 0 ≤ volume P ∧ volume P ≤ 2 * B^3 := by
  have h1 := sub_nonneg.mpr hP.lord
  have h2 := sub_nonneg.mpr hP.xord
  have h3 := sub_nonneg.mpr hP.aord
  have hB : 0 ≤ B := zero_le_one.trans hP.bound
  unfold volume
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ B * B * (2 * B) := by
      gcongr
      · linarith only [hP.hle, hP.lpos]
      · linarith only [hP.yle, hP.xpos]
      · linarith only [hP.age, hP.ble]
    _ = _ := by ring

private theorem tail_bound (hP : Valid P B) (hM : 1 ≤ M) (hQ : Real.sqrt M ≤ Q)
    {D : ℕ} (hD : 0 < D) (hDQ : B * Q ≤ 2 * D) :
    |main P M Q| * (1 / (D : ℝ)) ≤ scale B M Q := by
  have hQ0 := (Real.sqrt_nonneg M).trans hQ
  have hM0 := zero_le_one.trans hM
  have hB0 := zero_le_one.trans hP.bound
  have hV : 0 ≤ Q * (Q / M) := by positivity
  let S := Real.sqrt (Q * (Q / M))
  have hS : S ≤ Q := by
    unfold S
    rw [UVStrip.sqrtV hQ0]
    exact div_le_self hQ0 (Real.one_le_sqrt.mpr hM)
  have hVeq : Q * (Q / M) = S^2 := (Real.sq_sqrt hV).symm
  have hscale : 0 ≤ scale B M Q := by unfold scale; positivity
  have hlen : B * S / 8 ≤ D := by
    linarith only [(mul_le_mul_of_nonneg_left hS hB0).trans hDQ,
      show (0 : ℝ) ≤ D by positivity]
  have hm := (volume_bounds hP).1
  rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < D), main, hVeq, abs_of_nonneg (by positivity)]
  calc
    _ ≤ Q * S^2 / 16 * (2 * B^3) :=
      mul_le_mul_of_nonneg_left (volume_bounds hP).2 (by positivity)
    _ = scale B M Q * (B * S / 8) := by unfold scale S; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlen hscale

theorem raw_bound (hP : Valid P B) (hM : 1 ≤ M) (hQ : Real.sqrt M ≤ Q) (hQM : Q ≤ M) :
    |((primitive P M Q).card : ℝ) - main P M Q * (8 / Real.pi^2)| ≤
      36 * scale B M Q * (1 + Real.log (B * Q)) := by
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hQ0 : 0 < Q := (Real.sqrt_pos.mpr hM0).trans_le hQ
  have hBQ : 1 ≤ B * Q := one_le_mul_of_one_le_of_one_le hP.bound ((Real.one_le_sqrt.mpr hM).trans hQ)
  let D := ⌊B * Q⌋₊
  have hD : 0 < D := Nat.floor_pos.mpr hBQ
  have hDQ : B * Q ≤ 2 * D := by
    have d : (1 : ℝ) ≤ D := by exact_mod_cast hD
    have t : B * Q < (D : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hp : 0 ≤ scale B M Q := by unfold scale; positivity
  have hlog : Real.log D ≤ Real.log (B * Q) :=
    Real.log_le_log (by positivity) (Nat.floor_le (zero_le_one.trans hBQ))
  rw [inversion hP hM0 hQ0]
  refine (series_error _ hD (by positivity : 0 ≤ 35 * scale B M Q)
    (fun _ hd => single_bound hP hM hQ hQM hd)).trans ?_
  linarith only [tail_bound hP hM hQ hD hDQ, mul_le_mul_of_nonneg_left hlog hp,
    mul_nonneg hp (Real.log_nonneg hBQ)]

/-- Uniform primitive box discrepancy with a single explicit logarithm.
All window endpoints may depend on the scales. -/
theorem mass_bound (hP : Valid P B) (hM : 1 ≤ M) (hQ : Real.sqrt M ≤ Q) (hQM : Q ≤ M) :
    |mass P M Q - volume P / (2 * Real.pi^2)| ≤
      36 * B^2 * (1 + Real.log (B * Q)) / Real.sqrt (Q * (Q / M)) := by
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hQ0 : 0 < Q := (Real.sqrt_pos.mpr hM0).trans_le hQ
  have hV : 0 < Q * (Q / M) := by positivity
  have N : 0 < Q * (Q * (Q / M)) := by positivity
  have e : volume P / (2 * Real.pi^2) =
      main P M Q * (8 / Real.pi^2) / (Q * (Q * (Q / M))) := by
    unfold main
    field_simp
    ring
  rw [mass, e, ← sub_div, abs_div, abs_of_pos N]
  refine (div_le_div_of_nonneg_right (raw_bound hP hM hQ hQM) N.le).trans_eq ?_
  unfold scale
  field_simp
  rw [Real.sq_sqrt (by positivity : 0 ≤ Q^2 / M)]
  field_simp

variable {θ : ℝ}

/-- With Q a power of M, the logarithmic discrepancy goes to zero. -/
theorem tendsto_rate (hB : 1 ≤ B) (hu : θ < 1 / 4) :
    Tendsto (fun M : ℝ =>
      36 * B^2 * (1 + Real.log (B * M ^ (1 - 2 * θ))) /
      Real.sqrt (M ^ (1 - 2 * θ) * (M ^ (1 - 2 * θ) / M))) atTop (𝓝 0) := by
  let c := 1 - 2 * θ
  have hr : 0 < c - 1 / 2 := by dsimp [c]; linarith
  have h0 : Tendsto (fun M : ℝ => (1 + Real.log B) / M ^ (c - 1 / 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hr)
  have h1 := (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
  have h := (h0.add (h1.const_mul c)).const_mul (36 * B^2)
  rw [mul_zero, add_zero, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  have hm := Real.rpow_pos_of_pos hM (1 - 2 * θ)
  dsimp only [c]
  rw [UVStrip.sqrtV hm.le, Real.sqrt_eq_rpow, ← Real.rpow_sub hM,
    Real.log_mul (by linarith : B ≠ 0) hm.ne', Real.log_rpow hM]
  ring

/-- A single estimate also controls arbitrary moving windows and residue classes. -/
theorem tendsto_moving {cells : ℝ → Cell} (hP : ∀ᶠ M in atTop, Valid (cells M) B)
    (hB : 1 ≤ B) (ht : 0 < θ) (hu : θ < 1 / 4) :
    Tendsto (fun M : ℝ =>
      mass (cells M) M (M ^ (1 - 2 * θ)) - volume (cells M) / (2 * Real.pi^2)) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (tendsto_rate hB hu)
  filter_upwards [hP, eventually_ge_atTop (1 : ℝ)] with M hp hm
  rw [sub_zero, Real.norm_eq_abs]
  apply mass_bound hp hm
  · rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hm (by linarith)
  · simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hm (show 1 - 2 * θ ≤ 1 by linarith)

/-- Limit in any one fixed parity class and fixed box. -/
theorem tendsto_mass (hP : Valid P B) (ht : 0 < θ) (hu : θ < 1 / 4) :
    Tendsto (fun M : ℝ => mass P M (M ^ (1 - 2 * θ))) atTop
      (𝓝 (volume P / (2 * Real.pi^2))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := tendsto_moving (cells := fun _ => P) (Eventually.of_forall fun _ => hP) hP.bound ht hu
  simpa only [norm_zero] using h.norm

theorem tendsto_mass_nat (hP : Valid P B) (ht : 0 < θ) (hu : θ < 1 / 4) :
    Tendsto (fun n : ℕ => mass P n ((n : ℝ) ^ (1 - 2 * θ))) atTop
      (𝓝 (volume P / (2 * Real.pi^2))) :=
  (tendsto_mass hP ht hu).comp tendsto_natCast_atTop_atTop

private theorem finite_tail {K : ℕ} (hK : 0 < K) (D : ℕ) :
    ∑ d ∈ Ioc K D, |UVMobius.term d| ≤ 1 / (K : ℝ) := by
  have hs := (summable_nat_add_iff (K + 1)).mpr UVMobius.summable_abs_term
  have e : (∑ d ∈ Ioc K D, |UVMobius.term d|) =
      ∑ i ∈ range (D - K), |UVMobius.term (i + (K + 1))| := by
    symm
    refine sum_bij (fun i _ => i + (K + 1)) ?_ ?_ ?_ ?_
    · intro i hi
      have := mem_range.mp hi
      exact mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro i _ j _ he
      omega
    · intro j hj
      obtain ⟨h,k⟩ := mem_Ioc.mp hj
      exact ⟨j - (K + 1), mem_range.mpr (by omega), by omega⟩
    · intro i _
      rfl
  rw [e]
  exact (hs.sum_le_tsum _ (fun i _ => abs_nonneg _)).trans (UVMobius.abs_tail_le hK)

/-- Uniform bound on the entire absolute contribution of divisors above K. -/
theorem absolute_tail (hP : Valid P B) (hM : 1 ≤ M) (hQ : Real.sqrt M ≤ Q) (hQM : Q ≤ M)
    {K : ℕ} (hK : 0 < K) :
    (∑ d ∈ Ioc K ⌊B * Q⌋₊, |weighted P M Q d|) / (Q * (Q * (Q / M))) ≤
      volume P / (16 * K) + 35 * B^2 * (1 + Real.log (B * Q)) / Real.sqrt (Q * (Q / M)) := by
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hQ0 : 0 < Q := (Real.sqrt_pos.mpr hM0).trans_le hQ
  have hV : 0 < Q * (Q / M) := by positivity
  have N : 0 < Q * (Q * (Q / M)) := by positivity
  have hBQ : 1 ≤ B * Q := one_le_mul_of_one_le_of_one_le hP.bound ((Real.one_le_sqrt.mpr hM).trans hQ)
  let D := ⌊B * Q⌋₊
  have hD : 0 < D := Nat.floor_pos.mpr hBQ
  have hs : Ioc K D ⊆ Icc 1 D := by
    intro i hi
    obtain ⟨h, k⟩ := mem_Ioc.mp hi
    exact mem_Icc.mpr ⟨by omega, k⟩
  have hsum : ∑ d ∈ Ioc K D, (d : ℝ)⁻¹ ≤ 1 + Real.log (B * Q) := by
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
    have e : ∑ d ∈ Icc 1 D, (d : ℝ)⁻¹ ≤ 1 + Real.log D := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        using harmonic_le_one_add_log D
    exact e.trans (by gcongr; exact Nat.floor_le (zero_le_one.trans hBQ))
  have hp := (volume_bounds hP).1
  have hmain : 0 ≤ main P M Q := by unfold main; positivity
  have e : ∑ d ∈ Ioc K D, |weighted P M Q d| ≤
      main P M Q * (1 / (K : ℝ)) + 35 * scale B M Q * (1 + Real.log (B * Q)) := by
    calc
      _ ≤ ∑ d ∈ Ioc K D, (main P M Q * |UVMobius.term d| + 35 * scale B M Q * (d : ℝ)⁻¹) := by
        refine sum_le_sum fun d hd => ?_
        have t := abs_sub_le (weighted P M Q d) (main P M Q * UVMobius.term d) 0
        rw [sub_zero, sub_zero, abs_mul, abs_of_nonneg hmain, add_comm] at t
        exact t.trans (add_le_add le_rfl (single_bound hP hM hQ hQM (hs hd)))
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left (finite_tail hK D) hmain)
          (mul_le_mul_of_nonneg_left hsum (by unfold scale; positivity))
  refine (div_le_div_of_nonneg_right e N.le).trans_eq ?_
  rw [add_div]
  congr 1
  · unfold main
    field_simp
  · unfold scale
    field_simp
    rw [Real.sq_sqrt (by positivity : 0 ≤ Q^2 / M)]
    field_simp


end UVPrimitive

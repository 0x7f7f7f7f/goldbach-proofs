import Conjectures.TriangleLogSaving.Zc02.Defs
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS
import Conjectures.TriangleLogSaving.Zb01.ZeroData

/- Prefix equivalence adapted from allezgavin’s ZC01 Count.
   Zero tables from xiao-qiu-qiu (Zb01.ZeroData) and the Littlewood estimate
   from MGWLS (MertensGuinandWeilAndLittlewoodS). -/
noncomputable section
open scoped Classical Real
namespace ZDensityWindow

private def H : ℝ := Real.exp (Real.exp 1) + 10
private def pre (Z : Finset ℝ) (t : ℝ) : ℝ :=
  ∑ y ∈ Z.filter (fun y => y ≤ t), (mu y : ℝ)

private theorem Hge : 10 ≤ H := by
  unfold H
  linarith [Real.exp_pos (Real.exp 1)]

private theorem logs {t : ℝ} (ht : H ≤ t) :
    1 ≤ Real.log t ∧ 1 ≤ Real.log (Real.log t) := by
  have ha : Real.exp (Real.exp 1) ≤ t := by unfold H at ht; linarith
  have hb := Real.log_le_log (Real.exp_pos _) ha
  rw [Real.log_exp] at hb
  have hc := Real.log_le_log (Real.exp_pos _) hb
  rw [Real.log_exp] at hc
  exact ⟨by linarith [Real.add_one_le_exp 1], hc⟩

private theorem re_rho (y : ℝ) : (rho y).re = 1/2 := by
  norm_num [rho]
private theorem im_rho (y : ℝ) : (rho y).im = y := by
  norm_num [rho]

private theorem strip (hrh : RiemannHypothesis) :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2 := by
  intro s hs ht hz
  apply hrh s hz
  · rintro ⟨n, rfl⟩
    norm_num at hs
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · rintro rfl
    norm_num at ht

private theorem prefixEq (hrh : RiemannHypothesis) {Z : Finset ℝ} {T t : ℝ}
    (hz : full T Z) (ht : t ≤ T) : pre Z t = MGWLS.Nz t := by
  let S := Z.filter (fun y => y ≤ t)
  let D := {s : ℂ // 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ t ∧ riemannZeta s = 0}
  have hin (s : D) : rho s.val.im = s.val := by
    apply Complex.ext
    · rw [re_rho, strip hrh s.val s.property.1 s.property.2.1 s.property.2.2.2.2]
    · exact im_rho _
  let e : S ≃ D :=
    { toFun := fun y => by
        obtain ⟨hy, ht'⟩ := Finset.mem_filter.mp y.property
        obtain ⟨⟨hy', hz'⟩, _⟩ := (hz y.val).mp hy
        exact ⟨rho y.val, by rw [re_rho]; norm_num, by rw [re_rho]; norm_num,
          by rw [im_rho]; exact hy', by rw [im_rho]; exact ht', hz'⟩
      invFun := fun s => by
        obtain ⟨_, _, hp, hle, hzero⟩ := s.property
        exact ⟨s.val.im, Finset.mem_filter.mpr ⟨(hz _).mpr
          ⟨⟨hp, by rw [hin]; exact hzero⟩, hle.trans ht⟩, hle⟩⟩
      left_inv := fun y => Subtype.ext (im_rho y.val)
      right_inv := fun s => Subtype.ext (hin s) }
  rw [MGWLS.Nz, ← e.tsum_eq, tsum_fintype, pre, ← Finset.sum_finset_coe]
  rfl

open Filter

-- Bound all prefixes on one dyadic interval with the same logarithm.
private theorem approxNz (hrh : RiemannHypothesis) :
    ∀ᶠ T : ℝ in atTop, ∀ x : ℝ, T ≤ x → x ≤ 2*T →
      x / (2*π) * Real.log T - T * Real.log T / 5000 ≤ MGWLS.Nz x ∧
      MGWLS.Nz x ≤ x / (2*π) * Real.log T + T * Real.log T / 10000 := by
  obtain ⟨B, hB, hL⟩ := MGWLS.C1 (strip hrh)
  let D := 2*π*Real.exp 1
  have hD : 2 ≤ D := by
    dsimp [D]
    nlinarith [Real.pi_gt_three, Real.add_one_le_exp 1]
  have hp : 0 < D := by linarith
  filter_upwards [eventually_ge_atTop H, eventually_ge_atTop (20000*B),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (10000*Real.log D))]
    with T ht htB htD
  intro x hx hx'
  have ht' : 2 ≤ T := by linarith [Hge]
  have ht0 : 0 < T := by linarith
  have hx0 := ht0.trans_le hx
  have hlt := (logs ht).1
  obtain ⟨hl, hll⟩ := logs (ht.trans hx)
  have hxl : Real.log x ≤ 2 * Real.log T := by
    have hh := Real.log_le_log hx0 hx'
    rw [Real.log_mul (by norm_num) ht0.ne'] at hh
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) ht']
  have herr : |MGWLS.Nz x - x / (2*π) * Real.log (x/D)| ≤ T * Real.log T / 10000 := by
    refine (hL x (Hge.trans (ht.trans hx))).trans ?_
    refine (div_le_self (mul_nonneg hB.le (by linarith)) hll).trans ?_
    linarith [mul_le_mul_of_nonneg_left hxl hB.le,
      mul_le_mul_of_nonneg_right htB (show 0 ≤ Real.log T by linarith)]
  have hlower : Real.log T - Real.log D ≤ Real.log (x/D) := by
    rw [Real.log_div hx0.ne' hp.ne']
    linarith [Real.log_le_log ht0 hx]
  have hupper : Real.log (x/D) ≤ Real.log T := by
    apply Real.log_le_log (div_pos hx0 hp)
    rw [div_le_iff₀ hp]
    nlinarith
  have hxp : 0 ≤ x/(2*π) := by positivity
  have hxt : x/(2*π) ≤ T := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hcost : x/(2*π) * Real.log D ≤ T * Real.log T / 10000 := by
    have hlD := Real.log_nonneg (show 1 ≤ D by linarith)
    have htD' : 10000 * Real.log D ≤ Real.log T := htD
    linarith [mul_le_mul_of_nonneg_right hxt hlD, mul_le_mul_of_nonneg_left htD' ht0.le]
  constructor
  · linarith [(abs_le.mp herr).1, mul_le_mul_of_nonneg_left hlower hxp]
  · linarith [(abs_le.mp herr).2, mul_le_mul_of_nonneg_left hupper hxp]

private theorem interval_eq (Z : Finset ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∑ y ∈ Z.filter (fun y => a < y ∧ y ≤ b), (mu y : ℝ)) = pre Z b - pre Z a := by
  have hs : Z.filter (fun y => y ≤ a) ⊆ Z.filter (fun y => y ≤ b) := by
    intro y hy
    obtain ⟨hy, hy'⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hy, hy'.trans hab⟩
  unfold pre
  rw [← Finset.sum_sdiff_eq_sub hs]
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_sdiff, not_and, not_le]
  tauto

theorem volumes (hrh : RiemannHypothesis) :
    ∀ᶠ T : ℝ in Filter.atTop, ∃ Z : Finset ℝ, full (3*T) Z ∧ (∀ y ∈ Z, 0 < mu y) ∧
    (317/1000:ℝ)*T*Real.log T ≤ ∑ y ∈ Z.filter (fun y => y ≤ 2*T), (mu y:ℝ) ∧
    (157/1000:ℝ)*T*Real.log T ≤ ∑ y ∈ Z.filter (fun y => T < y ∧ y ≤ (1995/1000)*T), (mu y:ℝ) := by
  obtain ⟨_, _, hS⟩ := ZeroWindow.tables hrh
  filter_upwards [eventually_ge_atTop (1 : ℝ), approxNz hrh] with T ht h
  obtain ⟨Z, hZ⟩ := hS (3*T)
  have hz : full (3*T) Z := hZ.spec
  have hl := Real.log_nonneg ht
  have ht' : 0 ≤ T := by linarith
  have hi := mul_nonneg ht' hl
  have hpi : (10/63 : ℝ) * T ≤ T / (2*π) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left Real.pi_lt_d2.le ht']
  have hmain := mul_le_mul_of_nonneg_right hpi hl
  have hmid : T ≤ (1995/1000)*T := by linarith
  refine ⟨Z, hz, hZ.mult, ?_, ?_⟩
  · change _ ≤ pre Z (2*T)
    rw [prefixEq hrh hz (by linarith)]
    have h2 := (h (2*T) (by linarith) le_rfl).1
    rw [mul_div_assoc] at h2
    linarith
  · rw [interval_eq Z hmid, prefixEq hrh hz (by linarith), prefixEq hrh hz (by linarith)]
    have hm := (h _ hmid (by linarith)).1
    have h1 := (h T le_rfl (by linarith)).2
    rw [mul_div_assoc] at hm
    linarith

end ZDensityWindow

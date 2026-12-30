import Mathlib
import Conjectures.EdgePublic.TothPuncturedLatticeNashExtension
import Conjectures.EdgePublic.TothKilledPropagation
import Conjectures.EdgePublic.TothSubsequentialDust.KilledDecay

open scoped BigOperators Classical
open MeasureTheory Filter Topology Set Matrix

namespace TothSubDust

section MultiPeriodDecay

/-- Elementary MVT step for `h' ≤ -c * h^(1 + 2/d)`:
`(h b)^(-2/d) ≥ (h a)^(-2/d) + (2c/d) * (b - a)` whenever `h > 0` on `[a, b]`. -/
private lemma ode_step_rpow {d : ℕ} (hd : 3 ≤ d) {c a b : ℝ} (hc : 0 < c) (hab : a ≤ b)
    {h h' : ℝ → ℝ} (hcont : ContinuousOn h (Set.Icc a b))
    (hpos : ∀ τ ∈ Set.Icc a b, 0 < h τ)
    (hderiv : ∀ τ ∈ Set.Ioo a b, HasDerivAt h (h' τ) τ ∧
      h' τ ≤ -c * (h τ) ^ ((1 : ℝ) + 2 / (d : ℝ))) :
    (h a) ^ (-(2 : ℝ) / (d : ℝ)) + (2 * c / (d : ℝ)) * (b - a) ≤
      (h b) ^ (-(2 : ℝ) / (d : ℝ)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let p : ℝ := -(2 : ℝ) / (d : ℝ)
  have hp_neg : p < 0 := div_neg_of_neg_of_pos (by norm_num) hd_pos
  let φ : ℝ → ℝ := fun τ => (h τ) ^ p
  have hφ_cont : ContinuousOn φ (Set.Icc a b) :=
    hcont.rpow_const fun τ hτ => Or.inl (hpos τ hτ).ne'
  have hφ_deriv (τ : ℝ) (hτ : τ ∈ Set.Ioo a b) :
      HasDerivAt φ (p * (h τ) ^ (p - 1) * h' τ) τ := by
    have hd1 := (hderiv τ hτ).1.rpow_const (p := p) (Or.inl (hpos τ ⟨hτ.1.le, hτ.2.le⟩).ne')
    convert hd1 using 1; ring
  obtain ⟨τ, hτ, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun τ => p * (h τ) ^ (p - 1) * h' τ)
    hlt hφ_cont (fun τ hτ => hφ_deriv τ hτ)
  have hτ_pos : 0 < h τ := hpos τ ⟨hτ.1.le, hτ.2.le⟩
  have hcoeff_neg : p * (h τ) ^ (p - 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hp_neg.le (Real.rpow_nonneg hτ_pos.le _)
  have hlb : (2 * c / (d : ℝ)) ≤ p * (h τ) ^ (p - 1) * h' τ := by
    have hmul := mul_le_mul_of_nonpos_left (hderiv τ hτ).2 hcoeff_neg
    have hsimp : p * (h τ) ^ (p - 1) * (-c * (h τ) ^ ((1 : ℝ) + 2 / (d : ℝ))) = 2 * c / (d : ℝ) := by
      have hr : (h τ) ^ (p - 1) * (h τ) ^ ((1 : ℝ) + 2 / (d : ℝ)) = 1 := by
        rw [← Real.rpow_add hτ_pos]
        dsimp only [p]
        have hexp : -(2 : ℝ) / (d : ℝ) - 1 + ((1 : ℝ) + 2 / (d : ℝ)) = 0 := by ring
        rw [hexp, Real.rpow_zero]
      calc p * (h τ) ^ (p - 1) * (-c * (h τ) ^ ((1 : ℝ) + 2 / (d : ℝ)))
          = (-p * c) * ((h τ) ^ (p - 1) * (h τ) ^ ((1 : ℝ) + 2 / (d : ℝ))) := by ring
        _ = -p * c := by rw [hr, mul_one]
        _ = 2 * c / (d : ℝ) := by dsimp only [p]; ring
    linarith [hmul, hsimp]
  have hdiv : 2 * c / (d : ℝ) ≤ (φ b - φ a) / (b - a) := hslope ▸ hlb
  have hmul := (le_div_iff₀ (sub_pos.mpr hlt)).mp hdiv
  dsimp only [φ, p] at hmul
  linarith

/-- One-period forward `L²`-inverse-power advance for `killedProp`:
if `u = killedProp(t₁, t₂) *ᵥ v₀` has `0 < ipX u u`, then
`(ipX v₀ v₀)^(-2/d) + (4 / (d * C_nash)) * (t₂ - t₁ - badNashDur) ≤ (ipX u u)^(-2/d)`. -/
private lemma fwd_period_rpow_step {d l M : ℕ} (hd : 3 ≤ d)
    {A₀ C_nash β : ℝ} (hA₀ : 1 ≤ A₀) (hC_nash : 0 < C_nash)
    (hnash : ∀ (B : Finset (Fin d → ℤ)) (x : Fin d → ℤ) (A : ℝ) (v : (Fin d → ℤ) → ℝ),
      A₀ ≤ A →
      (∀ z : Fin d → ℤ, rhoZ d z x ≤ 11 * A → (B.filter (fun y => rhoZ d y z ≤ (M : ℝ))).card < 2 * d) →
      (Function.support v).Finite → (∀ z ∈ B, v z = 0) → (∀ z : Fin d → ℤ, A < rhoZ d z x → v z = 0) →
      (∑' z : Fin d → ℤ, |v z| ^ 2) ^ ((1 : ℝ) + 2 / (d : ℝ)) ≤
        C_nash * (∑' e : (Fin d → ℤ) × Fin d,
          if e.1 ∉ B ∧ Function.update e.1 e.2 (e.1 e.2 + 1) ∉ B
          then (v (Function.update e.1 e.2 (e.1 e.2 + 1)) - v e.1) ^ 2 else 0) *
        (∑' z : Fin d → ℤ, |v z|) ^ ((4 : ℝ) / (d : ℝ)))
    (hβ : 1 ≤ β) (T : Finset (X d l)) {ω : TimedConf (E d l) × (X d l → Bool)}
    (hsim : ω.1.2.1 ∈ simplex ω.1.1 β) (z₀ : Fin d → ℤ) {A : ℝ}
    (hA_lo : A₀ ≤ A) (hL : 2 * A + 4 < ((l + 3 : ℕ) : ℝ))
    {t₁ t₂ : ℝ} (ht1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (ht2 : t₂ ≤ β)
    {v₀ : X d l → ℝ} (hv₀_nn : ∀ x, 0 ≤ v₀ x) (hv₀_L1 : (∑ x : X d l, v₀ x) ≤ 1)
    (hv₀_van : ∀ x ∈ segBlocked d l T ω (segIdxLe ω.1 t₁), v₀ x = 0)
    {t_acc : ℝ} (ht_acc : 0 < ipX v₀ v₀ → t_acc ≤ (ipX v₀ v₀) ^ (-(2 : ℝ) / (d : ℝ))) :
    let u := (killedProp d l β T ω (redZ d l z₀) A t₁ t₂).mulVec v₀
    0 < ipX u u →
      t_acc + (4 / ((d : ℝ) * C_nash)) * ((t₂ - t₁) - badNashDur d l β T z₀ A M ω) ≤
        (ipX u u) ^ (-(2 : ℝ) / (d : ℝ)) := by
  intro u hu_pos
  have hβpos : 0 < β := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set x₀ := redZ d l z₀
  let v : ℕ → X d l → ℝ := fwdVec d l β T ω x₀ A t₁ t₂ v₀
  have hv_last : v (ω.1.1 + 1) = u := fwdVec_last T hsim x₀ A t₁ t₂ v₀
  have hv_mono (k : ℕ) : ipX (v (k + 1)) (v (k + 1)) ≤ ipX (v k) (v k) := by
    by_cases hk : k < ω.1.1 + 1
    · dsimp only [v]
      rw [fwdVec_succ d l β T ω x₀ A t₁ t₂ v₀ hk, killedSegStep_eq_jump_mul_step, ← Matrix.mulVec_mulVec]
      refine ((killedJumpMat_mulVec_props d l T ω x₀ A t₁ t₂ ⟨k, hk⟩ _).2.1).trans ?_
      exact ipX_killedStep_le _ _ _ (fun x hx => fwdVec_support d l β T ω x₀ A t₁ t₂ v₀ k hx) (le_max_left _ _)
    · simp [v, fwdVec, hk]
  have hv_ge (k : ℕ) (hk : k ≤ ω.1.1 + 1) : ipX u u ≤ ipX (v k) (v k) := by
    rw [← hv_last]
    have hanti : ∀ m : ℕ, ipX (v (k + m)) (v (k + m)) ≤ ipX (v k) (v k) := by
      intro m; induction m with
      | zero => exact le_rfl
      | succ m ih => exact (hv_mono (k + m)).trans ih
    have heq : k + (ω.1.1 + 1 - k) = ω.1.1 + 1 := by omega
    simpa only [heq] using hanti (ω.1.1 + 1 - k)
  have hv0_le : ipX (v 0) (v 0) ≤ ipX v₀ v₀ := ipX_projBall_le d l x₀ A v₀
  have hv0_pos : 0 < ipX v₀ v₀ := lt_of_lt_of_le (lt_of_lt_of_le hu_pos (hv_ge 0 (Nat.zero_le _))) hv0_le
  have hstep (k : Fin (ω.1.1 + 1)) :
      (ipX (v k.val) (v k.val)) ^ (-(2 : ℝ) / (d : ℝ)) +
        (4 / ((d : ℝ) * C_nash)) *
          (if isNashGood d l z₀ A M (segBlocked d l T ω k.val) then segDur β ω.1 t₁ t₂ k.val else 0) ≤
      (ipX (v (k.val + 1)) (v (k.val + 1))) ^ (-(2 : ℝ) / (d : ℝ)) := by
    have hvk_pos : 0 < ipX (v k.val) (v k.val) := lt_of_lt_of_le hu_pos (hv_ge k.val (by omega))
    have hvk1_pos : 0 < ipX (v (k.val + 1)) (v (k.val + 1)) := lt_of_lt_of_le hu_pos (hv_ge (k.val + 1) (by omega))
    by_cases hgood : isNashGood d l z₀ A M (segBlocked d l T ω k.val)
    · rw [ite_eq_left hgood]
      let h : ℝ → ℝ := fun τ =>
        ipX ((killedStep d l (segBlocked d l T ω k.val) x₀ A τ).mulVec (v k.val))
            ((killedStep d l (segBlocked d l T ω k.val) x₀ A τ).mulVec (v k.val))
      have hdur_nn : 0 ≤ segDur β ω.1 t₁ t₂ k.val := le_max_left _ _
      have hh0 : h 0 = ipX (v k.val) (v k.val) := by
        dsimp only [h]; rw [killedStep_zero]
        have hproj : (projBall d l x₀ A).mulVec (v k.val) = v k.val := by
          funext z; rw [projBall_mulVec]; split_ifs with hz
          · rfl
          · exact (fwdVec_support d l β T ω x₀ A t₁ t₂ v₀ k.val hz).symm
        rw [hproj]
      have hhend_ge : ipX (v (k.val + 1)) (v (k.val + 1)) ≤ h (segDur β ω.1 t₁ t₂ k.val) := by
        dsimp only [v, h]
        rw [fwdVec_succ d l β T ω x₀ A t₁ t₂ v₀ k.isLt, killedSegStep_eq_jump_mul_step, ← Matrix.mulVec_mulVec]
        exact (killedJumpMat_mulVec_props d l T ω x₀ A t₁ t₂ k _).2.1
      have hh_anti {τ₁ τ₂ : ℝ} (hτ12 : τ₁ ≤ τ₂) : h τ₂ ≤ h τ₁ := by
        dsimp only [h]
        have hadd : τ₂ = (τ₂ - τ₁) + τ₁ := by ring
        rw [hadd, ← killedStep_add, ← Matrix.mulVec_mulVec]
        exact ipX_killedStep_le _ _ _ (fun x hx => killedStep_mulVec_support d l _ x₀ A _ _ hx) (sub_nonneg.mpr hτ12)
      have hh_pos (τ : ℝ) (hτ : τ ∈ Set.Icc 0 (segDur β ω.1 t₁ t₂ k.val)) : 0 < h τ :=
        lt_of_lt_of_le (lt_of_lt_of_le hvk1_pos hhend_ge) (hh_anti hτ.2)
      have hderiv (τ : ℝ) : HasDerivAt h
          (-2 * holeEnergy d l (segBlocked d l T ω k.val)
            ((killedStep d l (segBlocked d l T ω k.val) x₀ A τ).mulVec (v k.val))) τ :=
        hasDerivAt_ipX_killedStep _ x₀ A (fun x hx => fwdVec_support d l β T ω x₀ A t₁ t₂ v₀ k.val hx) τ
      have hode := ode_step_rpow hd (c := 2 / C_nash) (div_pos two_pos hC_nash) hdur_nn
        (continuous_iff_continuousAt.mpr fun τ => (hderiv τ).continuousAt).continuousOn hh_pos
        (fun τ hτ => by
          refine ⟨hderiv τ, ?_⟩
          have hdur_pos : 0 < segDur β ω.1 t₁ t₂ k.val := lt_trans hτ.1 hτ.2
          have hidx := segDur_pos_imp_idx_bounds hβpos hsim k.isLt hdur_pos
          have hvan_k : ∀ z ∈ segBlocked d l T ω k.val, v k.val z = 0 :=
            fwdVec_vanishes hβpos T hsim x₀ A h12 hv₀_van k.val hidx.1 hidx.2
          set w := (killedStep d l (segBlocked d l T ω k.val) x₀ A τ).mulVec (v k.val)
          have hwB : ∀ z ∈ segBlocked d l T ω k.val, w z = 0 :=
            fun z hz => killedStep_mulVec_eq_zero_on_B _ x₀ A τ hvan_k hz
          have hwA : ∀ z, z ∉ ballT d l x₀ A → w z = 0 :=
            fun z hz => killedStep_mulVec_support d l _ x₀ A _ _ hz
          have hvk_nn := fwdVec_nonneg_L1 d l β T ω x₀ A t₁ t₂ hv₀_nn k.val
          have hw_nn := sum_killedStep_mulVec_le (segBlocked d l T ω k.val) x₀ A hτ.1.le hvk_nn.1
          have hwL1 : (∑ z : X d l, |w z|) ≤ 1 := by
            calc (∑ z : X d l, |w z|) = ∑ z : X d l, w z :=
                  Finset.sum_congr rfl fun z _ => abs_of_nonneg (hw_nn.1 z)
              _ ≤ ∑ z : X d l, v k.val z := hw_nn.2
              _ ≤ ∑ z : X d l, v₀ z := hvk_nn.2
              _ ≤ 1 := hv₀_L1
          exact torus_nash_ineq hd hC_nash hnash (by linarith) hA_lo hL hgood hwB hwA hwL1)
      rw [hh0, sub_zero] at hode
      have hconst_eq : 2 * (2 / C_nash) / (d : ℝ) = 4 / ((d : ℝ) * C_nash) := by ring
      rw [hconst_eq] at hode
      exact hode.trans (Real.rpow_le_rpow_of_nonpos hvk1_pos hhend_ge (div_nonpos_of_nonpos_of_nonneg (by norm_num) hd_pos.le))
    · rw [ite_eq_right hgood, mul_zero, add_zero]
      exact Real.rpow_le_rpow_of_nonpos hvk1_pos (hv_mono k.val) (div_nonpos_of_nonpos_of_nonneg (by norm_num) hd_pos.le)
  have hsum_step := Finset.sum_le_sum (s := Finset.univ) fun k : Fin (ω.1.1 + 1) => fun _ => hstep k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_step
  have htele : (∑ k : Fin (ω.1.1 + 1), (ipX (v (k.val + 1)) (v (k.val + 1))) ^ (-(2 : ℝ) / (d : ℝ))) -
      (∑ k : Fin (ω.1.1 + 1), (ipX (v k.val) (v k.val)) ^ (-(2 : ℝ) / (d : ℝ))) =
      (ipX u u) ^ (-(2 : ℝ) / (d : ℝ)) - (ipX (v 0) (v 0)) ^ (-(2 : ℝ) / (d : ℝ)) := by
    rw [← Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun k =>
      (ipX (v (k + 1)) (v (k + 1))) ^ (-(2 : ℝ) / (d : ℝ)) - (ipX (v k) (v k)) ^ (-(2 : ℝ) / (d : ℝ))),
      Finset.sum_range_sub (fun k => (ipX (v k) (v k)) ^ (-(2 : ℝ) / (d : ℝ))), hv_last]
  have hgood_ge : (t₂ - t₁) - badNashDur d l β T z₀ A M ω ≤
      ∑ k : Fin (ω.1.1 + 1),
        if isNashGood d l z₀ A M (segBlocked d l T ω k.val) then segDur β ω.1 t₁ t₂ k.val else 0 := by
    have htot := sum_segDur_eq hβpos hsim ht1 h12 ht2
    have hsplit : (∑ k : Fin (ω.1.1 + 1), segDur β ω.1 t₁ t₂ k.val) =
        (∑ k : Fin (ω.1.1 + 1), if isNashGood d l z₀ A M (segBlocked d l T ω k.val) then segDur β ω.1 t₁ t₂ k.val else 0) +
        (∑ k : Fin (ω.1.1 + 1), if ¬ isNashGood d l z₀ A M (segBlocked d l T ω k.val) then segDur β ω.1 t₁ t₂ k.val else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    have hbad_le : (∑ k : Fin (ω.1.1 + 1),
        if ¬ isNashGood d l z₀ A M (segBlocked d l T ω k.val) then segDur β ω.1 t₁ t₂ k.val else 0) ≤
        badNashDur d l β T z₀ A M ω := by
      unfold badNashDur
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hg : ¬ isNashGood d l z₀ A M (segBlocked d l T ω k.val)
      · rw [ite_eq_left hg, ite_eq_left hg]; exact segDur_le_ringTime_diff hβpos hsim t₁ t₂ k.isLt
      · rw [ite_eq_right hg, ite_eq_right hg]
    linarith
  have hv0_rpow : (ipX v₀ v₀) ^ (-(2 : ℝ) / (d : ℝ)) ≤ (ipX (v 0) (v 0)) ^ (-(2 : ℝ) / (d : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hu_pos (hv_ge 0 (Nat.zero_le _))) hv0_le
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hd_pos.le)
  have hmul_good := mul_le_mul_of_nonneg_left hgood_ge (by positivity : 0 ≤ 4 / ((d : ℝ) * C_nash))
  linarith [ht_acc hv0_pos, hv0_rpow, htele, hsum_step, hmul_good]

/-- One-period backward `L²`-inverse-power advance for `killedPropᵀ`. -/
private lemma back_period_rpow_step {d l M : ℕ} (hd : 3 ≤ d)
    {A₀ C_nash β : ℝ} (hA₀ : 1 ≤ A₀) (hC_nash : 0 < C_nash)
    (hnash : ∀ (B : Finset (Fin d → ℤ)) (x : Fin d → ℤ) (A : ℝ) (v : (Fin d → ℤ) → ℝ),
      A₀ ≤ A →
      (∀ z : Fin d → ℤ, rhoZ d z x ≤ 11 * A → (B.filter (fun y => rhoZ d y z ≤ (M : ℝ))).card < 2 * d) →
      (Function.support v).Finite → (∀ z ∈ B, v z = 0) → (∀ z : Fin d → ℤ, A < rhoZ d z x → v z = 0) →
      (∑' z : Fin d → ℤ, |v z| ^ 2) ^ ((1 : ℝ) + 2 / (d : ℝ)) ≤
        C_nash * (∑' e : (Fin d → ℤ) × Fin d,
          if e.1 ∉ B ∧ Function.update e.1 e.2 (e.1 e.2 + 1) ∉ B
          then (v (Function.update e.1 e.2 (e.1 e.2 + 1)) - v e.1) ^ 2 else 0) *
        (∑' z : Fin d → ℤ, |v z|) ^ ((4 : ℝ) / (d : ℝ)))
    (hβ : 1 ≤ β) (T : Finset (X d l)) {ω : TimedConf (E d l) × (X d l → Bool)}
    (hsim : ω.1.2.1 ∈ simplex ω.1.1 β) (z₀ : Fin d → ℤ) {A : ℝ}
    (hA_lo : A₀ ≤ A) (hL : 2 * A + 4 < ((l + 3 : ℕ) : ℝ))
    {t₁ t₂ : ℝ} (ht1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (ht2 : t₂ ≤ β)
    {v₀ : X d l → ℝ} (hv₀_nn : ∀ x, 0 ≤ v₀ x) (hv₀_L1 : (∑ x : X d l, v₀ x) ≤ 1)
    (hv₀_van : ∀ y ∈ segBlocked d l T ω (segIdxLe ω.1 t₂), v₀ y = 0)
    {t_acc : ℝ} (ht_acc : 0 < ipX v₀ v₀ → t_acc ≤ (ipX v₀ v₀) ^ (-(2 : ℝ) / (d : ℝ))) :
    let u := (killedProp d l β T ω (redZ d l z₀) A t₁ t₂).transpose.mulVec v₀
    0 < ipX u u →
      t_acc + (4 / ((d : ℝ) * C_nash)) * ((t₂ - t₁) - badNashDur d l β T z₀ A M ω) ≤
        (ipX u u) ^ (-(2 : ℝ) / (d : ℝ)) := by
  intro u hu_pos
  have hβpos : 0 < β := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set x₀ := redZ d l z₀
  let v : ℕ → X d l → ℝ := backVec d l β T ω x₀ A t₁ t₂ v₀
  have hv_last : v (ω.1.1 + 1) = u := backVec_last T hsim x₀ A t₁ t₂ v₀
  have hv_mono (m : ℕ) : ipX (v (m + 1)) (v (m + 1)) ≤ ipX (v m) (v m) := by
    by_cases hm : m < ω.1.1 + 1
    · dsimp only [v]
      rw [backVec_succ d l β T ω x₀ A t₁ t₂ v₀ hm, killedSegStep_transpose_eq, ← Matrix.mulVec_mulVec]
      refine (ipX_killedStep_le _ _ _ (fun x hx => by
        have h1 := (killedJumpMat_mulVec_props d l T ω x₀ A t₁ t₂ ⟨ω.1.1 - m, by omega⟩ (backVec d l β T ω x₀ A t₁ t₂ v₀ m)).1 x hx
        exact h1) (le_max_left _ _)).trans ?_
      exact (killedJumpMat_mulVec_props d l T ω x₀ A t₁ t₂ ⟨ω.1.1 - m, by omega⟩ (backVec d l β T ω x₀ A t₁ t₂ v₀ m)).2.1
    · simp [v, backVec, hm]
  have hv_ge (m : ℕ) (hm : m ≤ ω.1.1 + 1) : ipX u u ≤ ipX (v m) (v m) := by
    rw [← hv_last]
    have hanti : ∀ k : ℕ, ipX (v (m + k)) (v (m + k)) ≤ ipX (v m) (v m) := by
      intro k; induction k with
      | zero => exact le_rfl
      | succ k ih => exact (hv_mono (m + k)).trans ih
    have heq : m + (ω.1.1 + 1 - m) = ω.1.1 + 1 := by omega
    simpa only [heq] using hanti (ω.1.1 + 1 - m)
  have hv0_le : ipX (v 0) (v 0) ≤ ipX v₀ v₀ := ipX_projBall_le d l x₀ A v₀
  have hv0_pos : 0 < ipX v₀ v₀ := lt_of_lt_of_le (lt_of_lt_of_le hu_pos (hv_ge 0 (Nat.zero_le _))) hv0_le
  have hstep (m : Fin (ω.1.1 + 1)) :
      (ipX (v m.val) (v m.val)) ^ (-(2 : ℝ) / (d : ℝ)) +
        (4 / ((d : ℝ) * C_nash)) *
          (if isNashGood d l z₀ A M (segBlocked d l T ω (ω.1.1 - m.val))
            then segDur β ω.1 t₁ t₂ (ω.1.1 - m.val) else 0) ≤
      (ipX (v (m.val + 1)) (v (m.val + 1))) ^ (-(2 : ℝ) / (d : ℝ)) := by
    have hvm_pos : 0 < ipX (v m.val) (v m.val) := lt_of_lt_of_le hu_pos (hv_ge m.val (by omega))
    have hvm1_pos : 0 < ipX (v (m.val + 1)) (v (m.val + 1)) := lt_of_lt_of_le hu_pos (hv_ge (m.val + 1) (by omega))
    by_cases hgood : isNashGood d l z₀ A M (segBlocked d l T ω (ω.1.1 - m.val))
    · rw [ite_eq_left hgood]
      let w0 : X d l → ℝ := (killedJumpMat d l T ω x₀ A t₁ t₂ ⟨ω.1.1 - m.val, by omega⟩).mulVec (v m.val)
      have hw0_supp : ∀ x, x ∉ ballT d l x₀ A → w0 x = 0 :=
        (killedJumpMat_mulVec_props d l T ω x₀ A t₁ t₂ ⟨ω.1.1 - m.val, by omega⟩ (v m.val)).1
      let h : ℝ → ℝ := fun τ =>
        ipX ((killedStep d l (segBlocked d l T ω (ω.1.1 - m.val)) x₀ A τ).mulVec w0)
            ((killedStep d l (segBlocked d l T ω (ω.1.1 - m.val)) x₀ A τ).mulVec w0)
      have hdur_nn : 0 ≤ segDur β ω.1 t₁ t₂ (ω.1.1 - m.val) := le_max_left _ _
      have hh0_le : h 0 ≤ ipX (v m.val) (v m.val) := by
        dsimp only [h]; rw [killedStep_zero]
        have hproj : (projBall d l x₀ A).mulVec w0 = w0 := by
          funext z; rw [projBall_mulVec]; split_ifs with hz
          · rfl
          · exact (hw0_supp z hz).symm
        rw [hproj]
        exact (killedJumpMat_mulVec_props d l T ω x₀ A t₁ t₂ ⟨ω.1.1 - m.val, by omega⟩ (v m.val)).2.1
      have hhend_eq : h (segDur β ω.1 t₁ t₂ (ω.1.1 - m.val)) = ipX (v (m.val + 1)) (v (m.val + 1)) := by
        dsimp only [h, w0, v]
        rw [backVec_succ d l β T ω x₀ A t₁ t₂ v₀ m.isLt, killedSegStep_transpose_eq, ← Matrix.mulVec_mulVec]
      have hh_anti {τ₁ τ₂ : ℝ} (hτ12 : τ₁ ≤ τ₂) : h τ₂ ≤ h τ₁ := by
        dsimp only [h]
        have hadd : τ₂ = (τ₂ - τ₁) + τ₁ := by ring
        rw [hadd, ← killedStep_add, ← Matrix.mulVec_mulVec]
        exact ipX_killedStep_le _ _ _ (fun x hx => killedStep_mulVec_support d l _ x₀ A _ _ hx) (sub_nonneg.mpr hτ12)
      have hh_pos (τ : ℝ) (hτ : τ ∈ Set.Icc 0 (segDur β ω.1 t₁ t₂ (ω.1.1 - m.val))) : 0 < h τ :=
        lt_of_lt_of_le (by rwa [hhend_eq]) (hh_anti hτ.2)
      have hderiv (τ : ℝ) : HasDerivAt h
          (-2 * holeEnergy d l (segBlocked d l T ω (ω.1.1 - m.val))
            ((killedStep d l (segBlocked d l T ω (ω.1.1 - m.val)) x₀ A τ).mulVec w0)) τ :=
        hasDerivAt_ipX_killedStep _ x₀ A hw0_supp τ
      have hode := ode_step_rpow hd (c := 2 / C_nash) (div_pos two_pos hC_nash) hdur_nn
        (continuous_iff_continuousAt.mpr fun τ => (hderiv τ).continuousAt).continuousOn hh_pos
        (fun τ hτ => by
          refine ⟨hderiv τ, ?_⟩
          have hdur_pos : 0 < segDur β ω.1 t₁ t₂ (ω.1.1 - m.val) := lt_trans hτ.1 hτ.2
          have hidx := segDur_pos_imp_idx_bounds hβpos hsim (show ω.1.1 - m.val < ω.1.1 + 1 by omega) hdur_pos
          have hvan_w0 : ∀ z ∈ segBlocked d l T ω (ω.1.1 - m.val), w0 z = 0 :=
            backVec_jump_vanishes hβpos T hsim x₀ A h12 hv₀_van m.val m.isLt hidx.1 hidx.2
          set w := (killedStep d l (segBlocked d l T ω (ω.1.1 - m.val)) x₀ A τ).mulVec w0
          have hwB : ∀ z ∈ segBlocked d l T ω (ω.1.1 - m.val), w z = 0 :=
            fun z hz => killedStep_mulVec_eq_zero_on_B _ x₀ A τ hvan_w0 hz
          have hwA : ∀ z, z ∉ ballT d l x₀ A → w z = 0 :=
            fun z hz => killedStep_mulVec_support d l _ x₀ A _ _ hz
          have hvm_nn := backVec_nonneg_L1 d l β T ω x₀ A t₁ t₂ hv₀_nn m.val
          have hw0_nn := (killedJumpMat_mulVec_props d l T ω x₀ A t₁ t₂ ⟨ω.1.1 - m.val, by omega⟩ (v m.val)).2.2 hvm_nn.1
          have hw_nn := sum_killedStep_mulVec_le (segBlocked d l T ω (ω.1.1 - m.val)) x₀ A hτ.1.le hw0_nn.1
          have hwL1 : (∑ z : X d l, |w z|) ≤ 1 := by
            calc (∑ z : X d l, |w z|) = ∑ z : X d l, w z :=
                  Finset.sum_congr rfl fun z _ => abs_of_nonneg (hw_nn.1 z)
              _ ≤ ∑ z : X d l, w0 z := hw_nn.2
              _ ≤ ∑ z : X d l, v m.val z := hw0_nn.2
              _ ≤ ∑ z : X d l, v₀ z := hvm_nn.2
              _ ≤ 1 := hv₀_L1
          exact torus_nash_ineq hd hC_nash hnash (by linarith) hA_lo hL hgood hwB hwA hwL1)
      rw [hhend_eq, sub_zero] at hode
      have hconst_eq : 2 * (2 / C_nash) / (d : ℝ) = 4 / ((d : ℝ) * C_nash) := by ring
      rw [hconst_eq] at hode
      have hh0_rpow : (ipX (v m.val) (v m.val)) ^ (-(2 : ℝ) / (d : ℝ)) ≤ (h 0) ^ (-(2 : ℝ) / (d : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (hh_pos 0 ⟨le_rfl, hdur_nn⟩) hh0_le
          (div_nonpos_of_nonpos_of_nonneg (by norm_num) hd_pos.le)
      linarith [hode, hh0_rpow]
    · rw [ite_eq_right hgood, mul_zero, add_zero]
      exact Real.rpow_le_rpow_of_nonpos hvm1_pos (hv_mono m.val) (div_nonpos_of_nonpos_of_nonneg (by norm_num) hd_pos.le)
  have hsum_step := Finset.sum_le_sum (s := Finset.univ) fun m : Fin (ω.1.1 + 1) => fun _ => hstep m
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_step
  have htele : (∑ m : Fin (ω.1.1 + 1), (ipX (v (m.val + 1)) (v (m.val + 1))) ^ (-(2 : ℝ) / (d : ℝ))) -
      (∑ m : Fin (ω.1.1 + 1), (ipX (v m.val) (v m.val)) ^ (-(2 : ℝ) / (d : ℝ))) =
      (ipX u u) ^ (-(2 : ℝ) / (d : ℝ)) - (ipX (v 0) (v 0)) ^ (-(2 : ℝ) / (d : ℝ)) := by
    rw [← Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun m =>
      (ipX (v (m + 1)) (v (m + 1))) ^ (-(2 : ℝ) / (d : ℝ)) - (ipX (v m) (v m)) ^ (-(2 : ℝ) / (d : ℝ))),
      Finset.sum_range_sub (fun m => (ipX (v m) (v m)) ^ (-(2 : ℝ) / (d : ℝ))), hv_last]
  have hrev_sum : (∑ m : Fin (ω.1.1 + 1),
      if isNashGood d l z₀ A M (segBlocked d l T ω (ω.1.1 - m.val))
      then segDur β ω.1 t₁ t₂ (ω.1.1 - m.val) else 0) =
      ∑ k : Fin (ω.1.1 + 1),
        if isNashGood d l z₀ A M (segBlocked d l T ω k.val) then segDur β ω.1 t₁ t₂ k.val else 0 := by
    have hbij := Equiv.sum_comp (Fin.revPerm (n := ω.1.1 + 1)) (fun k : Fin (ω.1.1 + 1) =>
      if isNashGood d l z₀ A M (segBlocked d l T ω k.val) then segDur β ω.1 t₁ t₂ k.val else 0)
    refine (Finset.sum_congr rfl fun m _ => ?_).trans hbij
    have hrev_val : (Fin.revPerm m).val = ω.1.1 - m.val := by
      simp [Fin.revPerm, Fin.rev]
    rw [hrev_val]
  rw [hrev_sum] at hsum_step
  have hgood_ge : (t₂ - t₁) - badNashDur d l β T z₀ A M ω ≤
      ∑ k : Fin (ω.1.1 + 1),
        if isNashGood d l z₀ A M (segBlocked d l T ω k.val) then segDur β ω.1 t₁ t₂ k.val else 0 := by
    have htot := sum_segDur_eq hβpos hsim ht1 h12 ht2
    have hsplit : (∑ k : Fin (ω.1.1 + 1), segDur β ω.1 t₁ t₂ k.val) =
        (∑ k : Fin (ω.1.1 + 1), if isNashGood d l z₀ A M (segBlocked d l T ω k.val) then segDur β ω.1 t₁ t₂ k.val else 0) +
        (∑ k : Fin (ω.1.1 + 1), if ¬ isNashGood d l z₀ A M (segBlocked d l T ω k.val) then segDur β ω.1 t₁ t₂ k.val else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    have hbad_le : (∑ k : Fin (ω.1.1 + 1),
        if ¬ isNashGood d l z₀ A M (segBlocked d l T ω k.val) then segDur β ω.1 t₁ t₂ k.val else 0) ≤
        badNashDur d l β T z₀ A M ω := by
      unfold badNashDur
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hg : ¬ isNashGood d l z₀ A M (segBlocked d l T ω k.val)
      · rw [ite_eq_left hg, ite_eq_left hg]; exact segDur_le_ringTime_diff hβpos hsim t₁ t₂ k.isLt
      · rw [ite_eq_right hg, ite_eq_right hg]
    linarith only [htot, hsplit, hbad_le]
  have hv0_rpow : (ipX v₀ v₀) ^ (-(2 : ℝ) / (d : ℝ)) ≤ (ipX (v 0) (v 0)) ^ (-(2 : ℝ) / (d : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hu_pos (hv_ge 0 (Nat.zero_le _))) hv0_le
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hd_pos.le)
  have hmul_good := mul_le_mul_of_nonneg_left hgood_ge (by positivity : 0 ≤ 4 / ((d : ℝ) * C_nash))
  linarith only [ht_acc hv0_pos, hv0_rpow, htele, hsum_step, hmul_good]

/-- `killedProp(0, β)` preserves vanishing on `contBlocked0`, nonnegativity, and `L¹ ≤ 1`. -/
private lemma killedProp_mulVec_preserves {d l : ℕ} {β : ℝ} (hβ : 0 < β) (T : Finset (X d l))
    {ω : TimedConf (E d l) × (X d l → Bool)} (hsim : ω.1.2.1 ∈ simplex ω.1.1 β)
    (x₀ : X d l) (A : ℝ) {v : X d l → ℝ} (hv_nn : ∀ x, 0 ≤ v x) (hv_L1 : (∑ x : X d l, v x) ≤ 1)
    (hv_van : ∀ x ∈ contBlocked0 d l T ω, v x = 0) :
    let w := (killedProp d l β T ω x₀ A 0 β).mulVec v
    (∀ x, 0 ≤ w x) ∧ (∑ x : X d l, w x) ≤ 1 ∧ (∀ x ∈ contBlocked0 d l T ω, w x = 0) := by
  intro w
  have hw_eq : w = fwdVec d l β T ω x₀ A 0 β v (ω.1.1 + 1) := (fwdVec_last T hsim x₀ A 0 β v).symm
  have hnn := fwdVec_nonneg_L1 d l β T ω x₀ A 0 β hv_nn (ω.1.1 + 1)
  rw [← hw_eq] at hnn
  refine ⟨hnn.1, hnn.2.trans hv_L1, fun x hx => ?_⟩
  rw [hw_eq, fwdVec_succ d l β T ω x₀ A 0 β v (Nat.lt_succ_self _), killedSegStep_eq_jump_mul_step,
    ← Matrix.mulVec_mulVec]
  unfold killedJumpMat
  rw [dite_eq_right (lt_irrefl _), projBall_mulVec]
  split_ifs
  · have hvan_last : ∀ y ∈ segBlocked d l T ω ω.1.1, fwdVec d l β T ω x₀ A 0 β v ω.1.1 y = 0 :=
      fwdVec_vanishes hβ T hsim x₀ A hβ.le
        (fun y hy => hv_van y (by rwa [segIdxLe_zero hsim, segBlocked_zero_eq_contBlocked0] at hy))
        ω.1.1 (by rw [segIdxLe_zero hsim]; exact Nat.zero_le _) (by rw [segIdxLe_beta hsim])
    exact killedStep_mulVec_eq_zero_on_B _ x₀ A _ hvan_last (by rwa [segBlocked_last_eq_contBlocked0])
  · rfl

/-- `killedProp(0, t₂)ᵀ` preserves nonnegativity, `L¹ ≤ 1`, and maps `segBlocked(t₂)`-vanishing to `contBlocked0`-vanishing. -/
private lemma killedProp_transpose_mulVec_preserves {d l : ℕ} {β : ℝ} (hβ : 0 < β) (T : Finset (X d l))
    {ω : TimedConf (E d l) × (X d l → Bool)} (hsim : ω.1.2.1 ∈ simplex ω.1.1 β)
    (x₀ : X d l) (A : ℝ) {t₂ : ℝ} (ht2_nn : 0 ≤ t₂) (_ht2_le : t₂ ≤ β)
    {v : X d l → ℝ} (hv_nn : ∀ x, 0 ≤ v x) (hv_L1 : (∑ x : X d l, v x) ≤ 1)
    (hv_van : ∀ y ∈ segBlocked d l T ω (segIdxLe ω.1 t₂), v y = 0) :
    let w := (killedProp d l β T ω x₀ A 0 t₂).transpose.mulVec v
    (∀ x, 0 ≤ w x) ∧ (∑ x : X d l, w x) ≤ 1 ∧ (∀ x ∈ contBlocked0 d l T ω, w x = 0) := by
  intro w
  have hw_eq : w = backVec d l β T ω x₀ A 0 t₂ v (ω.1.1 + 1) := (backVec_last T hsim x₀ A 0 t₂ v).symm
  have hnn := backVec_nonneg_L1 d l β T ω x₀ A 0 t₂ hv_nn (ω.1.1 + 1)
  rw [← hw_eq] at hnn
  refine ⟨hnn.1, hnn.2.trans hv_L1, fun x hx => ?_⟩
  rw [hw_eq, backVec_succ d l β T ω x₀ A 0 t₂ v (Nat.lt_succ_self _), killedSegStep_transpose_eq,
    ← Matrix.mulVec_mulVec]
  have hsub : ω.1.1 - ω.1.1 = 0 := Nat.sub_self _
  have hx0 : x ∈ segBlocked d l T ω (ω.1.1 - ω.1.1) := by
    rwa [hsub, segBlocked_zero_eq_contBlocked0]
  have hvan_j := backVec_jump_vanishes hβ T hsim x₀ A ht2_nn hv_van ω.1.1 (Nat.lt_succ_self _)
    (by rw [hsub, segIdxLe_zero hsim]) (by rw [hsub]; exact Nat.zero_le _)
  exact killedStep_mulVec_eq_zero_on_B _ x₀ A _ hvan_j hx0

/-- Main pointwise decay bound for BOTH single-period `killedProp` AND multi-period `killedProp(0,u) * killedProp(0,β)^(s₀-1)`. -/
theorem killedProp_multiperiod_decay_constants (d : ℕ) (hd : 3 ≤ d) :
    ∃ (M_nash : ℕ) (A₀ C_dec : ℝ),
      20 * d + 20 < M_nash ∧ 1 ≤ A₀ ∧ 0 < C_dec ∧
      -- (1) Single-period decay over any interval `[t₁, t₂] ⊆ [0, β]` of length `≥ β / 3`
      (∀ {l : ℕ} {β : ℝ}, 1 ≤ β →
        ∀ (T : Finset (X d l)) {ω : TimedConf (E d l) × (X d l → Bool)},
          ω.1.2.1 ∈ simplex ω.1.1 β →
        ∀ (z₀ : Fin d → ℤ) {A : ℝ}, A₀ ≤ A → 2 * A + 4 < ((l + 3 : ℕ) : ℝ) →
          badNashDur d l β T z₀ A M_nash ω ≤ β / 100 →
        ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → β / 3 ≤ t₂ - t₁ → t₂ ≤ β →
        ∀ (x y : X d l),
          x ∉ segBlocked d l T ω (segIdxLe ω.1 t₁) →
          y ∉ segBlocked d l T ω (segIdxLe ω.1 t₂) →
          killedProp d l β T ω (redZ d l z₀) A t₁ t₂ y x ≤ C_dec * β ^ (-(d : ℝ) / 2)) ∧
      -- (2) Multi-period decay for `killedProp(0, u) * killedProp(0, β)^(s₀ - 1)` (`s₀ ≥ 1`, `u ∈ [β/3, 2β/3]`)
      (∀ {l : ℕ} {β : ℝ}, 1 ≤ β →
        ∀ (T : Finset (X d l)) {ω : TimedConf (E d l) × (X d l → Bool)},
          ω.1.2.1 ∈ simplex ω.1.1 β →
        ∀ (z₀ : Fin d → ℤ) {A : ℝ}, A₀ ≤ A → 2 * A + 4 < ((l + 3 : ℕ) : ℝ) →
          badNashDur d l β T z₀ A M_nash ω ≤ β / 100 →
        ∀ {s₀ : ℕ} {u : ℝ}, 1 ≤ s₀ → β / 3 ≤ u → u ≤ 2 * β / 3 →
        ∀ (x y : X d l),
          x ∉ contBlocked0 d l T ω →
          y ∉ segBlocked d l T ω (segIdxLe ω.1 u) →
          ((killedProp d l β T ω (redZ d l z₀) A 0 u) *
            (killedProp d l β T ω (redZ d l z₀) A 0 β) ^ (s₀ - 1)) y x ≤
              C_dec * ((s₀ : ℝ) * β) ^ (-(d : ℝ) / 2)) := by
  obtain ⟨M_nash, A₀, C_nash, hM_gt, hA₀, hC_nash, _, hnash_all⟩ :=
    Conjectures.EdgePublic.TothPuncturedLatticeNashExtension d hd
  have hnash : ∀ (B : Finset (Fin d → ℤ)) (x : Fin d → ℤ) (A : ℝ) (v : (Fin d → ℤ) → ℝ),
      A₀ ≤ A →
      (∀ z : Fin d → ℤ, rhoZ d z x ≤ 11 * A → (B.filter (fun y => rhoZ d y z ≤ (M_nash : ℝ))).card < 2 * d) →
      (Function.support v).Finite → (∀ z ∈ B, v z = 0) → (∀ z : Fin d → ℤ, A < rhoZ d z x → v z = 0) →
      (∑' z : Fin d → ℤ, |v z| ^ 2) ^ ((1 : ℝ) + 2 / (d : ℝ)) ≤
        C_nash * (∑' e : (Fin d → ℤ) × Fin d,
          if e.1 ∉ B ∧ Function.update e.1 e.2 (e.1 e.2 + 1) ∉ B
          then (v (Function.update e.1 e.2 (e.1 e.2 + 1)) - v e.1) ^ 2 else 0) *
        (∑' z : Fin d → ℤ, |v z|) ^ ((4 : ℝ) / (d : ℝ)) :=
    fun B x A v hA hsp hfin hvB hvA => (hnash_all B x A v hA hsp hfin hvB hvA).2
  have ha_pos : 0 < 2 / C_nash := div_pos two_pos hC_nash
  obtain ⟨_, hprop2⟩ := Conjectures.EdgePublic.TothKilledPropagation d hd
  obtain ⟨C_dec1, hC_dec1, hdecay1⟩ := hprop2 (2 / C_nash) ha_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set c_rate : ℝ := 4 / ((d : ℝ) * C_nash)
  have hc_rate : 0 < c_rate := by positivity
  set C_dec_multi : ℝ := (c_rate / 12) ^ (-(d : ℝ) / 2)
  have hC_multi_pos : 0 < C_dec_multi := Real.rpow_pos_of_pos (by positivity) _
  set C_dec : ℝ := max C_dec1 C_dec_multi
  have hC_dec : 0 < C_dec := lt_of_lt_of_le hC_dec1 (le_max_left _ _)
  have hsingle : ∀ {l : ℕ} {β : ℝ}, 1 ≤ β →
      ∀ (T : Finset (X d l)) {ω : TimedConf (E d l) × (X d l → Bool)},
        ω.1.2.1 ∈ simplex ω.1.1 β →
      ∀ (z₀ : Fin d → ℤ) {A : ℝ}, A₀ ≤ A → 2 * A + 4 < ((l + 3 : ℕ) : ℝ) →
        badNashDur d l β T z₀ A M_nash ω ≤ β / 100 →
      ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → β / 3 ≤ t₂ - t₁ → t₂ ≤ β →
      ∀ (x y : X d l),
        x ∉ segBlocked d l T ω (segIdxLe ω.1 t₁) →
        y ∉ segBlocked d l T ω (segIdxLe ω.1 t₂) →
        killedProp d l β T ω (redZ d l z₀) A t₁ t₂ y x ≤ C_dec1 * β ^ (-(d : ℝ) / 2) := by
    intro l β hβ T ω hsim z₀ A hA_lo hL hbad t₁ t₂ ht1 hdur ht2 x y hx_not hy_not
    have hβpos : 0 < β := by linarith
    set x₀ := redZ d l z₀
    set t_mid := (t₁ + t₂) / 2
    have h1m : t₁ ≤ t_mid := by unfold t_mid; linarith
    have hm2 : t_mid ≤ t₂ := by unfold t_mid; linarith
    have hdur1 : β / 6 ≤ t_mid - t₁ := by unfold t_mid; linarith
    have hdur2 : β / 6 ≤ t₂ - t_mid := by unfold t_mid; linarith
    have hmul : killedProp d l β T ω x₀ A t_mid t₂ * killedProp d l β T ω x₀ A t₁ t_mid =
        killedProp d l β T ω x₀ A t₁ t₂ :=
      killedProp_mul hβpos T ω x₀ A ht1 h1m hm2 ht2
    let u : X d l → ℝ :=
      (killedProp d l β T ω x₀ A t₁ t_mid).mulVec (fun w => if w = x then 1 else 0)
    let v : X d l → ℝ :=
      (killedProp d l β T ω x₀ A t_mid t₂).transpose.mulVec (fun w => if w = y then 1 else 0)
    have hsum_eq : killedProp d l β T ω x₀ A t₁ t₂ y x = ∑ w : X d l, u w * v w := by
      rw [← hmul, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hu : u w = killedProp d l β T ω x₀ A t₁ t_mid w x := by
        simp only [u, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single x]
        · simp
        · intro z _ hz; simp [hz]
        · intro hm; exact absurd (Finset.mem_univ x) hm
      have hv : v w = killedProp d l β T ω x₀ A t_mid t₂ y w := by
        simp only [v, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        rw [Finset.sum_eq_single y]
        · simp
        · intro z _ hz; simp [hz]
        · intro hm; exact absurd (Finset.mem_univ y) hm
      rw [hu, hv, mul_comm]
    have hprof_u := killedProp_profile_fwd hd hA₀ hC_nash hnash hβ T hsim z₀ hA_lo hL hbad
      ht1 hdur1 (hm2.trans ht2) hx_not
    have hprof_v := killedProp_profile_back hd hA₀ hC_nash hnash hβ T hsim z₀ hA_lo hL hbad
      (ht1.trans h1m) hdur2 ht2 hy_not
    have hdec_uv := hdecay1 β hβ (X d l) u v hprof_u hprof_v
    have hnn : 0 ≤ killedProp d l β T ω x₀ A t₁ t₂ y x :=
      (killedProp_bounds d l β T ω x₀ A t₁ t₂).1 y x
    rw [hsum_eq] at hnn ⊢
    rwa [abs_of_nonneg hnn] at hdec_uv
  refine ⟨M_nash, A₀, C_dec, hM_gt, hA₀, hC_dec, ?_, ?_⟩
  · intro l β hβ T ω hsim z₀ A hA_lo hL hbad t₁ t₂ ht1 hdur ht2 x y hx_not hy_not
    exact (hsingle hβ T hsim z₀ hA_lo hL hbad ht1 hdur ht2 x y hx_not hy_not).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _))
  · intro l β hβ T ω hsim z₀ A hA_lo hL hbad s₀ u hs₀ hu_lo hu_hi x y hx_not hy_not
    have hβpos : 0 < β := by linarith
    set x₀ := redZ d l z₀
    set Q := killedProp d l β T ω x₀ A 0 β
    set Qu := killedProp d l β T ω x₀ A 0 u
    by_cases hs1 : s₀ = 1
    · subst hs1
      simp only [Nat.sub_self, pow_zero, Matrix.mul_one, Nat.cast_one, one_mul]
      have hx0 : x ∉ segBlocked d l T ω (segIdxLe ω.1 0) := by
        rwa [segIdxLe_zero hsim, segBlocked_zero_eq_contBlocked0]
      exact (hsingle hβ T hsim z₀ hA_lo hL hbad le_rfl (by linarith) (by linarith) x y hx0 hy_not).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hβpos.le _))
    · have hs2 : 2 ≤ s₀ := by omega
      let k₁ : ℕ := s₀ / 2
      let k₂ : ℕ := s₀ - 1 - k₁
      have hk_sum : k₂ + k₁ = s₀ - 1 := by omega
      have hsplit_mat : Qu * Q ^ (s₀ - 1) = (Qu * Q ^ k₂) * Q ^ k₁ := by
        rw [← hk_sum, pow_add, Matrix.mul_assoc]
      let δx : X d l → ℝ := fun z => if z = x then 1 else 0
      let δy : X d l → ℝ := fun z => if z = y then 1 else 0
      let u_vec : X d l → ℝ := (Q ^ k₁).mulVec δx
      let v_vec : X d l → ℝ := (Qu * Q ^ k₂).transpose.mulVec δy
      have hentry_eq : (Qu * Q ^ (s₀ - 1)) y x = ipX u_vec v_vec := by
        rw [hsplit_mat, Matrix.mul_apply]
        unfold ipX
        refine Finset.sum_congr rfl fun w _ => ?_
        have huw : u_vec w = (Q ^ k₁) w x := by
          simp only [u_vec, δx, Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single x]
          · simp
          · intro z _ hz; simp [hz]
          · intro hm; exact absurd (Finset.mem_univ x) hm
        have hvw : v_vec w = (Qu * Q ^ k₂) y w := by
          simp only [v_vec, δy, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          rw [Finset.sum_eq_single y]
          · simp
          · intro z _ hz; simp [hz]
          · intro hm; exact absurd (Finset.mem_univ y) hm
        rw [huw, hvw, mul_comm]
      -- Iterated forward L² bound for `Q ^ k *ᵥ δx`
      have hfwd_iter : ∀ k : ℕ,
          let w := (Q ^ k).mulVec δx
          (∀ z, 0 ≤ w z) ∧ (∑ z : X d l, w z) ≤ 1 ∧ (∀ z ∈ contBlocked0 d l T ω, w z = 0) ∧
          (0 < ipX w w → (k : ℝ) * (c_rate * (β / 2)) ≤ (ipX w w) ^ (-(2 : ℝ) / (d : ℝ))) := by
        intro k; induction k with
        | zero =>
          simp only [pow_zero, Matrix.one_mulVec, Nat.cast_zero, zero_mul]
          refine ⟨fun z => by dsimp only [δx]; split_ifs <;> norm_num,
            by simp [δx],
            fun z hz => by dsimp only [δx]; exact ite_eq_right fun h => hx_not (by rwa [← h]),
            fun hpos => Real.rpow_nonneg hpos.le _⟩
        | succ k ih =>
          rw [pow_succ', ← Matrix.mulVec_mulVec]
          have hpres := killedProp_mulVec_preserves hβpos T hsim x₀ A ih.1 ih.2.1 ih.2.2.1
          refine ⟨hpres.1, hpres.2.1, hpres.2.2, fun hpos => ?_⟩
          have hstep := fwd_period_rpow_step hd hA₀ hC_nash hnash hβ T hsim z₀ hA_lo hL
            le_rfl hβpos.le le_rfl ih.1 ih.2.1
            (fun z hz => ih.2.2.1 z (by rwa [segIdxLe_zero hsim, segBlocked_zero_eq_contBlocked0] at hz))
            ih.2.2.2 hpos
          have hdur : β / 2 ≤ β - 0 - badNashDur d l β T z₀ A M_nash ω := by linarith
          have hmul := mul_le_mul_of_nonneg_left hdur hc_rate.le
          push_cast
          linarith only [hstep, hmul]
      -- Iterated backward L² bound for `(Q ^ k)ᵀ *ᵥ (Quᵀ *ᵥ δy)`
      have hback_base := killedProp_transpose_mulVec_preserves hβpos T hsim x₀ A (t₂ := u) (by linarith) (by linarith)
        (v := δy) (fun z => by dsimp only [δy]; split_ifs <;> norm_num) (by simp [δy])
        (fun z hz => by dsimp only [δy]; exact ite_eq_right fun h => hy_not (by rwa [← h]))
      have hback_0 : 0 < ipX (Qu.transpose.mulVec δy) (Qu.transpose.mulVec δy) →
          c_rate * (β / 4) ≤ (ipX (Qu.transpose.mulVec δy) (Qu.transpose.mulVec δy)) ^ (-(2 : ℝ) / (d : ℝ)) := by
        intro hpos
        have hstep := back_period_rpow_step hd hA₀ hC_nash hnash hβ T hsim z₀ hA_lo hL
          le_rfl (by linarith) (by linarith) (v₀ := δy)
          (fun z => by dsimp only [δy]; split_ifs <;> norm_num) (by simp [δy])
          (fun z hz => by dsimp only [δy]; exact ite_eq_right fun h => hy_not (by rwa [← h]))
          (t_acc := 0) (fun hp => Real.rpow_nonneg hp.le _) hpos
        have hdur : β / 4 ≤ u - 0 - badNashDur d l β T z₀ A M_nash ω := by linarith
        have hmul := mul_le_mul_of_nonneg_left hdur hc_rate.le
        linarith only [hstep, hmul]
      have hback_iter : ∀ k : ℕ,
          let w := ((Q ^ k).transpose).mulVec (Qu.transpose.mulVec δy)
          (∀ z, 0 ≤ w z) ∧ (∑ z : X d l, w z) ≤ 1 ∧ (∀ z ∈ contBlocked0 d l T ω, w z = 0) ∧
          (0 < ipX w w → (c_rate * (β / 4) + (k : ℝ) * (c_rate * (β / 2))) ≤ (ipX w w) ^ (-(2 : ℝ) / (d : ℝ))) := by
        intro k; induction k with
        | zero =>
          simp only [pow_zero, Matrix.transpose_one, Matrix.one_mulVec, Nat.cast_zero, zero_mul, add_zero]
          exact ⟨hback_base.1, hback_base.2.1, hback_base.2.2, hback_0⟩
        | succ k ih =>
          rw [pow_succ, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
          have hpres := killedProp_transpose_mulVec_preserves hβpos T hsim x₀ A hβpos.le le_rfl
            ih.1 ih.2.1 (fun z hz => ih.2.2.1 z (by rwa [segIdxLe_beta hsim, segBlocked_last_eq_contBlocked0] at hz))
          refine ⟨hpres.1, hpres.2.1, hpres.2.2, fun hpos => ?_⟩
          have hstep := back_period_rpow_step hd hA₀ hC_nash hnash hβ T hsim z₀ hA_lo hL
            le_rfl hβpos.le le_rfl ih.1 ih.2.1
            (fun z hz => ih.2.2.1 z (by rwa [segIdxLe_beta hsim, segBlocked_last_eq_contBlocked0] at hz))
            ih.2.2.2 hpos
          have hdur : β / 2 ≤ β - 0 - badNashDur d l β T z₀ A M_nash ω := by linarith
          have hmul := mul_le_mul_of_nonneg_left hdur hc_rate.le
          push_cast
          linarith [hstep, hmul]
      -- Convert `rpow (-2/d) ≥ (c_rate / 12) * (s₀ * β)` to `ipX ≤ C_dec_multi * (s₀ * β)^(-d/2)`
      have hrate_pos : 0 < (c_rate / 12) * ((s₀ : ℝ) * β) := by positivity
      have hrpow_inv (hval : ℝ) (hnn : 0 ≤ hval)
          (hge : 0 < hval → (c_rate / 12) * ((s₀ : ℝ) * β) ≤ hval ^ (-(2 : ℝ) / (d : ℝ))) :
          hval ≤ C_dec_multi * ((s₀ : ℝ) * β) ^ (-(d : ℝ) / 2) := by
        rcases eq_or_lt_of_le hnn with rfl | hpos
        · exact mul_nonneg hC_multi_pos.le (Real.rpow_nonneg (by positivity) _)
        · have h1 := Real.rpow_le_rpow_of_nonpos hrate_pos (hge hpos)
            (div_nonpos_of_nonpos_of_nonneg (by linarith : -(d : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 2))
          rw [← Real.rpow_mul hpos.le,
            show -(2 : ℝ) / (d : ℝ) * (-(d : ℝ) / 2) = 1 by field_simp [hd_pos.ne'],
            Real.rpow_one] at h1
          rwa [Real.mul_rpow (by positivity) (by positivity)] at h1
      have hu_ipX : ipX u_vec u_vec ≤ C_dec_multi * ((s₀ : ℝ) * β) ^ (-(d : ℝ) / 2) := by
        refine hrpow_inv _ (ipX_nonneg _) fun hpos => ?_
        have h1 := (hfwd_iter k₁).2.2.2 hpos
        have hk1_ge : (s₀ : ℝ) / 6 ≤ (k₁ : ℝ) := by
          have : s₀ ≤ 6 * k₁ := by omega
          have : (s₀ : ℝ) ≤ 6 * (k₁ : ℝ) := by exact_mod_cast this
          linarith
        have hmul := mul_le_mul_of_nonneg_right hk1_ge (mul_nonneg hc_rate.le (by linarith : 0 ≤ β / 2))
        linarith [h1, hmul]
      have hv_eq : v_vec = ((Q ^ k₂).transpose).mulVec (Qu.transpose.mulVec δy) := by
        dsimp only [v_vec]; rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
      have hv_ipX : ipX v_vec v_vec ≤ C_dec_multi * ((s₀ : ℝ) * β) ^ (-(d : ℝ) / 2) := by
        rw [hv_eq]
        refine hrpow_inv _ (ipX_nonneg _) fun hpos => ?_
        have h1 := (hback_iter k₂).2.2.2 hpos
        have hk2_ge : (s₀ : ℝ) / 12 ≤ 1 / 4 + (k₂ : ℝ) / 2 := by
          have : s₀ ≤ 3 + 6 * k₂ := by omega
          have : (s₀ : ℝ) ≤ 3 + 6 * (k₂ : ℝ) := by exact_mod_cast this
          linarith
        have hmul := mul_le_mul_of_nonneg_right hk2_ge (mul_nonneg hc_rate.le hβpos.le)
        linarith [h1, hmul]
      -- Cauchy-Schwarz: `ipX u_vec v_vec ≤ √(ipX u_vec u_vec) * √(ipX v_vec v_vec)`
      have hcs : ipX u_vec v_vec ≤ Real.sqrt (ipX u_vec u_vec) * Real.sqrt (ipX v_vec v_vec) := by
        have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u_vec v_vec
        have hnn_rhs : 0 ≤ Real.sqrt (ipX u_vec u_vec) * Real.sqrt (ipX v_vec v_vec) :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        have hsq' : (ipX u_vec v_vec) ^ 2 ≤ (Real.sqrt (ipX u_vec u_vec) * Real.sqrt (ipX v_vec v_vec)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (ipX_nonneg _), Real.sq_sqrt (ipX_nonneg _)]
          simpa only [ipX, sq] using hsq
        exact le_of_sq_le_sq hsq' hnn_rhs
      have hRHS_nn : 0 ≤ C_dec_multi * ((s₀ : ℝ) * β) ^ (-(d : ℝ) / 2) :=
        mul_nonneg hC_multi_pos.le (Real.rpow_nonneg (by positivity) _)
      rw [hentry_eq]
      calc ipX u_vec v_vec
          ≤ Real.sqrt (ipX u_vec u_vec) * Real.sqrt (ipX v_vec v_vec) := hcs
        _ ≤ Real.sqrt (C_dec_multi * ((s₀ : ℝ) * β) ^ (-(d : ℝ) / 2)) *
              Real.sqrt (C_dec_multi * ((s₀ : ℝ) * β) ^ (-(d : ℝ) / 2)) :=
            mul_le_mul (Real.sqrt_le_sqrt hu_ipX) (Real.sqrt_le_sqrt hv_ipX) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = C_dec_multi * ((s₀ : ℝ) * β) ^ (-(d : ℝ) / 2) := Real.mul_self_sqrt hRHS_nn
        _ ≤ C_dec * ((s₀ : ℝ) * β) ^ (-(d : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)

end MultiPeriodDecay

end TothSubDust

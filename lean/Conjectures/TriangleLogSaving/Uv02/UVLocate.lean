import Mathlib
import Conjectures.TriangleLogSaving.Bv01
import Conjectures.TriangleLogSaving.Uv02.UVCentral
import Conjectures.TriangleLogSaving.Uv02.UVGauss
import Conjectures.TriangleLogSaving.Uv02.UVQuadratic

/-!
Localization of the UV02 event. Dirichlet order 8M isolates the nearest
linear frequency. The residual sum then bounds all three arc parameters.
-/

noncomputable section
namespace UVLocate

open UVGauss

/-- A reduced center with quantitative control in both coordinates. -/
structure Located (M : ℕ) (Q w C : ℝ) (q r : ℕ) (s : ℤ) : Prop where
  hq : 0 < q
  hr : 0 < r
  hcop : r.Coprime q
  hqM : q ≤ 8 * M
  hqC : (q : ℝ) ≤ C * Q
  hrq : r ≤ 2 * q
  hsq : |s| ≤ (q : ℤ)
  hg : 0 < g q s
  hδgrid : 8 * q * M * |Real.sqrt 2 * w - (r : ℝ) / q| ≤ 1
  hγgrid : 2 * q * |w - (s : ℝ) / q| ≤ 1
  hδ : |Real.sqrt 2 * w - (r : ℝ) / q| ≤ C * Q / (q * (M : ℝ)^2)
  hstrip : |(r : ℝ) / Real.sqrt 2 - s| ≤ C * Q / M

/-- All the indices fit in the finite list used for the counting measures. -/
theorem Located.finite_range {M q r : ℕ} {Q w C : ℝ} {s : ℤ}
    (h : Located M Q w C q r s) (hM : 16 ≤ M) :
    q ≤ M^2 ∧ r ≤ M^2 ∧ |s| ≤ ((M^2 : ℕ) : ℤ) := by
  have h₁ : 16 * M ≤ M^2 := by nlinarith
  have hqM := h.hqM
  have hrq := h.hrq
  have h₂ : q ≤ M^2 := by omega
  exact ⟨h₂, by omega,
    h.hsq.trans (by exact_mod_cast h₂)⟩

/-- Dirichlet approximation with a positive reduced numerator. -/
private lemma rational_center {M : ℕ} {w : ℝ} (hM : 0 < M)
    (hw : 1 / 4 ≤ w) (hw' : w ≤ 1 / 2) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ r.Coprime q ∧ q ≤ 8 * M ∧ r ≤ 2 * q ∧
      8 * q * M * |Real.sqrt 2 * w - (r : ℝ) / q| ≤ 1 := by
  obtain ⟨p, hp, hqM⟩ := Real.exists_rat_abs_sub_le_and_den_le (Real.sqrt 2 * w)
    (n := 8 * M) (by positivity)
  have hq : 0 < p.den := p.pos
  have hq₀ : 0 < (p.den : ℝ) := by positivity
  have hq₁ : 1 ≤ (p.den : ℝ) := by exact_mod_cast hq
  have hm₁ : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hδ : 8 * (p.den : ℝ) * M * |Real.sqrt 2 * w - (p : ℝ)| ≤ 1 := by
    push_cast at hp
    have hl := (le_div_iff₀ (by positivity : 0 < (8 * (M : ℝ) + 1) * p.den)).mp hp
    linarith [mul_nonneg hq₀.le (abs_nonneg (Real.sqrt 2 * w - (p : ℝ)))]
  have hsmall : |Real.sqrt 2 * w - (p : ℝ)| ≤ 1 / 8 := by
    have hh : 8 ≤ 8 * (p.den : ℝ) * M := calc
      _ = 8 * (1 : ℝ) * 1 := by norm_num
      _ ≤ _ := by gcongr
    linarith [mul_le_mul_of_nonneg_right hh (abs_nonneg (Real.sqrt 2 * w - (p : ℝ)))]
  have hs : 1 ≤ Real.sqrt 2 := by simp
  have hs' : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  have hp₀ : 0 < (p : ℝ) := by nlinarith [(abs_le.mp hsmall).2]
  have hp₂ : (p : ℝ) ≤ 2 := by nlinarith [(abs_le.mp hsmall).1]
  have hn : 0 < p.num := Rat.num_pos.mpr (by exact_mod_cast hp₀)
  have he : (p : ℝ) = (p.num.natAbs : ℝ) / p.den := by
    have hcast : (p.num.natAbs : ℝ) = (p.num : ℝ) := by
      simpa only [Int.cast_natCast] using
        congrArg (fun a : ℤ => (a : ℝ)) (Int.natAbs_of_nonneg hn.le)
    rw [hcast, Rat.cast_def]
  rw [he] at hp₂ hδ
  exact ⟨p.den, p.num.natAbs, hq, Int.natAbs_pos.mpr hn.ne', p.reduced, hqM,
    by exact_mod_cast (div_le_iff₀ hq₀).mp hp₂, hδ⟩

private lemma linear_center {q : ℕ} {w : ℝ} (hq : 0 < q)
    (hw : 1 / 4 ≤ w) (hw' : w ≤ 1 / 2) :
    ∃ s : ℤ, |s| ≤ (q : ℤ) ∧ 2 * q * |w - (s : ℝ) / q| ≤ 1 := by
  let s := ⌊(q : ℝ) * w + 1 / 2⌋
  have hs : |(q : ℝ) * w - s| ≤ 1 / 2 := BvUpper.rho_bounds _
  have hq₀ : 0 < (q : ℝ) := by positivity
  have hq₁ : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hsq : |(s : ℝ)| ≤ (q : ℝ) := by
    rw [abs_le]
    constructor <;> nlinarith [(abs_le.mp hs).1, (abs_le.mp hs).2]
  refine ⟨s, by exact_mod_cast hsq, ?_⟩
  have he : (q : ℝ) * |w - (s : ℝ) / q| = |(q : ℝ) * w - s| := by
    nth_rw 1 [← abs_of_pos hq₀]
    rw [← abs_mul, mul_sub, mul_div_cancel₀ _ hq₀.ne']
  rw [mul_assoc, he]
  linarith

private lemma centered_sep {γ : ℝ} (hγ : |γ| ≤ 1 / 2) (k : ℤ) :
    |γ| ≤ |γ - (k : ℝ)| := by
  by_cases hk : k = 0
  · simp [hk]
  have hk' : 1 ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have h := abs_sub_le (k : ℝ) γ 0
  rw [sub_zero, sub_zero, abs_sub_comm (k : ℝ) γ] at h
  linarith

/-- Inverse estimates for the residual sum. The factors M and q are
kept on the left to make the subsequent change of coordinates exact. -/
private lemma inverse_bounds {M q : ℕ} {δ γ Q A : ℝ}
    (hM : 0 < M) (hq : 0 < q) (hQ : 0 < Q)
    (hquad : ∀ (N : ℕ) (a b : ℝ), a ≠ 0 → |a| * N ≤ 1 →
      ‖UVQuadratic.F N a b‖ ≤ A / Real.sqrt |a|)
    (hδ : 8 * q * M * |δ| ≤ 1) (hγ : 2 * q * |γ| ≤ 1)
    (hv : (M : ℝ) / Real.sqrt Q * Real.sqrt q / 4 ≤ ‖UVQuadratic.F M δ γ‖) :
    (q : ℝ) ≤ 16 * Q ∧
    (q : ℝ) * (M : ℝ)^2 * |δ| ≤ 16 * A^2 * Q ∧
    (q : ℝ) * M * |γ| ≤ (96 + 64 * A^2) * Q := by
  have hm : 0 < (M : ℝ) := by positivity
  have hq₀ : 0 < (q : ℝ) := by positivity
  have hq₁ : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hroot : Real.sqrt q ≤ 4 * Real.sqrt Q := by
    have h := hv.trans (UVQuadratic.F_zero_bound M δ γ)
    field_simp at h
    linarith
  have hqQ : (q : ℝ) ≤ 16 * Q := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2
    rw [mul_pow, Real.sq_sqrt hq₀.le, Real.sq_sqrt hQ.le] at h
    linarith
  have hδ' : (q : ℝ) * (M : ℝ)^2 * |δ| ≤ 16 * A^2 * Q := by
    by_cases hd : δ = 0
    · rw [hd, abs_zero, mul_zero]
      positivity
    have hsmall : |δ| * M ≤ 1 := by
      have ht : 1 ≤ 8 * (q : ℝ) := by linarith
      linarith [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ |δ| * M)]
    have hh := hv.trans (hquad M δ γ hd hsmall)
    have hs : (M : ℝ) * Real.sqrt q * Real.sqrt |δ| ≤ 4 * A * Real.sqrt Q := by
      have hp : 0 < Real.sqrt |δ| := by positivity
      field_simp at hh
      linarith
    have ht := pow_le_pow_left₀ (by positivity) hs 2
    simp only [mul_pow, Real.sq_sqrt hq₀.le, Real.sq_sqrt hQ.le,
      Real.sq_sqrt (abs_nonneg δ)] at ht
    linarith
  refine ⟨hqQ, hδ', ?_⟩
  rcases le_or_gt |γ| (4 * (M : ℝ) * |δ|) with hsmall | hlarge
  · have ht := mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ (q : ℝ) * M)
    linarith
  have hd : 0 < |γ| := lt_of_le_of_lt (by positivity) hlarge
  have hnear : |γ| ≤ 1 / 2 := by
    linarith [mul_le_mul_of_nonneg_right hq₁ (abs_nonneg γ)]
  have hh := hv.trans (UVQuadratic.linear_bound hd hlarge.le (centered_sep hnear))
  have hs : (M : ℝ) * Real.sqrt q * |γ| ≤ 24 * Real.sqrt Q := by
    field_simp at hh
    linarith
  calc
    _ = ((M : ℝ) * Real.sqrt q * |γ|) * Real.sqrt q := by
      rw [show (M : ℝ) * Real.sqrt q * |γ| * Real.sqrt q =
        (Real.sqrt q)^2 * M * |γ| by ring, Real.sq_sqrt hq₀.le]
    _ ≤ 24 * Real.sqrt Q * (4 * Real.sqrt Q) :=
      mul_le_mul hs hroot (Real.sqrt_nonneg _) (by positivity)
    _ = 96 * Q := by nlinarith [Real.sq_sqrt hQ.le]
    _ ≤ _ := by linarith [mul_nonneg (sq_nonneg A) hQ.le]

private lemma strip_bound {M q r : ℕ} {s : ℤ} {w Q A : ℝ}
    (hM : 0 < M) (hq : 0 < q)
    (hδ : (q : ℝ) * (M : ℝ)^2 * |Real.sqrt 2 * w - (r : ℝ) / q| ≤ 16 * A^2 * Q)
    (hγ : (q : ℝ) * M * |w - (s : ℝ) / q| ≤ (96 + 64 * A^2) * Q) :
    |(r : ℝ) / Real.sqrt 2 - s| ≤ (96 + 80 * A^2) * Q / M := by
  have hm : 0 < (M : ℝ) := by positivity
  have hm₁ : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hq₀ : 0 < (q : ℝ) := by positivity
  have hs : 1 ≤ Real.sqrt 2 := by simp
  let δ := Real.sqrt 2 * w - (r : ℝ) / q
  let γ := w - (s : ℝ) / q
  have he : (r : ℝ) / Real.sqrt 2 - s = q * γ - q * δ / Real.sqrt 2 := by
    unfold δ γ
    field_simp
    ring
  have ht : |(r : ℝ) / Real.sqrt 2 - s| ≤ q * |γ| + q * |δ| := by
    rw [he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_div, abs_mul, abs_of_pos hq₀, abs_of_pos (by positivity : 0 < Real.sqrt 2)]
    exact add_le_add le_rfl (div_le_self (by positivity) hs)
  have hup := mul_le_mul_of_nonneg_left (show (M : ℝ) ≤ (M : ℝ)^2 by nlinarith)
    (by positivity : 0 ≤ (q : ℝ) * |δ|)
  change (q : ℝ) * (M : ℝ)^2 * |δ| ≤ _ at hδ
  change (q : ℝ) * M * |γ| ≤ _ at hγ
  rw [le_div_iff₀ hm]
  linarith [mul_le_mul_of_nonneg_right ht hm.le]

/-- Uniform localization at threshold M / √Q. -/
theorem localization :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {M : ℕ} {Q w : ℝ}, 16 ≤ M → 0 < Q →
    1 / 4 ≤ w → w ≤ 1 / 2 →
    96 * Real.sqrt (8 * (M : ℝ)) * (1 + Real.log (8 * (M : ℝ))) ≤ M / Real.sqrt Q →
    M / Real.sqrt Q ≤ ‖F M (Real.sqrt 2 * w) w‖ →
    ∃ q r : ℕ, ∃ s : ℤ, Located M Q w C q r s := by
  obtain ⟨A, _, hquad⟩ := UVQuadratic.quadratic_bound
  refine ⟨96 + 80 * A^2, by linarith [sq_nonneg A], ?_⟩
  intro M Q w hM hQ hw hw' herr hv
  have hM₀ : 0 < M := by omega
  obtain ⟨q, r, hq, hr, hcop, hqM, hrq, hδ⟩ := rational_center hM₀ hw hw'
  obtain ⟨s, hsq, hγ⟩ := linear_center hq hw hw'
  have hq₀ : 0 < (q : ℝ) := by positivity
  have hq₁ : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hqM' : (q : ℝ) ≤ 8 * (M : ℝ) := by exact_mod_cast hqM
  have he : 48 * Real.sqrt q * (1 + Real.log q) ≤ (M : ℝ) / Real.sqrt Q / 2 := by
    have hl := Real.log_nonneg hq₁
    have hlog := Real.log_le_log hq₀ hqM'
    have hp := hl.trans hlog
    calc
      _ ≤ 48 * Real.sqrt (8 * (M : ℝ)) * (1 + Real.log (8 * (M : ℝ))) := by gcongr
      _ ≤ _ := by linarith
  let δ := Real.sqrt 2 * w - (r : ℝ) / q
  let γ := w - (s : ℝ) / q
  have hv' : M / Real.sqrt Q ≤ ‖F M ((r : ℝ) / q + δ) ((s : ℝ) / q + γ)‖ := by
    rw [show (r : ℝ) / q + δ = Real.sqrt 2 * w by unfold δ; ring,
      show (s : ℝ) / q + γ = w by unfold γ; ring]
    exact hv
  obtain ⟨hg, hmain⟩ := UVCentral.large_value s hq hcop hδ hγ (by positivity) he hv'
  rw [← UVCentral.quadratic_repr] at hmain
  obtain ⟨hqQ, hd, hy⟩ := inverse_bounds hM₀ hq hQ hquad hδ hγ hmain
  refine ⟨q, r, s, hq, hr, hcop, hqM, ?_, hrq, hsq, hg, hδ, hγ, ?_,
    strip_bound hM₀ hq hd hy⟩
  · linarith [mul_nonneg (sq_nonneg A) hQ.le]
  · rw [le_div_iff₀ (by positivity : 0 < (q : ℝ) * (M : ℝ)^2)]
    linarith [mul_nonneg (sq_nonneg A) hQ.le]

/-- The same result for the sum in the original statement. -/
theorem sampling_localization :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {M : ℕ} {Q w : ℝ}, 16 ≤ M → 0 < Q →
    1 / 4 ≤ w → w ≤ 1 / 2 →
    96 * Real.sqrt (8 * (M : ℝ)) * (1 + Real.log (8 * (M : ℝ))) ≤ M / Real.sqrt Q →
    M / Real.sqrt Q ≤ ‖∑ n ∈ Finset.Icc 1 M,
      e (w * ((n : ℝ) + Real.sqrt 2 * (n : ℝ)^2))‖ →
    ∃ q r : ℕ, ∃ s : ℤ, Located M Q w C q r s := by
  obtain ⟨C, hc, h⟩ := localization
  refine ⟨C, hc, ?_⟩
  intro M Q w hM hQ hw hw' herr hv
  refine h hM hQ hw hw' herr (hv.trans_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  ring

end UVLocate

end

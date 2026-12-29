import Mathlib

/-! Root bounds for nonnegative sequences, with a uniform factor for finite prefixes. -/
noncomputable section
open scoped Classical
open Filter Topology
namespace ABEG.Series

def root (b : ℕ → ℕ) (n : ℕ) := (b n : ℝ) ^ (n : ℝ)⁻¹

theorem root_le (b : ℕ → ℕ) {B : ℝ} (hB : 0 < B) {n : ℕ} (hn : 0 < n) :
    root b n ≤ B ↔ (b n : ℝ) ≤ B ^ n := by
  unfold root
  rw [Real.rpow_inv_le_iff_of_pos (Nat.cast_nonneg _) hB.le (Nat.cast_pos.mpr hn),
    Real.rpow_natCast]

theorem finite_bound (f : ℕ → ℝ) {T : ℝ} (hT : 0 < T) (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n < N, f n ≤ C * T ^ n := by
  induction N with
  | zero => exact ⟨1,le_rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ N ih =>
    obtain ⟨C,hC,h⟩ := ih
    refine ⟨max C (f N / T ^ N), hC.trans (le_max_left _ _), fun n hn => ?_⟩
    rcases (Nat.le_of_lt_succ hn).eq_or_lt with he | he
    · subst n
      exact (div_le_iff₀ (pow_pos hT N)).mp (le_max_right _ _)
    · exact (h n he).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_pos hT _).le)

theorem root_global (b : ℕ → ℕ) {B : ℝ} (hB : 0 < B)
    (h : ∀ᶠ n in atTop, root b n ≤ B) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, (b n : ℝ) ≤ D * B ^ n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (eventually_gt_atTop 0))
  obtain ⟨D,hD,hf⟩ := finite_bound (fun n => (b n : ℝ)) hB N
  refine ⟨D,zero_lt_one.trans_le hD,fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact hf n hn
  · obtain ⟨he,hp⟩ := hN n hn
    exact ((root_le b hB hp).mp he).trans (le_mul_of_one_le_left (pow_pos hB _).le hD)

theorem eventually_root {R : ℝ} (hR : 0 < R) {a b : ℕ → ℕ}
    (ha : ∀ T : ℝ, R < T → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (a n : ℝ) ≤ C * T ^ n)
    (hb : ∀ n : ℕ, 0 < n → b n ≤ a n) {S : ℝ} (hS : R < S) :
    ∀ᶠ n in atTop, root b n ≤ S := by
  obtain ⟨T,hT,hTS⟩ := exists_between hS
  have hp := hR.trans hT
  obtain ⟨C,_,hC⟩ := ha T hT
  have hlim := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hp).mpr hTS)
  filter_upwards [hlim.eventually (eventually_ge_atTop C), eventually_gt_atTop 0] with n hn hn'
  rw [root_le b (hR.trans hS) hn']
  refine (Nat.cast_le.mpr (hb n hn')).trans ((hC n).trans ?_)
  rw [← le_div_iff₀ (pow_pos hp _), ← div_pow]
  exact hn

theorem root_eq {R : ℝ} (hR : 0 < R) {a b : ℕ → ℕ}
    (ha : ∀ T : ℝ, R < T → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (a n : ℝ) ≤ C * T ^ n)
    (hb : ∀ n : ℕ, 0 < n → b n ≤ a n)
    (hlow : ∀ B D : ℝ, 0 < B → B < R → 0 < D →
      (∀ n : ℕ, (b n : ℝ) ≤ D * B ^ n) → False) :
    limsup (root b) atTop = R := by
  have hpos (n : ℕ) : 0 ≤ root b n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hbd := isBoundedUnder_of_eventually_le
    (eventually_root hR ha hb (show R < R + 1 by linarith))
  apply le_antisymm
  · exact le_of_forall_gt_imp_ge_of_dense fun S hS =>
      limsup_le_of_le (isCoboundedUnder_le_of_le _ hpos) (eventually_root hR ha hb hS)
  · refine le_limsup_of_le hbd fun S hS => le_of_not_gt fun h => ?_
    obtain ⟨B,hB,hBR⟩ := exists_between (max_lt hR h)
    have hp := (max_lt_iff.mp hB).1
    obtain ⟨D,hD,hd⟩ := root_global b hp (hS.mono fun n hn => hn.trans (max_lt_iff.mp hB).2.le)
    exact hlow B D hp hBR hD hd

theorem small_tilt {R B : ℝ} (hBR : B < R) (M : ℝ) :
    ∃ t : ℝ, 0 < t ∧ Real.exp (M*t) ≤ 2 ∧ B * Real.exp (M*t) < R := by
  have he : Continuous (fun t => Real.exp (M*t)) := by fun_prop
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, Real.exp (M*t) < 2 ∧ B * Real.exp (M*t) < R := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact ((he.tendsto 0).eventually (gt_mem_nhds (by norm_num))).and
      (((he.tendsto 0).const_mul B).eventually (gt_mem_nhds (by simpa using hBR)))
  obtain ⟨t,ht,he',hb'⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and h).exists
  exact ⟨t,ht,he'.le,hb'⟩

end ABEG.Series

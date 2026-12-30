import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Bridge
import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Spend

-- Uses the reduced frequencies and sharp signal bound of allezgavin
-- in Sun24ExceptionalSet11Part16.Averaging.
open Finset S24
open scoped Classical
namespace HalfSun

private theorem bw_energy (T L : ℕ) (S : Finset ℕ) (hS : ∀ u ∈ S, 0 < u)
    (B : Finset (ℕ×ℕ)) :
    (∑ p ∈ S24.red T, (if p.1.Coprime L then
        Real.sqrt (p.1:ℝ) * ‖bw S B p.1 p.2‖ else 0)^2) ≤ spend T L (walks S B) := by
  rw [S24.red,sum_sigma,spend]
  refine sum_le_sum fun q hq => ?_
  have hp : 0 < q := (mem_Icc.mp hq).1
  let _ : NeZero q := ⟨hp.ne'⟩
  by_cases hc : q.Coprime L
  · simp only [ite_eq_left hc,mul_pow,Real.sq_sqrt (Nat.cast_nonneg q),←mul_sum]
    rw [cash_eq,walks,←bw_parseval S B q hS]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _))
      (Nat.cast_nonneg _)
  · simp [hc]

private theorem pair_cauchy {T L : ℕ} (S : Finset ℕ) (hS : ∀ u ∈ S, 0 < u)
    (B : Finset (ℕ×ℕ)) (E : Finset ℕ) (a : ℕ → ℂ)
    {s : Finset S24.Arc} (hs : s ⊆ S24.red T) {U : ℝ} (hu : 0 ≤ U)
    (hb : (∑ p ∈ s, (p.1:ℝ)⁻¹ * ‖signal E a p.1 p.2‖^2) ≤ U^2) :
    (∑ p ∈ s, if p.1.Coprime L then ‖bw S B p.1 p.2‖ * ‖signal E a p.1 p.2‖ else 0) ≤
      Real.sqrt (spend T L (walks S B)) * U := by
  let f := fun p : S24.Arc =>
    if p.1.Coprime L then Real.sqrt (p.1:ℝ) * ‖bw S B p.1 p.2‖ else 0
  let g := fun p : S24.Arc => (Real.sqrt (p.1:ℝ))⁻¹ * ‖signal E a p.1 p.2‖
  have hf : (∑ p ∈ s, f p ^ 2) ≤ spend T L (walks S B) :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans (bw_energy T L S hS B)
  have hg : (∑ p ∈ s, g p ^ 2) ≤ U^2 := by
    simpa only [g,mul_pow,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)] using hb
  refine le_trans (b := ∑ p ∈ s, f p * g p) ?_
    ((Real.sum_mul_le_sqrt_mul_sqrt s f g).trans ?_)
  · refine le_of_eq (sum_congr rfl fun p hp => ?_)
    have hq : 0 < p.1 := (mem_Icc.mp (mem_sigma.mp (hs hp)).1).1
    have hr : 0 < Real.sqrt (p.1:ℝ) := by positivity
    by_cases hc : p.1.Coprime L
    · simp only [f,g,ite_eq_left hc]
      rw [mul_mul_mul_comm, mul_inv_cancel₀ hr.ne',one_mul]
    · simp [f,hc]
  · exact mul_le_mul (Real.sqrt_le_sqrt hf)
      ((Real.sqrt_le_sqrt hg).trans_eq (Real.sqrt_sq hu))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end HalfSun

open Finset S24
open scoped Classical
namespace HalfSun
theorem split_pair {D Q L N : ℕ} (hN : 1 ≤ N) (hD : 1 ≤ D) (hd : D ≤ Q)
    (S : Finset ℕ) (hS : ∀ u ∈ S, 0 < u) (B : Finset (ℕ×ℕ)) (E : Finset ℕ)
    (a : ℕ → ℂ) (he : E ⊆ Icc 1 N) (ha : unitOn E a) {G : ℝ} (hg : 0 ≤ G)
    (hs : (∑ q ∈ Icc 1 D, (q:ℝ)⁻¹ * ∑ k ∈ Icc 1 q, ‖signal E a q k‖^2) ≤ G) :
    (∑ p ∈ S24.red Q, if p.1.Coprime L then ‖bw S B p.1 p.2‖ * ‖signal E a p.1 p.2‖ else 0) ≤
      Real.sqrt (spend D L (walks S B)) * Real.sqrt G +
      Real.sqrt (spend Q L (walks S B)) * Real.sqrt ((((N:ℝ) + (Q:ℝ)^2) * E.card) / D) := by
  rw [←sum_filter_add_sum_filter_not _ (fun p : S24.Arc => p.1 ≤ D)]
  apply add_le_add
  · have hm : (S24.red Q).filter (fun p => p.1 ≤ D) ⊆ S24.red D := by
      intro p hp
      obtain ⟨hp,hpD⟩ := mem_filter.mp hp
      obtain ⟨hq,hk⟩ := mem_sigma.mp hp
      exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hq).1,hpD⟩,hk⟩
    apply pair_cauchy S hS B E a hm (Real.sqrt_nonneg G)
    rw [Real.sq_sqrt hg]
    refine (sum_le_sum_of_subset_of_nonneg hm (fun _ _ _ => by positivity)).trans ?_
    rw [S24.red,sum_sigma]
    refine le_trans (sum_le_sum ?_) hs
    intro q _
    dsimp only
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _))
      (by positivity)
  · apply pair_cauchy S hS B E a (filter_subset _ _) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity),div_eq_inv_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (signal_bound (hD.trans hd) hN he ha) (by positivity))
    rw [mul_sum]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      (fun _ _ _ => by positivity))
    intro p hp
    have hq : D ≤ p.1 := (lt_of_not_ge (mem_filter.mp hp).2).le
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [←one_div,←one_div]
    exact one_div_le_one_div_of_le (by exact_mod_cast hD) (by exact_mod_cast hq)

end HalfSun

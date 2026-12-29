import Conjectures.TriangleLogSaving.Zk02.Defs
import Conjectures.Goldbach.ZetaZeroCountExplicit

noncomputable section
open MeasureTheory Filter ZE
open scoped Real Topology
namespace StableZ


/- A bounded right-hand gap suffices. We use the approved explicit zero
count in Goldbach.ZetaZeroCountExplicit, with both endpoints closed. -/
lemma window (t : ℝ) (ht : 100 ≤ t) (hl : 100 ≤ Real.log t) :
    ∃ s : ℂ, zero s ∧ t < s.im ∧ s.im ≤ t + 100 := by
  obtain ⟨A,hA,a⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit t (by linarith)
  obtain ⟨B,hB,b⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit (t+100) (by linarith)
  by_contra h
  have e : A = B := by
    ext s
    rw [hA,hB]
    constructor
    · rintro ⟨hr,hr',i,j,z⟩
      exact ⟨hr,hr',i,by linarith,z⟩
    · rintro ⟨hr,hr',i,j,z⟩
      exact ⟨hr,hr',i, le_of_not_gt (fun u => h ⟨s,⟨hr,hr',z⟩,u,j⟩),z⟩
  rw [← e] at b
  have hlog : Real.log (t+100) ≤ Real.log t + 1 := by
    have h1 := Real.log_le_log (by linarith : 0 < t+100) (show t+100 ≤ t*2 by linarith)
    rw [Real.log_mul (by linarith) (by norm_num)] at h1
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  let c := 2*π*Real.exp 1
  have hc : 0 < c := by unfold c; positivity
  have hcp : Real.log c ≤ 24 := by
    have hpc : c ≤ 8 * Real.exp 1 := by
      unfold c
      gcongr
      linarith [Real.pi_lt_four]
    linarith [Real.log_le_sub_one_of_pos hc,Real.exp_one_lt_d9]
  have hll : Real.log t - 24 ≤ Real.log (t/c) := by
    rw [Real.log_div (by linarith) hc.ne']
    linarith
  have h1 : Real.log (t/c) ≤ Real.log ((t+100)/c) :=
    Real.log_le_log (div_pos (by linarith) hc) (by gcongr; linarith)
  have h2 : (t+100)/(2*π) * Real.log (t/c) ≤
      (t+100)/(2*π) * Real.log ((t+100)/c) :=
    mul_le_mul_of_nonneg_left h1 (div_nonneg (by linarith) (by positivity))
  have h3 : (10:ℝ) ≤ 100/(2*π) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [Real.pi_lt_four]
  have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ Real.log (t/c) by linarith)
  rw [add_div, add_mul] at h2
  rw [add_div] at b
  unfold c at *
  linarith [(abs_le.mp a).2,(abs_le.mp b).1]

end StableZ

import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.EicConjugate
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

noncomputable section
namespace Shift.Eight
open EIC

def theta : L := ![6,3,4,2,5,4,3,2]

theorem theta_rt : Rt theta := by decide +kernel
theorem theta_ht : ht theta = 29 := by decide +kernel
theorem theta_pos (i : I) : 0 < theta i := by revert i; decide +kernel

private theorem ip_sum (a b : L) : ∑ i, b i * ip a (e i) = ip a b := by
  have h := charge_cor ℤ a b
  simpa [charge,cor,cart,mul_comm] using h

theorem ht_e (i : I) : ht (e i) = 1 := by simp [ht,e]

theorem ht_sub (a b : L) : ht (a - b) = ht a - ht b := by
  rw [sub_eq_add_neg,ht_add,ht_neg,sub_eq_add_neg]

def Simple (d : ℤ) (a : L) := ∃ n : ℤ, n * 30 = d - ht a

/-- The affine simple roots have a strictly positive relation. -/
private theorem simple_positive {a : L} (ha : Rt a) (d : ℤ) (hd : d % 30 = 1) :
    ∃ b : L, Rt b ∧ Simple d b ∧ 0 < ip a b := by
  by_cases h : ∃ i : I, 0 < ip a (e i)
  · obtain ⟨i,hi⟩ := h
    exact ⟨e i,rt_e i,⟨d/30, by rw [ht_e]; omega⟩,hi⟩
  push Not at h
  refine ⟨-theta,rt_neg theta_rt,⟨d/30 + 1,by rw [ht_neg,theta_ht]; omega⟩,?_⟩
  rw [ip_neg_right,neg_pos,← ip_sum]
  have hsome : ∃ i : I, ip a (e i) ≠ 0 := by
    by_contra! hzero
    have hs := ip_sum a a
    simp [hzero,ip_self ha] at hs
  obtain ⟨i,hi⟩ := hsome
  exact Finset.sum_neg' (fun j _ => mul_nonpos_of_nonneg_of_nonpos (theta_pos j).le (h j))
    ⟨i,Finset.mem_univ _,mul_neg_of_pos_of_neg (theta_pos i) ((h i).lt_of_ne hi)⟩

theorem simple_above {a : L} (ha : Rt a) {d : ℤ} (hd : d % 30 = 1 ∨ d % 30 = 29)
    (hna : ¬ Simple d a) : ∃ b : L, Rt b ∧ Simple d b ∧ Rt (b - a) := by
  have h : ∃ b : L, Rt b ∧ Simple d b ∧ 0 < ip a b := by
    rcases hd with hd | hd
    · exact simple_positive ha d hd
    obtain ⟨b,hb,⟨n,hn⟩,hp⟩ := simple_positive (rt_neg ha) (-d) (by omega)
    rw [ip_neg_left] at hp
    exact ⟨-b,rt_neg hb,⟨-n,by rw [ht_neg]; omega⟩,by rw [ip_neg_right]; exact hp⟩
  obtain ⟨b,hb,hs,hp⟩ := h
  have hn : b ≠ a := by rintro rfl; exact hna hs
  have hn' : b ≠ -a := by rintro rfl; rw [ip_neg_right,ip_self ha] at hp; omega
  have hi := ip_bound ha hb hn hn'
  refine ⟨b,hb,hs,(rt_sub_iff hb ha).mpr ?_⟩
  rw [ip_comm]
  omega

def Heights := ∀ a : L, Rt a → -30 < ht a ∧ ht a < 30 ∧ ht a ≠ 0

theorem height_gap (hh : Heights) {a b : L}
    (h : ∃ m : ℤ, m * 30 = ht a - ht b) : ¬Rt (a - b) := by
  rintro h'
  have hn := hh _ h'
  rw [ht_sub] at hn
  obtain ⟨m,hm⟩ := h
  omega

set_option maxHeartbeats 1500000 in
theorem charge_nonzero {k : Type} [Field k] (h : I → k) (hn : h ≠ 0) :
    ∃ a : L, Rt a ∧ charge a h ≠ 0 := by
  by_contra! hzero
  have H (i : I) := hzero _ (rt_e i)
  have h₀ := H 0
  have h₁ := H 1
  have h₂ := H 2
  have h₃ := H 3
  have h₄ := H 4
  have h₅ := H 5
  have h₆ := H 6
  have h₇ := H 7
  norm_num [charge,ip,D,e,I,Fin.sum_univ_succ] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  apply hn
  funext i
  fin_cases i
  · change h 0 = 0
    linear_combination 30 * h₀ + 15 * h₁ + 20 * h₂ + 10 * h₃ + 24 * h₄ + 18 * h₅ + 12 * h₆ + 6 * h₇
  · change h 1 = 0
    linear_combination 15 * h₀ + 8 * h₁ + 10 * h₂ + 5 * h₃ + 12 * h₄ + 9 * h₅ + 6 * h₆ + 3 * h₇
  · change h 2 = 0
    linear_combination 20 * h₀ + 10 * h₁ + 14 * h₂ + 7 * h₃ + 16 * h₄ + 12 * h₅ + 8 * h₆ + 4 * h₇
  · change h 3 = 0
    linear_combination 10 * h₀ + 5 * h₁ + 7 * h₂ + 4 * h₃ + 8 * h₄ + 6 * h₅ + 4 * h₆ + 2 * h₇
  · change h 4 = 0
    linear_combination 24 * h₀ + 12 * h₁ + 16 * h₂ + 8 * h₃ + 20 * h₄ + 15 * h₅ + 10 * h₆ + 5 * h₇
  · change h 5 = 0
    linear_combination 18 * h₀ + 9 * h₁ + 12 * h₂ + 6 * h₃ + 15 * h₄ + 12 * h₅ + 8 * h₆ + 4 * h₇
  · change h 6 = 0
    linear_combination 12 * h₀ + 6 * h₁ + 8 * h₂ + 4 * h₃ + 10 * h₄ + 8 * h₅ + 6 * h₆ + 3 * h₇
  · change h 7 = 0
    linear_combination 6 * h₀ + 3 * h₁ + 4 * h₂ + 2 * h₃ + 5 * h₄ + 4 * h₅ + 3 * h₆ + 2 * h₇
end Shift.Eight

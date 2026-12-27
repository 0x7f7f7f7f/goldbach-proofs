import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SieveMajor
-- SPDX-License-Identifier: Apache-2.0

/- A prime coordinate and an arbitrary collection of cofactors. The
cofactor weights can count factorizations, including multiplicities. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset ArithmeticFunction
open scoped BigOperators Classical

structure Family where
  s : Finset ℕ
  β : ℕ → ℂ
  low : ℕ
  high : ℕ
  positive : 0 < low
  pos : ∀ b ∈ s, 0 < b

namespace Family

variable (F : Family)

def active (b : ℕ) := if b ∈ F.s then F.β b else 0

def primes (n : ℕ) := conv F.active (clip F.low F.high mang) n

def smooth (D n : ℕ) :=
  ∑ b ∈ F.s, (F.β b / (b:ℂ)) * clip (b*F.low) (b*F.high) (model D) n

def rem (D n : ℕ) := F.primes n - F.smooth D n

def mass := ∑ b ∈ F.s, ‖F.β b‖
def normMass := ∑ b ∈ F.s, ‖F.β b / (b:ℂ)‖

def rough (D : ℕ) := ∀ b ∈ F.s, ∀ q : ℕ, 0 < q → q ≤ D → b.Coprime q

def splitAt (T : ℕ) := F.s = {1} ∨ ∀ b ∈ F.s, T ≤ b

def supported (L U : ℕ) := ∀ b ∈ F.s, L ≤ b*F.low ∧ b*F.high ≤ U

lemma mass_nonneg : 0 ≤ F.mass := sum_nonneg fun _ _ => norm_nonneg _
lemma normMass_nonneg : 0 ≤ F.normMass := sum_nonneg fun _ _ => norm_nonneg _

lemma active_le {V : ℝ} (hv : 0 < V) (h : ∀ b ∈ F.s, ‖F.β b‖ ≤ V) (b : ℕ) :
    ‖F.active b‖ ≤ V := by
  unfold active
  split
  · exact h _ ‹_›
  · simpa using hv.le

lemma clipped_multiples {b : ℕ} (hb : 0 < b) (n : ℕ) :
    clip (b*F.low) (b*F.high) (onMultiples b) n =
      if b ∣ n then clip F.low F.high mang (n/b) else 0 := by
  by_cases h : b ∣ n
  · obtain ⟨m,rfl⟩ := h
    simp only [clip,mem_Icc,onMultiples,Nat.mul_le_mul_left_iff hb,dvd_mul_right,ite_true,
      Nat.mul_div_cancel_left _ hb]
  simp [clip,onMultiples,h]

lemma primes_eq (n : ℕ) : F.primes n =
    ∑ b ∈ F.s, F.β b * clip (b*F.low) (b*F.high) (onMultiples b) n := by
  by_cases hn : n = 0
  · subst n
    rw [primes,conv,Nat.divisorsAntidiagonal_zero,sum_empty]
    symm
    refine sum_eq_zero fun b hb => ?_
    have hp := Nat.mul_pos (F.pos b hb) F.positive
    simp [clip,not_le.mpr hp]
  rw [primes,conv,Nat.sum_divisorsAntidiagonal (f:=fun b a =>
    F.active b * clip F.low F.high mang a)]
  have he : n.divisors.filter (· ∈ F.s) = F.s.filter (· ∣ n) := by
    ext b
    simp [Nat.mem_divisors,hn,and_comm]
  simp only [active,ite_mul,zero_mul]
  rw [← sum_filter,he,sum_filter]
  refine sum_congr rfl fun b hb => ?_
  rw [F.clipped_multiples (F.pos b hb),mul_ite,mul_zero]

lemma rem_eq (D n : ℕ) : F.rem D n =
    ∑ b ∈ F.s, F.β b * row F.low F.high b D n := by
  rw [rem,primes_eq,smooth,← sum_sub_distrib]
  refine sum_congr rfl fun b hb => ?_
  unfold row clip residue
  split <;> ring

lemma rem_vanish {L U n : ℕ} (hF : F.supported L U) (hn : n ∉ Icc L U) (D : ℕ) :
    F.rem D n = 0 := by
  rw [rem_eq]
  refine sum_eq_zero fun b hb => ?_
  have h := hF b hb
  have hne : n ∉ Icc (b*F.low) (b*F.high) := fun h' => hn (Icc_subset_Icc h.1 h.2 h')
  simp [row,clip,hne]

lemma mang_cap {a U : ℕ} (hu : 0 < U) (ha : a ≤ U) :
    ‖clip F.low F.high mang a‖ ≤ Real.log U := by
  unfold clip
  split
  · rw [mang,Complex.norm_of_nonneg vonMangoldt_nonneg]
    exact vonMangoldt_le_log.trans (log_cap hu ha)
  rw [norm_zero]
  exact Real.log_nonneg (by exact_mod_cast hu)

lemma primes_bound {U : ℕ} {V : ℝ} (hu : 0 < U) (hv : 0 < V)
    (h : ∀ b ∈ F.s, ‖F.β b‖ ≤ V) {n : ℕ} (hn : n ≤ U) :
    ‖F.primes n‖ ≤ n.divisors.card * (V * Real.log U) := by
  rw [primes,conv,Nat.sum_divisorsAntidiagonal (f:=fun b a =>
    F.active b * clip F.low F.high mang a)]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun b hb => ?_
  rw [norm_mul]
  exact mul_le_mul (F.active_le hv h b) (F.mang_cap hu ((Nat.div_le_self _ _).trans hn))
    (norm_nonneg _) hv.le

lemma smooth_bound {D n : ℕ} {W : ℝ} (hw : ∀ d, ‖sieveC D d‖ ≤ W) :
    ‖F.smooth D n‖ ≤ F.normMass * (n.divisors.card * W) := by
  have hW := (norm_nonneg _).trans (hw 0)
  have he : ‖model D n‖ ≤ n.divisors.card * W := by
    unfold model divWeight
    refine (norm_sum_le _ _).trans ?_
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=n.divisors) (fun d _ => hw d)
  refine (norm_sum_le _ _).trans ?_
  rw [normMass,sum_mul]
  refine sum_le_sum fun b hb => ?_
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  unfold clip
  split
  · exact he
  rw [norm_zero];positivity

lemma rem_bound {D n U : ℕ} {V W K : ℝ} (hu : 0 < U) (hv : 0 < V)
    (h : ∀ b ∈ F.s, ‖F.β b‖ ≤ V) (hw : ∀ d, ‖sieveC D d‖ ≤ W) (hn : n ≤ U)
    (hk : (n.divisors.card:ℝ) ≤ K) :
    ‖F.rem D n‖ ≤ K * (V * Real.log U) + F.normMass * (K * W) := by
  have hW := (norm_nonneg _).trans (hw 0)
  have hl : 0 ≤ Real.log U := Real.log_nonneg (by exact_mod_cast hu)
  exact (norm_sub_le _ _).trans (add_le_add
    ((F.primes_bound hu hv h hn).trans (mul_le_mul_of_nonneg_right hk (by positivity)))
    ((F.smooth_bound hw).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk hW) F.normMass_nonneg)))

end Family
end Conjectures.Goldbach.Maynard11over21.Single

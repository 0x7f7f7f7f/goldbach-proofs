import Conjectures.SampleCompression.QuadraticBound.FinishBudget

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Finish

open Real Finset RecordCount History
open scoped Classical

def goal (C d R H : ℝ) := H - 3*C^2*d*log (exp 1*R) - 30*C*d - d

structure Experiment (I A B X : Type*) [Fintype I] [Fintype A] [Fintype B]
    (d : ℕ) (C L t R m N n s H : ℝ) (D : I → X → ℝ) where
  p : I → ℝ
  v : I → ℝ
  mgf : Bound p D v (gamma d L)
  budget : ∀ i, v i ≤ variance C d L m
  common : 2 * ((d^3 : ℕ) : ℝ) * Fintype.card A ≤ exp (C*N*L)
  extra : (Fintype.card B : ℝ) ≤ exp (C*t^133*N*L)
  record : I → Word A B (d^3)
  distinct : Function.Injective record
  path : ∀ i, Account C d L (t^290) (t^880) m (record i)
  failed : I → Fin (d^3) → Bool
  survive : I → ℕ
  failure : ∀ j, (∑ i, if failed i j then p i else 0) ≤ 1/(d:ℝ)^6
  survival : (∑ i, if (∀ j, failed i j = false) ∧ s < (survive i : ℝ) then p i else 0)
    ≤ 1/(d:ℝ)^3
  potential : I → ℕ → ℝ
  initial : ∀ i, H - C*d*log (exp 1*(N/s)) ≤ potential i 0
  drift : ∀ j : Fin (d^3),
    (∑ i, p i * (potential i j.val - potential i (j.val+1))) ≤
      ∑ i, p i * (used (record i j) * fee C d L t N)
  upper : ∀ i, potential i (d^3) ≤ C*d*L
  entropy : 0 ≤ H ∧ H ≤ C*d*L
  input : n ≤ C*(d:ℝ)^2*R
  positive : 0 < s
  share : N*m ≤ s*n

namespace Experiment

variable {I A B X : Type*} [Fintype I] [Fintype A] [Fintype B]
  {d : ℕ} {C L t R m N n s H : ℝ} {D : I → X → ℝ}
  (e : Experiment I A B X d C L t R m N n s H D)

def valid (i : I) := (∀ j, e.failed i j = false) ∧ (e.survive i : ℝ) ≤ s

def bad (i : I) : ℝ :=
  (∑ j, if e.failed i j then e.p i else 0) +
    if (∀ j, e.failed i j = false) ∧ s < (e.survive i : ℝ) then e.p i else 0

def final (i : I) : ℝ := e.potential i (d^3)

lemma bad_nonneg (i : I) : 0 ≤ e.bad i := by
  unfold bad
  have hp := e.mgf.nonneg i
  exact add_nonneg (sum_nonneg fun _ _ => by split <;> first | assumption | exact le_rfl)
    (by split <;> first | assumption | exact le_rfl)

lemma cover_bad (i : I) (hi : ¬e.valid i) : e.p i ≤ e.bad i := by
  have hp := e.mgf.nonneg i
  have hn (j : Fin (d^3)) : 0 ≤ if e.failed i j then e.p i else 0 := by
    split <;> first | assumption | exact le_rfl
  unfold bad
  by_cases hf : ∀ j, e.failed i j = false
  · rw [ite_eq_left ⟨hf,lt_of_not_ge (fun hh => hi ⟨hf,hh⟩)⟩]
    exact le_add_of_nonneg_left (sum_nonneg fun j _ => hn j)
  push Not at hf
  obtain ⟨j,hj⟩ := hf
  have he := single_le_sum (f := fun j => if e.failed i j then e.p i else 0)
    (fun j _ => hn j) (mem_univ j)
  have hj' : e.failed i j = true := by simpa using hj
  simp only [hj', if_true] at he
  exact he.trans (le_add_of_nonneg_right (by split <;> first | assumption | exact le_rfl))

lemma bad_total (hd : 0 < (d:ℝ)) : (∑ i, e.bad i) ≤ 2/(d:ℝ)^3 := by
  unfold bad
  rw [sum_add_distrib, sum_comm]
  apply (add_le_add (sum_le_sum (fun j _ => e.failure j)) e.survival).trans
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  field_simp
  norm_num

theorem expectation (h : Scale C d L t R m N) :
    goal C d R H + d ≤ ∑ i, e.p i * e.final i := by
  have hi : H - 3*C^2*d*log (exp 1*R) ≤ ∑ i, e.p i * e.potential i 0 := by
    have hi (i : I) : H - 3*C^2*d*log (exp 1*R) ≤ e.potential i 0 :=
      (sub_le_sub_left (h.initial e.input e.positive e.share) H).trans (e.initial i)
    have z := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hi i) (e.mgf.nonneg i)
    rwa [← sum_mul, e.mgf.prob, one_mul] at z
  have z := sum_le_sum (s := univ) (fun j _ => e.drift j)
  rw [sum_comm] at z
  conv_rhs at z => rw [sum_comm]
  have tel (i : I) :
      (∑ j : Fin (d^3), e.p i * (e.potential i j.val - e.potential i (j.val+1))) =
        e.p i * e.potential i 0 - e.p i * e.final i := by
    have ht := sum_range_sub (fun j => -e.potential i j) (d^3)
    simp only [neg_sub_neg] at ht
    rw [← mul_sum, ← mul_sub, final,
      Fin.sum_univ_eq_sum_range (fun j => e.potential i j - e.potential i (j+1)), ht]
  have paid (i : I) :
      (∑ j, e.p i * (used (e.record i j) * fee C d L t N)) ≤ e.p i * (30*C*d) := by
    rw [← mul_sum, ← sum_mul]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (h.segment_count (e.path i)) h.fee_nonneg).trans h.total_fee)
      (e.mgf.nonneg i)
  simp only [tel, sum_sub_distrib] at z
  have hz := z.trans (sum_le_sum (fun i _ => paid i))
  rw [← sum_mul, e.mgf.prob, one_mul] at hz
  unfold goal
  linarith only [hi,hz]

include e in
lemma gap (h : Scale C d L t R m N) :
    goal C d R H ≤ C*d*L ∧ C*d*L - goal C d R H ≤ 100*C^2*d*L := by
  have hc := h.cp
  have hl := h.lp
  have hd := h.dp
  have hg := h.log_low
  unfold goal
  constructor
  · have hp : 0 ≤ 3*C^2*d*log (exp 1*R) :=
      mul_nonneg (by positivity) (zero_le_one.trans hg)
    linarith only [e.entropy.2,hp,mul_pos hc hd,hd]
  have e1 := mul_le_mul_of_nonneg_left h.log_high (show 0 ≤ 3*C^2*d by positivity)
  have e2 : C*d*L ≤ C^2*d*L := by
    have h0 := le_self_pow₀ h.c1 (by decide : 2 ≠ 0)
    gcongr
  have e3 := mul_le_mul_of_nonneg_left h.l1 (mul_pos hc hd).le
  have e4 := mul_le_mul_of_nonneg_right h.c1 hd.le
  linarith only [e.entropy.1,e1,e2,e3,e4,hd]

theorem select (h : Scale C d L t R m N) :
    ∃ i, 0 < e.p i ∧ e.valid i ∧ goal C d R H < e.final i ∧ ∀ x, D i x ≤ 1/L^2 := by
  have hd := h.dp
  have hl := h.lp
  have hc := h.cp
  have hn : 0 < ((d^3 : ℕ) : ℝ) := by rw [Nat.cast_pow]; positivity
  have hu := h.uniform_cost (h.histories hn e.common e.extra e.record e.distinct e.path)
  obtain ⟨hm,hg⟩ := e.gap h
  refine e.mgf.uniform (by unfold gamma; positivity) e.budget e.valid e.final e.bad hm
    e.upper e.bad_nonneg e.cover_bad ?_
  have hb := (add_le_add (e.bad_total hd) hu).trans
    (show 2/(d:ℝ)^3 + 1/(d:ℝ)^3 ≤ 3/(d:ℝ)^3 by exact le_of_eq (by ring))
  have hcost := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hm)
  have hpay := mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ 3/(d:ℝ)^3)
  exact (add_lt_add_right ((hcost.trans hpay).trans_lt h.exception) _).trans_le
    (e.expectation h)

end Experiment

end SampleCompression.Finish
end

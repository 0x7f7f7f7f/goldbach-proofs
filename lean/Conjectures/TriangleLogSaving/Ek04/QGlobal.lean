import Conjectures.TriangleLogSaving.Ek04.QFamily
import Conjectures.TriangleLogSaving.Ek04.QCost

open Finset ArithmeticFunction Filter
noncomputable section
namespace EK04.Q

def total (U j : ℕ) : ℝ := ∑ S ∈ groups U j, wt S * factor j

def charge (U : ℕ) (S : Parts) : ℝ := wt S * (bad (2^U) S).card

def loss (U j : ℕ) : ℝ := ∑ S ∈ groups U j, charge U S

def growth (U j : ℕ) : ℝ := 2^1999 * layer (boxP U j) 1999

variable {U j : ℕ} {S T : Parts}

theorem total_nn (U j : ℕ) : 0 ≤ total U j :=
  sum_nonneg fun _ _ => mul_nonneg (wt_nonneg _) (factor_nn _)

theorem growth_nn (U j : ℕ) : 0 ≤ growth U j :=
  mul_nonneg (pow_nonneg (by norm_num) _) (layer_nonneg _ _)

private theorem shuffle (a b c d : ℝ) : a*b*(c*d) = a*c*(d*b) := by ring

private theorem split_charge (a b c d e : ℝ) :
    a*b*(c*d+2*e) = a*c*(d*b)+a*(2*(b*e)) := by ring

private theorem shuffle_fee (a b c d e : ℝ) :
    a*(b*(c*(d*e))) = c*(a*d)*(e*b) := by ring

theorem total_step (hu : 1 ≤ U) (j : ℕ) :
    total U (j+1) = total U j * growth U j := by
  rw [total,groups_sum hu,total,Finset.sum_mul]
  refine sum_congr rfl fun S hs => ?_
  have hp := spec_of_mem hu hs
  rw [growth,layer,Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun T ht => ?_
  rw [wt_union (hp.dis (mem_powersetCard.mp ht).1),factor_step]
  exact shuffle _ _ _ _

theorem total_lb (hu : 1 ≤ U) (hr : ∀ j, Rich (boxP U j)) (j : ℕ) :
    (2:ℝ)^(3808*j) ≤ total U j := by
  induction j with
  | zero => simp [total, groups, factor, wt, num]
  | succ j ih =>
    rw [total_step hu, Nat.mul_succ, pow_add]
    exact mul_le_mul ih (hr j).growth (pow_nonneg (by norm_num) _) (total_nn _ _)

private theorem single_charge (h : Spec U j S)
    (ht : T ∈ (boxP U j).powersetCard 1999) :
    charge U (S ∪ T) ≤ charge U S * (2^1999 * wt T)
      + wt S * (2 * (wt T * bill (2^U) S T)) := by
  obtain ⟨hs,hk⟩ := mem_powersetCard.mp ht
  have hd := h.dis hs
  have hc := Nat.cast_le (α := ℝ) |>.mpr
    (bad_card (2^U) ((box_prime U j).sub hs) hd)
  rw [hk] at hc
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sum,
    Nat.cast_ofNat, ← Finset.mul_sum] at hc
  rw [charge,charge,wt_union hd]
  refine (mul_le_mul_of_nonneg_left hc (mul_nonneg (wt_nonneg _) (wt_nonneg _))).trans_eq ?_
  unfold bill
  exact split_charge _ _ _ _ _

private theorem fixed_charge (hu : 1 ≤ U) (h : Spec U j S) (hr : Rich (boxP U j)) :
    (∑ T ∈ (boxP U j).powersetCard 1999, charge U (S ∪ T)) ≤
      charge U S * growth U j + fee j * (wt S * factor j) * growth U j := by
  refine (sum_le_sum fun T ht => single_charge h ht).trans ?_
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  refine add_le_add le_rfl ?_
  refine (mul_le_mul_of_nonneg_left (weighted_bill hu h.primes h.card hr)
    (wt_nonneg _)).trans_eq ?_
  rw [factor_step, growth]
  exact shuffle_fee _ _ _ _ _

theorem loss_step (hu : 1 ≤ U) (hr : Rich (boxP U j)) :
    loss U (j+1) ≤ loss U j * growth U j + fee j * total U j * growth U j := by
  rw [loss,groups_sum hu]
  refine (sum_le_sum fun S hs => fixed_charge hu (spec_of_mem hu hs) hr).trans_eq ?_
  rw [sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  rfl

theorem loss_le (hu : 1 ≤ U) (hr : ∀ j, Rich (boxP U j)) (j : ℕ) :
    loss U j ≤ debt j * total U j := by
  induction j with
  | zero =>
    have he : bad (2^U) ∅ = ∅ := by
      ext A
      simp [mem_bad]
      rintro rfl h
      exact (h rfl).elim
    simp [loss,groups,charge,he,debt_zero]
  | succ j ih =>
    refine (loss_step hu (hr j)).trans ?_
    rw [debt_step,total_step hu,add_mul,← mul_assoc,← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right ih (growth_nn _ _)) le_rfl

end EK04.Q

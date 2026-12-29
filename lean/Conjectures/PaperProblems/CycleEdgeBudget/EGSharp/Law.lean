import Mathlib

namespace CyclePartitionProof

/-!
# Finite product sampling with arbitrary real label probabilities

All expectations are finite sums. Two independent labellings can be
interleaved along a fixed vertex subset by a mass-preserving involution.
-/

open Finset Real

namespace EGSharp

structure Law (C : Type*) [Fintype C] where
  wt : C → ℝ
  nonneg : ∀ c, 0 ≤ wt c
  total : ∑ c, wt c = 1

noncomputable section

namespace Law

variable {C V : Type*} [Fintype C] [Fintype V] (d : Law C)

def mass (f : V → C) := ∏ v, d.wt (f v)

variable [DecidableEq V]

def prob (P : (V → C) → Prop) : ℝ := by
  classical
  exact ∑ f, if P f then d.mass f else 0

omit [DecidableEq V] in
theorem positive (f : V → C) : 0 ≤ d.mass f :=
  prod_nonneg fun _ _ => d.nonneg _

theorem sum_mass : ∑ f : V → C, d.mass f = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun _ : V => d.wt)]
  simp [d.total]

theorem prob_nonneg (P : (V → C) → Prop) : 0 ≤ d.prob P := by
  classical
  unfold prob
  exact sum_nonneg fun f _ => ite_nonneg (d.positive f) le_rfl

theorem mono {P Q : (V → C) → Prop} (h : ∀ f, P f → Q f) : d.prob P ≤ d.prob Q := by
  classical
  unfold prob
  refine sum_le_sum fun f _ => ?_
  split_ifs with hp hq hq
  · exact le_rfl
  · exact (hq (h _ hp)).elim
  · exact d.positive _
  · exact le_rfl

theorem union (P Q : (V → C) → Prop) :
    d.prob (fun f => P f ∨ Q f) ≤ d.prob P + d.prob Q := by
  classical
  unfold prob
  rw [← sum_add_distrib]
  refine sum_le_sum fun f _ => ?_
  have := d.positive f
  split_ifs <;> grind

theorem many {I : Type*} [Fintype I] (P : I → (V → C) → Prop) :
    d.prob (fun f => ∃ i, P i f) ≤ ∑ i, d.prob (P i) := by
  classical
  unfold prob
  rw [sum_comm (s := (univ : Finset I))]
  refine sum_le_sum fun f _ => ?_
  have nonneg (i : I) (_ : i ∈ univ) :
      0 ≤ if P i f then d.mass f else 0 := ite_nonneg (d.positive _) le_rfl
  split
  next h =>
    obtain ⟨i,hi⟩ := h
    exact (ite_eq_left hi).symm.le.trans (single_le_sum nonneg (mem_univ i))
  next => exact sum_nonneg nonneg

theorem avoid {P : (V → C) → Prop} (h : d.prob P < 1) : ∃ f, ¬ P f := by
  classical
  by_contra! all
  simp only [prob,all,ite_true,d.sum_mass,lt_self_iff_false] at h

def mix (S : Finset V) (f g : V → C) (v : V) : C := if v ∈ S then f v else g v

def switch (S : Finset V) : ((V → C) × (V → C)) ≃ ((V → C) × (V → C)) where
  toFun a := (mix S a.1 a.2,mix S a.2 a.1)
  invFun a := (mix S a.1 a.2,mix S a.2 a.1)
  left_inv a := by ext v <;> simp [mix] <;> split <;> rfl
  right_inv a := by ext v <;> simp [mix] <;> split <;> rfl

lemma mix_mass (S : Finset V) (f g : V → C) :
    d.mass (mix S f g) * d.mass (mix S g f) = d.mass f * d.mass g := by
  unfold mass
  rw [← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun v _ => ?_
  unfold mix
  split
  · rfl
  · exact mul_comm _ _

theorem interleave (S : Finset V) (P : (V → C) → Prop) :
    d.prob P = ∑ f : V → C, d.mass f * d.prob (fun g => P (mix S f g)) := by
  classical
  let w (a : (V → C) × (V → C)) :=
    if P a.1 then d.mass a.1 * d.mass a.2 else 0
  have h : (∑ a, w a) = d.prob P := by
    rw [Fintype.sum_prod_type]
    unfold prob w
    refine sum_congr rfl fun f _ => ?_
    by_cases hf : P f
    · simp only [hf,ite_true,← Finset.mul_sum,d.sum_mass,mul_one]
    · simp [hf]
  rw [← h,← (switch S).sum_comp w,Fintype.sum_prod_type]
  refine sum_congr rfl fun f _ => ?_
  unfold prob
  rw [Finset.mul_sum]
  refine sum_congr rfl fun g _ => ?_
  change (if P (mix S f g) then d.mass (mix S f g) * d.mass (mix S g f) else 0) = _
  rw [mix_mass]
  split <;> simp

theorem expose (S : Finset V) (P A : (V → C) → Prop) (b : ℝ)
    (nonneg : 0 ≤ b)
    (bound : ∀ f, ¬ A f → d.prob (fun g => P (mix S f g)) ≤ b) :
    d.prob P ≤ d.prob A + b := by
  classical
  rw [interleave d S P]
  have one : (∑ f : V → C, d.mass f * b) = b := by rw [← sum_mul,sum_mass,one_mul]
  calc
    _ ≤ d.prob A + ∑ f : V → C, d.mass f * b := by
      unfold prob
      rw [← sum_add_distrib]
      refine sum_le_sum fun f _ => ?_
      by_cases ha : A f
      · rw [ite_eq_left ha]
        refine le_add_of_le_of_nonneg ?_ (mul_nonneg (d.positive f) nonneg)
        apply mul_le_of_le_one_right (d.positive f)
        rw [← d.sum_mass (V := V)]
        refine sum_le_sum fun g _ => ?_
        split
        · exact le_rfl
        · exact d.positive _
      · rw [ite_eq_right ha,zero_add]
        exact mul_le_mul_of_nonneg_left (bound f ha) (d.positive f)
    _ = _ := by rw [one]

end Law
end

end EGSharp

end CyclePartitionProof

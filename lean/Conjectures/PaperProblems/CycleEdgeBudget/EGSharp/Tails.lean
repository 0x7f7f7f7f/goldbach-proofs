import Conjectures.PaperProblems.CycleEdgeBudget.EGSharp.Deviation

namespace CyclePartitionProof

/-!
# One-sided deviation estimates for neighbourhoods

Only the indicated one-sided comparison with the mean is needed.
-/

open Finset Real

namespace EGSharp.Law

noncomputable section

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (d : Law C) (c : C) {t a b E : ℝ}

theorem low (S : Finset V) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (mean : a ≤ d.wt c*S.card) (e : (t^2-t)*a+t*b ≤ E)
    (P : (V → C) → Prop)
    (event : ∀ f, P f → ((S ∩ bucket c f).card : ℝ) ≤ b) :
    d.prob P ≤ Real.exp E := by
  have lt : |-t| ≤ 1 := by rw [abs_neg,abs_of_nonneg ht]; exact ht'
  apply (d.count_deviation c S lt P (B := -t*b)
    (fun f h => mul_le_mul_of_nonpos_left (event f h) (neg_nonpos.mpr ht))).trans
  apply Real.exp_le_exp.mpr
  have nonpos : t^2-t ≤ 0 := by nlinarith
  linarith only [e,mul_le_mul_of_nonpos_left mean nonpos]

theorem high (S : Finset V) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (mean : d.wt c*S.card ≤ a) (e : (t+t^2)*a-t*b ≤ E)
    (P : (V → C) → Prop)
    (event : ∀ f, P f → b ≤ ((S ∩ bucket c f).card : ℝ)) :
    d.prob P ≤ Real.exp E := by
  apply (d.count_deviation c S (show |t| ≤ 1 by rwa [abs_of_nonneg ht]) P
    (B := t*b) (fun f h => mul_le_mul_of_nonneg_left (event f h) ht)).trans
  apply Real.exp_le_exp.mpr
  linarith only [e,mul_le_mul_of_nonneg_left mean
    (show 0 ≤ t+t^2 from add_nonneg ht (sq_nonneg t))]


def coin (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) : Law Bool where
  wt x := if x then p else 1-p
  nonneg x := by cases x <;> simp [hp,hu]
  total := by simp

def colours (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1/256) : Law (Option (Fin 3)) where
  wt x := match x with
    | none => 1-3*p
    | some _ => p
  nonneg x := by cases x <;> simp only <;> linarith
  total := by
    rw [Fintype.sum_option]
    simp

end
end EGSharp.Law

end CyclePartitionProof

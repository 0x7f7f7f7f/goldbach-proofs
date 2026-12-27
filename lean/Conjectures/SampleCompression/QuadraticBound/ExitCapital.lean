import Conjectures.SampleCompression.QuadraticBound.LeafAncestry

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.ExitCapital

open Finset Real SampleCompression.Potential SampleCompression.Prefix
  SampleCompression.Drift SampleCompression.LeafMove SampleCompression.SegmentBudget
  SampleCompression.FrozenBudget SampleCompression.CoinEntropy SampleCompression.StepTails
  SampleCompression.LeafAncestry
open scoped Classical

variable {n : ℕ} {H J : Type*} {t B b C : ℝ} {g : Base n} {P : Front n H} {L : Book n H}

def mark (P : Front n H) (x : Atom n H) : ℝ := if P.paid x then 1 else 0

def account (P : Front n H) (L : Book n H) (t : ℝ) (x : Atom n H) :=
  mark P x + if P.permitted x then reserve t (L x) else 0

lemma mark_nn (P : Front n H) (x : Atom n H) : 0 ≤ mark P x := by
  unfold mark
  split <;> norm_num

lemma mark_le (P : Front n H) (L : Book n H) (t : ℝ) (x : Atom n H) :
    mark P x ≤ account P L t x := by
  unfold account
  split
  · exact le_add_of_nonneg_right (reserve_nn _ _)
  · exact le_of_eq (add_zero _).symm

lemma account_nn (P : Front n H) (L : Book n H) (t : ℝ) (x : Atom n H) :
    0 ≤ account P L t x := (mark_nn _ _).trans (mark_le _ _ _ _)

def growth (n : ℕ) (b B t : ℝ) :=
  4*(12*B)^2 + 10*t^2*activeCost n b B

lemma growth_nn (n : ℕ) (hb : 0 ≤ b) (B t : ℝ) : 0 ≤ growth n b B t := by
  unfold growth activeCost
  have hl : 0 ≤ b + log 2 := add_nonneg hb (log_nonneg (by norm_num))
  positivity

variable [Fintype H] {K : Kernel (Mask n) H} {s : State H (Mask n)}

def paidMass (s : State H (Mask n)) (P : Front n H) :=
  ∑ x : Atom n H, atoms s x * mark P x

def capital (s : State H (Mask n)) (P : Front n H) (L : Book n H) (t : ℝ) :=
  ∑ x : Atom n H, atoms s x * account P L t x

lemma capital_nn (s : State H (Mask n)) (P : Front n H) (L : Book n H) (t : ℝ) :
    0 ≤ capital s P L t :=
  sum_nonneg fun _ _ => mul_nonneg (atoms_nonneg _ _) (account_nn _ _ _ _)

lemma paid_le (s : State H (Mask n)) (P : Front n H) (L : Book n H) (t : ℝ) :
    paidMass s P ≤ capital s P L t :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (mark_le P L t x) (atoms_nonneg s x)

lemma total_atoms (s : State H (Mask n)) : ∑ x : Atom n H, atoms s x = 1 := by
  rw [Fintype.sum_prod_type]
  exact s.total

lemma initial (g : Base n) (s : State H (Mask n)) (t : ℝ) :
    capital s (first g H) (fun _ _ => 0) t = 2 * exp (-(t * log 2)) := by
  have hm (x : Atom n H) : mark (first g H) x = 0 := ite_eq_right (show ¬ (first g H).paid x from not_false)
  simp only [capital,account,hm]
  simp only [first,ite_true,ite_false,zero_add,reserve,zero_sub,
    ← sum_mul,total_atoms,one_mul,mul_neg,two_mul]

variable [Fintype J] [DecidableEq J] {F : Frame g J C s}

lemma child_account (h : Control K P F b B) (hv : LeafAncestry.Valid g K s P L)
    (ht : Params (12*B) t) (i : Fin n) (a : Bool) (x : Atom n H) :
    account (child F K P i a) (nextBook F (12*B) L i a) t x ≤
      mark P x + if live F x then reserve t (nextBook F (12*B) L i a x) else 0 := by
  by_cases hx : fired F K i a x
  · have he := whole_leaf h hv ht i a hx
    simp only [account,mark,child,hx,hx.1,or_true,not_true_eq_false,and_false,
      if_true,if_false,add_zero]
    split <;> linarith only [he]
  · simp [account,mark,child,hx]

lemma fair_atom_account (h : Control K P F b B) (hv : LeafAncestry.Valid g K s P L)
    (ht : Params (12*B) t) (i : Fin n) (x : Atom n H) :
    ((1+(F.move i).x x.1 x.2) *
      account (child F K P i true) (nextBook F (12*B) L i true) t x +
     (1+ -(F.move i).x x.1 x.2) *
      account (child F K P i false) (nextBook F (12*B) L i false) t x)/2 ≤
      account P L t x * (1 + 4*(12*B)^2 +
        10*t^2 * (if live F x then (LeafAncestry.center F i x)^2 else 0)) := by
  have h1 := mul_le_mul_of_nonneg_left (child_account h hv ht i true x)
    (mul_pos_of_bound ((F.move i).xsmall x.1 x.2)).le
  have h2 := mul_le_mul_of_nonneg_left (child_account h hv ht i false x)
    (mul_pos_of_bound (x := -(F.move i).x x.1 x.2)
      (by rw [abs_neg]; exact (F.move i).xsmall _ _)).le
  by_cases hl : live F x
  · rw [ite_eq_left hl] at h1 h2 ⊢
    have hz := z_bound F h (by linarith only [ht.Mpos])
    have he := reserve_step ht (mean_bound F hz ht.Mpos i x) (actual_bound F hz ht.Mpos i x) (L x)
    have hm : 0 ≤ mark P x * (4*(12*B)^2 + 10*t^2*(LeafAncestry.center F i x)^2) :=
      mul_nonneg (mark_nn _ _) (by positivity)
    conv_rhs => rw [account,ite_eq_left (h.eligible x hl)]
    unfold nextBook at *
    linarith only [h1,h2,he,hm]
  · rw [ite_eq_right hl] at h1 h2 ⊢
    have he : mark P x ≤ account P L t x * (1 + 4*(12*B)^2 + 10*t^2*0) :=
      (mark_le _ _ _ _).trans (le_mul_of_one_le_right (account_nn _ _ _ _) (by nlinarith [sq_nonneg B]))
    linarith only [h1,h2,he]

omit [Fintype J] in
lemma mean_square (h : Control K P F b B) (hb : 0 ≤ b) (ht : Params (12*B) t)
    (x : Atom n H) :
    ∑ i, F.α.prob i * (if live F x then (LeafAncestry.center F i x)^2 else 0) ≤
      activeCost n b B := by
  by_cases hl : live F x
  · simp only [ite_eq_left hl,F.uniform,← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (leaf_mean F K hb h.guards ht.Mpos (z_bound F h (by linarith only [ht.Mpos])) hl) (by positivity)
  · simp only [ite_eq_right hl,mul_zero,sum_const_zero,activeCost]
    have hh := add_nonneg hb (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    positivity

omit [Fintype J] in
lemma avg_multiplier (h : Control K P F b B) (hb : 0 ≤ b) (ht : Params (12*B) t)
    (x : Atom n H) :
    ∑ i, F.α.prob i * (1 + 4*(12*B)^2 +
      10*t^2 * (if live F x then (LeafAncestry.center F i x)^2 else 0)) ≤
      exp (growth n b B t) := by
  have he := mean_square h hb ht x
  have hs := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 10*t^2)
  rw [mul_sum] at hs
  simp only [mul_add,sum_add_distrib,mul_left_comm (10*t^2)] at hs ⊢
  rw [← sum_mul,← sum_mul,F.α.total]
  have hf := add_one_le_exp (growth n b B t)
  unfold growth at hf ⊢
  linarith only [hs,hf]

lemma account_step (h : Control K P F b B) (hv : LeafAncestry.Valid g K s P L)
    (hb : 0 ≤ b) (ht : Params (12*B) t) (x : Atom n H) :
    (∑ i, F.α.prob i *
      ((atoms (branch F i true).next x *
        account (child F K P i true) (nextBook F (12*B) L i true) t x +
       atoms (branch F i false).next x *
        account (child F K P i false) (nextBook F (12*B) L i false) t x)/2)) ≤
    exp (growth n b B t) * (atoms s x * account P L t x) := by
  rw [mul_comm (exp _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (avg_multiplier h hb ht x)
    (mul_nonneg (atoms_nonneg _ _) (account_nn _ _ _ _)))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [updated,updated,mul_left_comm (atoms s x * account P L t x)]
  refine mul_le_mul_of_nonneg_left ?_ (F.α.nonneg i)
  change (atoms s x * (1 + (F.move i).x x.1 x.2) * _ +
    atoms s x * (1 + -(F.move i).x x.1 x.2) * _) / 2 ≤ _
  linarith only [mul_le_mul_of_nonneg_left (fair_atom_account h hv ht i x) (atoms_nonneg s x)]

theorem capital_step (h : Control K P F b B) (hv : LeafAncestry.Valid g K s P L)
    (hb : 0 ≤ b) (ht : Params (12*B) t) :
    (∑ i, F.α.prob i *
      ((capital (F.move i).next (child F K P i true) (nextBook F (12*B) L i true) t +
        capital (F.move i).flip.next (child F K P i false) (nextBook F (12*B) L i false) t)/2)) ≤
      exp (growth n b B t) * capital s P L t := by
  simp only [capital,← sum_add_distrib,div_eq_mul_inv,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  exact account_step h hv hb ht x

end SampleCompression.ExitCapital

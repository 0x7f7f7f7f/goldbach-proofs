import Conjectures.SampleCompression.QuadraticBound.ExitCapital

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Exceptional

open Finset Real SampleCompression.Potential SampleCompression.Prefix
  SampleCompression.Drift SampleCompression.LeafMove SampleCompression.SegmentBudget
  SampleCompression.FrozenBudget SampleCompression.CoinEntropy SampleCompression.StepTails
  SampleCompression.LeafAncestry SampleCompression.ExitCapital
open scoped Classical

variable {n m : ℕ} {H J : Type*} {t B b C : ℝ} {g : Base n} {P : Front n H} {L : Book n H}
  [Fintype H] {K : Kernel (Mask n) H} {s : State H (Mask n)} [Fintype J] [DecidableEq J]

def Run (K : Kernel (Mask n) H) (b B : ℝ) :
    {m : ℕ} → {s : State H (Mask n)} → Front n H → Segment g J H C m s → Prop
  | _, _, _, .stop => True
  | _, _, P, .node F a c =>
    Control K P F b B ∧ ∀ i, Run K b B (child F K P i true) (a i) ∧
      Run K b B (child F K P i false) (c i)

def endPaid (K : Kernel (Mask n) H) :
    {m : ℕ} → {s : State H (Mask n)} → Front n H → Segment g J H C m s → ℝ
  | _, s, P, .stop => paidMass s P
  | _, _, P, .node F a c =>
    ∑ i, F.α.prob i * ((endPaid K (child F K P i true) (a i) +
                         endPaid K (child F K P i false) (c i))/2)

def flag (K : Kernel (Mask n) H) (δ : ℝ) :
    {m : ℕ} → {s : State H (Mask n)} → Front n H → Segment g J H C m s → ℝ
  | _, s, P, .stop => if δ ≤ paidMass s P then 1 else 0
  | _, s, P, .node F a c =>
    if δ ≤ paidMass s P then 1 else
    ∑ i, F.α.prob i * ((flag K δ (child F K P i true) (a i) +
                         flag K δ (child F K P i false) (c i))/2)

def tail (n m : ℕ) (b B t : ℝ) :=
  2 * exp (m * growth n b B t - t * log 2)

variable {T : Segment g J H C m s}

lemma run_safe (hr : Run K b B P T) : safe b B T := by
  induction T generalizing P with
  | stop => trivial
  | node F a c ha hc =>
    rw [Run] at hr
    rw [safe]
    exact ⟨⟨hr.1.steps,K,hr.1.guards⟩,fun i =>
      ⟨ha i (hr.2 i).1,hc i (hr.2 i).2⟩⟩

theorem weighted (hr : Run K b B P T) (hv : LeafAncestry.Valid g K s P L)
    (hb : 0 ≤ b) (ht : Params (12*B) t) :
    endPaid K P T ≤ exp (m * growth n b B t) * capital s P L t := by
  induction T generalizing P L with
  | @stop m s =>
    have he := one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg m) (growth_nn n hb B t))
    exact (paid_le s P L t).trans (le_mul_of_one_le_left (capital_nn _ _ _ _) he)
  | @node m s F a c ha hc =>
    rw [Run] at hr
    rw [endPaid,Nat.cast_add,Nat.cast_one,add_mul,one_mul,exp_add,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (capital_step hr.1 hv hb ht) (exp_pos _).le)
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm (exp _)]
    refine mul_le_mul_of_nonneg_left ?_ (F.α.nonneg i)
    have hp := ha i (hr.2 i).1 (valid_child hr.1 hv ht i true)
    have hm := hc i (hr.2 i).2 (valid_child hr.1 hv ht i false)
    linarith only [hp,hm]

lemma paid_nonneg (s : State H (Mask n)) (P : Front n H) : 0 ≤ paidMass s P :=
  sum_nonneg fun _ _ => mul_nonneg (atoms_nonneg _ _) (mark_nn _ _)

lemma paid_next (F : Frame g J C s) (P : Front n H) (K : Kernel (Mask n) H)
    (i : Fin n) : paidMass s P ≤
       (paidMass (F.move i).next (child F K P i true) +
        paidMass (F.move i).flip.next (child F K P i false))/2 := by
  simp only [paidMass,← sum_add_distrib,div_eq_mul_inv,sum_mul]
  refine sum_le_sum fun x _ => ?_
  by_cases hp : P.paid x
  · simp only [mark,child,hp,true_or,if_true,mul_one]
    simpa only [div_eq_mul_inv,atoms] using (F.move i).fair_atom x.1 x.2 |>.symm.le
  · rw [show mark P x = 0 from ite_eq_right hp,mul_zero]
    exact mul_nonneg (add_nonneg (mul_nonneg (atoms_nonneg _ _) (mark_nn _ _))
      (mul_nonneg (atoms_nonneg _ _) (mark_nn _ _))) (by norm_num)

theorem paid_le_end (K : Kernel (Mask n) H) (P : Front n H) (T : Segment g J H C m s) :
    paidMass s P ≤ endPaid K P T := by
  induction T generalizing P with
  | stop => exact le_rfl
  | @node m s F a c ha hc =>
    rw [endPaid]
    have he : paidMass s P = ∑ i, F.α.prob i * paidMass s P := by
      rw [← sum_mul,F.α.total,one_mul]
    conv_lhs => rw [he]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (F.α.nonneg i)
    exact (paid_next F P K i).trans (div_le_div_of_nonneg_right
      (add_le_add (ha i _) (hc i _)) (by norm_num))

theorem flag_cost (K : Kernel (Mask n) H) (P : Front n H) (T : Segment g J H C m s) (δ : ℝ) :
    δ * flag K δ P T ≤ endPaid K P T := by
  induction T generalizing P with
  | @stop m s =>
    rw [flag,endPaid]
    split
    · rwa [mul_one]
    · rw [mul_zero]
      exact paid_nonneg _ _
  | @node m s F a c ha hc =>
    rw [flag]
    split
    · next he =>
      rw [mul_one]
      exact he.trans (paid_le_end _ _ _)
    · rw [endPaid,mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_left_comm δ]
      refine mul_le_mul_of_nonneg_left ?_ (F.α.nonneg i)
      linarith only [ha i (child F K P i true),hc i (child F K P i false)]

theorem exceptional (hr : Run K b B (first g H) T)
    (hp : ∀ x, 0 < atoms s x) (he : ∀ x, ref g K g.a x = atoms s x)
    (hb : 0 ≤ b) (ht : Params (12*B) t) :
    endPaid K (first g H) T ≤ tail n m b B t := by
  refine (weighted hr (origin K hp he) hb ht).trans_eq ?_
  rw [ExitCapital.initial,tail,sub_eq_add_neg,exp_add]
  ring

theorem probability (hr : Run K b B (first g H) T)
    (hp : ∀ x, 0 < atoms s x) (he : ∀ x, ref g K g.a x = atoms s x)
    (hb : 0 ≤ b) (ht : Params (12*B) t) {δ : ℝ} (hδ : 0 < δ) :
    flag K δ (first g H) T ≤ tail n m b B t / δ := by
  rw [le_div_iff₀ hδ,mul_comm]
  exact (flag_cost _ _ _ _).trans (exceptional hr hp he hb ht)

end SampleCompression.Exceptional

import Conjectures.SampleCompression.QuadraticBound.Exceptional

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.StoppedCost

open Finset Real SampleCompression.Potential SampleCompression.Prefix
  SampleCompression.Drift SampleCompression.LeafMove SampleCompression.SegmentBudget
  SampleCompression.FrozenBudget SampleCompression.StepTails
  SampleCompression.LeafAncestry SampleCompression.ExitCapital SampleCompression.Exceptional
open scoped Classical

variable {n m : ℕ} {H J : Type*} {t B b C A : ℝ} {g : Base n} {P : Front n H}
  [Fintype H] {K : Kernel (Mask n) H} {s : State H (Mask n)} [Fintype J] [DecidableEq J]

def transcript (F : Frame g J C s) := entropy (push (atoms s) F.f)

def info (F : Frame g J C s) (x : Atom n H) := -log (push (atoms s) F.f (F.f x))

def classified (F : Frame g J C s) (P : Front n H) (b : ℝ) : Prop :=
  ∀ x, ¬ live F x → P.paid x ∨ push (atoms s) F.f (F.f x) ≤ exp (-b)

def fee (F : Frame g J C s) (P : Front n H) (b : ℝ) :=
  if classified F P b then min 1 (transcript F / b) else 1

variable (F : Frame g J C s)

lemma info_sum : ∑ x, atoms s x * info F x = transcript F := by
  rw [transcript,entropy,push_sum]
  rfl

omit [Fintype J] in
lemma leaf_le (x : Atom n H) : push (atoms s) F.f (F.f x) ≤ 1 := by
  refine le_trans ?_ (total_atoms s).le
  refine sum_le_sum fun y _ => ?_
  unfold cut
  split
  · exact le_rfl
  · exact atoms_nonneg _ _

omit [Fintype J] in
lemma info_nn (x : Atom n H) : 0 ≤ info F x :=
  neg_nonneg.mpr (log_nonpos (Prices.push_nonneg (atoms_nonneg _) _ _) (leaf_le F x))

lemma transcript_nn : 0 ≤ transcript F := by
  rw [← info_sum]
  exact sum_nonneg fun x _ => mul_nonneg (atoms_nonneg _ _) (info_nn F x)

omit [Fintype J] [DecidableEq J] in
lemma frozen_sum :
    frozen F = ∑ x : Atom n H, atoms s x * (if live F x then 0 else 1) := by
  rw [Fintype.sum_prod_type]
  simp only [frozen,atoms,live]
  refine sum_congr rfl fun d _ => sum_congr rfl fun h _ => ?_
  by_cases hl : F.active (F.f (d,h)) = true
  · simp only [ite_eq_left hl]
    exact congrArg (s.P d h * ·) (ite_eq_left hl).symm
  · simp only [ite_eq_right hl]
    exact congrArg (s.P d h * ·) (ite_eq_right hl).symm

omit [Fintype J] [DecidableEq J] in
lemma frozen_le : frozen F ≤ 1 := by
  rw [frozen_sum]
  refine le_trans ?_ (total_atoms s).le
  refine sum_le_sum fun x _ => ?_
  by_cases hx : live F x <;> simp [hx,atoms_nonneg]

lemma classified_cost (hp : classified F P b) (hb : 0 < b) :
    frozen F ≤ transcript F / b + paidMass s P := by
  rw [frozen_sum,← info_sum,paidMass,div_eq_mul_inv,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have hm := atoms_nonneg s x
  have hi := info_nn F x
  have hn := mark_nn P x
  by_cases hx : live F x
  · rw [ite_eq_left hx,mul_zero]
    positivity
  rw [ite_eq_right hx,mul_one]
  rcases hp x hx with hp' | hl
  · rw [mark,ite_eq_left hp',mul_one]
    exact le_add_of_nonneg_left (by positivity)
  rcases hm.eq_or_lt with he | he
  · simp [← he]
  have hlog := log_le_log (push_pos (atoms_nonneg _) F.f he) hl
  rw [log_exp] at hlog
  have ht : 1 ≤ info F x * b⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ hb,one_mul,info]
    linarith only [hlog]
  rw [mul_assoc]
  exact le_add_of_le_of_nonneg (le_mul_of_one_le_right hm ht) (mul_nonneg hm hn)

lemma fee_cost (P : Front n H) (hb : 0 < b) : frozen F ≤ fee F P b + paidMass s P := by
  unfold fee
  split
  · next h =>
    rcases le_total 1 (transcript F / b) with h' | h'
    · rw [min_eq_left h']
      exact le_add_of_le_of_nonneg (frozen_le F) (paid_nonneg _ _)
    · rw [min_eq_right h']
      exact classified_cost F h hb
  · exact le_add_of_le_of_nonneg (frozen_le F) (paid_nonneg _ _)

lemma fee_nn (P : Front n H) (hb : 0 < b) : 0 ≤ fee F P b := by
  unfold fee
  split
  · exact le_min zero_le_one (div_nonneg (transcript_nn F) hb.le)
  · exact zero_le_one

def spent (K : Kernel (Mask n) H) (b : ℝ) :
    {m : ℕ} → {s : State H (Mask n)} → Front n H → Segment g J H C m s → ℝ
  | _, _, _, .stop => 0
  | _, _, P, .node F a c => fee F P b + ∑ i, F.α.prob i *
    ((spent K b (child F K P i true) (a i) + spent K b (child F K P i false) (c i))/2)

theorem time_bound (T : Segment g J H C m s) (K : Kernel (Mask n) H) (P : Front n H)
    (hb : 0 < b) : frozenTime T ≤ spent K b P T + m * endPaid K P T := by
  induction T generalizing P with
  | @stop m s =>
    simp only [frozenTime,spent,endPaid,zero_add]
    exact mul_nonneg (Nat.cast_nonneg _) (paid_nonneg s P)
  | @node m s F a c ha hc =>
    have ht := (fee_cost F P hb).trans
      (add_le_add_right (paid_le_end K P (Segment.node F a c)) (fee F P b))
    rw [endPaid] at ht
    rw [frozenTime,spent,endPaid,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [← add_assoc,add_right_comm (fee F P b + _),add_right_comm (fee F P b),add_assoc (fee F P b + _)]
    refine add_le_add ht ?_
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm (m:ℝ),← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (F.α.nonneg i)
    linarith only [ha i (child F K P i true),hc i (child F K P i false)]

def Caps (K : Kernel (Mask n) H) (A b : ℝ) :
    {m : ℕ} → {s : State H (Mask n)} → Front n H → Segment g J H C m s → ℕ → Prop
  | _, _, _, .stop, _ => True
  | _, _, P, .node F a c, lag =>
    ∃ j : ℕ,
      ((classified F P b ∧ transcript F ≤ A ∧ j ≤ lag) ∨
        ((∀ x, ¬live F x) ∧ j+1 ≤ lag)) ∧
      ∀ i, Caps K A b (child F K P i true) (a i) j ∧
           Caps K A b (child F K P i false) (c i) j

variable {T : Segment g J H C m s} {lag : ℕ}

lemma spent_bound (hc : Caps K A b P T lag) (ha : 0 ≤ A) (hb : 0 < b) :
    spent K b P T ≤ m * (A / b) + lag := by
  induction T generalizing P lag with
  | stop =>
    rw [spent]
    positivity
  | @node m s F a c hplus hminus =>
    rw [Caps] at hc
    obtain ⟨j,hj,hnext⟩ := hc
    have hf : fee F P b + j ≤ A / b + lag := by
      rcases hj with ⟨h1,h2,h3⟩ | ⟨_,h2⟩
      · rw [fee,ite_eq_left h1]
        exact add_le_add ((min_le_right _ _).trans (div_le_div_of_nonneg_right h2 hb.le))
          (Nat.cast_le.mpr h3)
      · have he : (j : ℝ) + 1 ≤ lag := by exact_mod_cast h2
        have hcost : fee F P b ≤ 1 := by
          unfold fee
          split
          · exact min_le_left _ _
          · exact le_rfl
        linarith only [he,hcost,div_nonneg ha hb.le]
    have he : ∑ i, F.α.prob i * (m * (A/b) + j) = m * (A/b) + j := by
      rw [← sum_mul,F.α.total,one_mul]
    rw [spent]
    refine le_trans (b := fee F P b + (m * (A / b) + j)) ?_ ?_
    · refine add_le_add_right ?_ _
      conv_rhs => rw [← he]
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (F.α.nonneg i)
      linarith only [hplus i (hnext i).1,hminus i (hnext i).2]
    · rw [Nat.cast_add,Nat.cast_one]
      linarith only [hf]

theorem accumulated (hr : Run K b B (first g H) T)
    (hp : ∀ x, 0 < atoms s x) (he : ∀ x, ref g K g.a x = atoms s x)
    (hb : 0 < b) (ht : Params (12*B) t) :
    frozenTime T ≤ spent K b (first g H) T + m * Exceptional.tail n m b B t :=
  (time_bound T K _ hb).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (exceptional hr hp he hb.le ht) (Nat.cast_nonneg m)) _)

theorem accumulated_cap (hr : Run K b B (first g H) T)
    (hp : ∀ x, 0 < atoms s x) (he : ∀ x, ref g K g.a x = atoms s x)
    (hb : 0 < b) (ht : Params (12*B) t)
    (hc : Caps K A b (first g H) T lag) (ha : 0 ≤ A) :
    frozenTime T ≤ m * (A/b + Exceptional.tail n m b B t) + lag := by
  linarith only [accumulated hr hp he hb ht,spent_bound hc ha hb]

end SampleCompression.StoppedCost

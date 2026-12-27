import Conjectures.SampleCompression.QuadraticBound.LiveState

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.PublicTree.LiveState
open Finset Real Finish Potential Prefix Compactness Reduction Teaching RecordCount
open Teaching.TraceEntropy Return
open scoped Classical

variable {X : Type} {H : Set (X → Bool)} [Fintype ↥H] {S : Sample X}
    {q : Law ↥H} {Z : Type} [Fintype Z] [DecidableEq Z] {N d n m : ℕ}
    {z : Rows q → Z} {C t R : ℝ}

theorem exact_gain {P Q : Law (Rows q)} (E F : Finset ↥S)
    (same : push P.prob z = push Q.prob z)
    (joint : push P.prob (fun i => (z i,old q E i)) = push Q.prob (fun i => (z i,old q E i))) :
    TraceEntropy.cond P z (old q (E ∪ F)) - TraceEntropy.cond Q z (old q E) =
      TraceEntropy.cond P (fun i => (z i,old q E i)) (old q F) := by
  have h : obs P (fun i => (z i,old q (E ∪ F) i)) =
      obs P (fun i => ((z i,old q E i),old q F i)) := by
    apply obs_eq
    · intro i j eq
      obtain ⟨a,b⟩ := Prod.mk.inj eq
      have hh := (old_iff _ _ _).mp b
      exact Prod.ext (Prod.ext a ((old_iff E i j).mpr fun x hx => hh x (mem_union_left _ hx)))
        ((old_iff F i j).mpr fun x hx => hh x (mem_union_right _ hx))
    · intro i j eq
      obtain ⟨⟨a,b⟩,c⟩ := (show (z i = z j ∧ old q E i = old q E j) ∧
        old q F i = old q F j by simpa only [Prod.mk.injEq] using eq)
      refine Prod.ext a ((old_iff (E ∪ F) i j).mpr fun x hx => ?_)
      exact (mem_union.mp hx).elim ((old_iff E i j).mp b x) ((old_iff F i j).mp c x)
  unfold TraceEntropy.cond
  rw [h]
  simp only [obs_entropy,joint,same]
  ring

variable (sc : Scale C d (logD d) t R m N)
    (x : LiveState S q z d n m N C)

omit [Fintype Z] in
include sc in
theorem small_before : (x.E.card:ℝ) ≤ 2*C^2*m := by
  have hc := sc.cp
  apply le_of_mul_le_mul_right _ (mul_pos sc.dp sc.lp)
  exact x.credit.trans ((mul_le_mul_of_nonneg_left x.trace
    (by positivity : (0:ℝ) ≤ 2*C*m)).trans_eq (by ring))

theorem slot_pay {A B : Type} {a : Letter A B} {T G b : ℝ} {j : ℕ}
    (h : Slot C d (logD d) (t^290) (t^880) m a T G j b) :
    (j:ℝ)*(d*logD d) ≤ 2*C*m*G ∧ (j:ℝ)*(d*logD d) ≤ 2*t^290*m := by
  cases h with
  | transfer _ _ _ hg hw =>
    exact ⟨by linarith only [hw,mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg m)],hw⟩
  | _ =>
    have hp : 0 ≤ t^290 := by
      rw [show (290:ℕ) = 145*2 by decide, pow_mul]
      exact sq_nonneg _
    simp only [Nat.cast_zero,zero_mul,mul_zero,le_refl,true_and]
    exact mul_nonneg (mul_nonneg (by norm_num) hp) (Nat.cast_nonneg m)

variable {A B : Type} {a : Letter A B} {T b : ℝ} {j : ℕ}
  (hm : m ≤ n) (hn : (n:ℝ) ≤ C*(d:ℝ)^2*R)
  (hv : Menu.VCAtMost H d)
  (P : Law (Rows q)) (F : Finset ↥S)

include sc hm hn hv in
theorem maintain (cost : F.card ≤ j)
    (h : Slot C d (logD d) (t^290) (t^880) m a T
      (TraceEntropy.cond P z (old q (x.E ∪ F)) - TraceEntropy.cond x.Q z (old q x.E)) j b) :
    TraceEntropy.cond P z (old q (x.E ∪ F)) ≤ C*d*logD d ∧
    ((x.E ∪ F).card:ℝ)*(d*logD d) ≤ 2*C*m*TraceEntropy.cond P z (old q (x.E ∪ F)) := by
  have hd := sc.dp
  have hl := sc.lp
  have hc := sc.cp
  have hd' : 1 ≤ d := Nat.cast_le.mp (by simpa using sc.d1 : ((1:ℕ):ℝ) ≤ d)
  have e : ((x.E ∪ F).card:ℝ) ≤ (x.E.card:ℝ) + j := by
    exact_mod_cast (card_union_le x.E F).trans (Nat.add_le_add_left cost _)
  obtain ⟨pay,limit⟩ := slot_pay h
  refine ⟨?_, by linarith only [x.credit,pay,mul_le_mul_of_nonneg_right e (mul_pos hd hl).le]⟩
  have jb : (j:ℝ) ≤ 2*m := by
    apply le_of_mul_le_mul_right _ (mul_pos hd hl)
    have ha : t^290 ≤ (d:ℝ)*logD d := by
      apply le_trans _ (le_mul_of_one_le_right hd.le sc.l1)
      rw [sc.root]
      exact pow_le_pow_right₀ sc.tpos (by decide)
    linarith only [limit, mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg m)]
  have c : 2*C ≤ d := by linarith only [sc.cm,sc.td,hc]
  have cd : C ≤ d := by linarith only [c,hc]
  have ld : logD d ≤ d := by linarith only [sc.lm,sc.td,hl]
  have hr : R ≤ (d:ℝ)^2 := sc.high.trans (by rw [sq]; exact mul_le_mul cd ld hl.le hd.le)
  have mn : (m:ℝ) ≤ (d:ℝ)^5 := by
    refine (Nat.cast_le.mpr hm).trans (hn.trans ?_)
    refine (mul_le_mul (mul_le_mul_of_nonneg_right cd (sq_nonneg _)) hr sc.rp.le
      (by positivity)).trans_eq ?_
    ring
  have size : ((x.E ∪ F).card:ℝ) ≤ 2*(d:ℝ)^7 := by
    have r : C^2 + 1 ≤ (d:ℝ)^2 := by
      nlinarith only [pow_le_pow_left₀ (by positivity) c 2,one_le_pow₀ (n:=2) sc.c1]
    calc
      _ ≤ 2*(C^2+1)*m := by linarith only [e,small_before sc x,jb]
      _ ≤ 2*(d:ℝ)^2*(d:ℝ)^5 :=
        mul_le_mul (mul_le_mul_of_nonneg_left r (by norm_num)) mn (by positivity) (by positivity)
      _ = _ := by ring
  apply (cond_le_obs P z _).trans
  rw [obs_entropy,← extend_marginal]
  have aux := (Sauer.record_entropy (x.E ∪ F) (extendLaw P) hd' hv).trans
    (mul_le_mul_of_nonneg_left (log_of_size sc hd' size) hd.le)
  apply aux.trans
  linarith only [mul_le_mul_of_nonneg_right sc.constant (mul_pos hd hl).le,mul_pos hd hl]

end SampleCompression.PublicTree.LiveState
end

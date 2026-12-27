import Conjectures.SampleCompression.QuadraticBound.Encoding

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Teaching.Encoding

open SampleCompression.Potential SampleCompression.Prefix SampleCompression.RootEdges
  Prediction TraceEntropy Positive Sparse Finset Real

open scoped Classical
variable {H Z : Type*} {n m M k : ℕ} {A : Design}

def meanLength (A : Design) (n M k : ℕ) : ℝ :=
  8*A.d + (3 * (8*A.d) / (M:ℝ))^k * n

def budget (A : Design) (n m M k : ℕ) (H₀ : ℝ) :=
  Code.overhead (Keys A n) n + allowance n m A.d A.κ H₀ +
    2 * A.density * H₀ + meanLength A n M k * log 2

namespace Scheme

variable {Y : H → Mask n} {z : H → Z} (s : Scheme A Y z m M k)

theorem width_bound (U : TestSet k M) :
    M * (s.G ∪ s.V U).card ≤ M * (2*m) + U.card * (2*n) := by
  apply (Nat.mul_le_mul_left M (card_union_le _ _)).trans
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ s.G_bound) (s.bucket U)

theorem failed_nonneg (e : A.Entry n) (g : OneInclusion.Row n) :
    0 ≤ e.failed g := by
  unfold Design.Entry.failed Design.badBit
  split <;> norm_num

theorem failed_eq_one (e : A.Entry n) (g : OneInclusion.Row n)
    (h : e.failed g ≠ 0) : e.failed g = 1 := by
  unfold Design.Entry.failed Design.badBit at *
  split <;> simp_all

variable [Fintype H] [DecidableEq Z]

def secondary (q : Law H) :=
  ∑ i, informationWeight q z Y i * (s.row i).failed s.g₁

def tagCharge (q : Law H) := ∑ i, q.prob i * (s.rowTag i).1

theorem total_exception (q : Law H) :
    ∑ i, q.prob i * Code.exceptionInfo q z Y s.metadata i ≤
      exceptionCharge q z Y s.c A.κ + s.secondary q := by
  unfold exceptionCharge secondary
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hw := information_nonneg q z Y i
  have h₂ := mul_nonneg hw (failed_nonneg (s.row i) s.g₁)
  unfold Code.exceptionInfo
  by_cases hi : s.good i
  · rw [metadata, dite_eq_left hi, Sum.elim_inr, mul_zero]
    exact add_nonneg (by split <;> first | exact hw | exact le_rfl) h₂
  rw [metadata, dite_eq_right hi, Sum.elim_inl]
  split
  next => exact le_add_of_nonneg_right h₂
  next hb =>
    have hf : (s.row i).failed s.g₁ ≠ 0 := fun h => hi ⟨le_of_not_gt hb,h⟩
    rw [failed_eq_one _ _ hf, mul_one, zero_add]
    exact le_rfl

omit [DecidableEq Z] in
theorem total_length (q : Law H) :
    ∑ i, q.prob i * (Code.length (s.metadata i) : ℝ) ≤ s.tagCharge q := by
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (q.nonneg i)
  apply Nat.cast_le.mpr
  unfold metadata
  split
  · exact le_rfl
  · exact Nat.zero_le _

theorem initial_recovery (q : Law H) :
    cond q z Y = cond q z (observe Y s.G) + cond q s.common s.metadata +
      cond q s.augmented s.virtual := by
  have he := obs_eq q s.full_determines s.recover_full
  unfold TraceEntropy.cond
  rw [he]
  unfold augmented common
  ring_nf
  symm
  rw [sub_eq_iff_eq_add]
  congr 1
  congr 1

theorem conditional_cost [Fintype Z] (q : Law H)
    (h₀ : exceptionCharge q z Y s.c A.κ ≤ allowance n m A.d A.κ (cond q z Y))
    (h₁ : s.secondary q ≤ 2 * A.density * cond q z Y)
    (ht : s.tagCharge q ≤ meanLength A n M k) :
    cond q s.common s.metadata ≤ budget A n m M k (cond q z Y) := by
  have hc := Code.entropy_bound q z Y s.metadata s.left_metadata
  have he := (s.total_exception q).trans (add_le_add h₀ h₁)
  have hl := mul_le_mul_of_nonneg_right ((s.total_length q).trans ht)
    (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have hco := conditioning q s.common s.metadata z (fun i j h => (Prod.mk.inj h).1)
  apply hco.trans
  apply hc.trans
  unfold budget
  linarith only [he,hl]

variable [Fintype Z]

theorem common_preserved {q Q : Law H}
    (h : push Q.prob s.augmented = push q.prob s.augmented) :
    push Q.prob s.common = push q.prob s.common := by
  funext y
  have he := congrArg
    (fun p : ((Z × Mask n) × DesignData A n) → ℝ =>
      ∑ a, p a * (if a.1 = y then 1 else 0)) h
  rw [push_sum, push_sum] at he
  simp only [augmented] at he
  refine Eq.trans ?_ (Eq.trans he ?_)
  · refine sum_congr rfl fun i _ => ?_
    by_cases e : s.common i = y <;> simp [cut,e]
  · refine sum_congr rfl fun i _ => ?_
    by_cases e : s.common i = y <;> simp [cut,e]

theorem old_preserved {q Q : Law H}
    (h : push Q.prob s.augmented = push q.prob s.augmented) :
    push Q.prob z = push q.prob z := by
  funext y
  have he := congrArg
    (fun p : (Z × Mask n) → ℝ =>
      ∑ a, p a * (if a.1 = y then 1 else 0)) (s.common_preserved h)
  rw [push_sum, push_sum] at he
  simp only [common] at he
  refine Eq.trans ?_ (Eq.trans he ?_)
  · refine sum_congr rfl fun i _ => ?_
    by_cases e : z i = y <;> simp [cut,e]
  · refine sum_congr rfl fun i _ => ?_
    by_cases e : z i = y <;> simp [cut,e]

theorem return_inequality {q Q : Law H}
    (h : push Q.prob s.augmented = push q.prob s.augmented)
    (U : TestSet k M) {E : Type*} [Fintype E] [DecidableEq E] (extra : H → E) :
    cond q z (observe Y s.G) +
      cond Q s.augmented (fun i => (s.virtual i ∩ U, extra i)) ≤
    cond Q z (fun i => (observe Y (s.G ∪ s.V U) i, extra i)) := by
  let v (i : H) := (observe Y (s.G ∪ s.V U) i, extra i)
  let b (i : H) := (s.virtual i ∩ U, extra i)
  let w (i : H) := (z i, v i)
  have hw : determines w s.common := by
    intro i j he
    obtain ⟨hz, hv⟩ := Prod.mk.inj he
    apply Prod.ext hz
    apply (observe_iff _ _ _ _).mpr
    exact fun l hl => (observe_iff _ _ _ _).mp (Prod.mk.inj hv).1 l (mem_union_left _ hl)
  have hb : determines (fun i => (s.augmented i,w i)) b := by
    intro i j he
    obtain ⟨ha, hw'⟩ := Prod.mk.inj he
    obtain ⟨hr, ht⟩ := Prod.mk.inj (Prod.mk.inj hw').2
    refine Prod.ext (s.recover_selected U _ _ (Prod.ext ha ?_)) ht
    apply (observe_iff _ _ _ _).mpr
    exact fun l hl => (observe_iff _ _ _ _).mp hr l (mem_union_right _ hl)
  have ht := return_bound Q z s.augmented s.common w b
    (fun _ _ h => (Prod.mk.inj h).1) hw hb
  have hc : obs Q s.common = obs q s.common := by
    rw [obs_entropy, obs_entropy, s.common_preserved h]
  have hz : obs Q z = obs q z := by
    rw [obs_entropy, obs_entropy, s.old_preserved h]
  have hwe : cond Q z w = cond Q z v := by
    have he : obs Q (fun i => (z i,w i)) = obs Q (fun i => (z i,v i)) :=
      obs_eq Q (fun _ _ e => (Prod.mk.inj e).2)
        (fun _ _ e => Prod.ext (Prod.mk.inj e).1 e)
    unfold TraceEntropy.cond
    rw [he]
  rw [hc,hz,hwe] at ht
  exact ht

end Scheme

variable [Fintype H] [Fintype Z] [DecidableEq Z]

theorem teaching_bridge (A : Design) (q : Law H) (z : H → Z)
    (Y : H → Mask n) (hv : VC Y A.d)
    (m : ℕ) (hm : 0 < m) (hm' : m ≤ n) (hsize : (n : ℝ)*A.p ≤ m/4)
    (M k : ℕ) (hM : 0 < M) (hn : 2*M ≤ n) :
    ∃ s : Scheme A Y z m M k,
      cond q s.common s.metadata ≤ budget A n m M k (cond q z Y) ∧
      cond q z Y - budget A n m M k (cond q z Y) ≤
        cond q z (observe Y s.G) + cond q s.augmented s.virtual ∧
      ∀ Q : Law H, push Q.prob s.augmented = push q.prob s.augmented →
        push Q.prob z = push q.prob z ∧
        ∀ (U : TestSet k M) (E : Type) [Fintype E] [DecidableEq E] (extra : H → E),
          cond q z (observe Y s.G) +
            cond Q s.augmented (fun i => (s.virtual i ∩ U, extra i)) ≤
          cond Q z (fun i => (observe Y (s.G ∪ s.V U) i, extra i)) := by
  obtain ⟨g₀,c,hg₀,hpred,h₀⟩ := sparse_predictor q z Y hv hm' A.κ
  let e := entry A Y hv c
  obtain ⟨g₁,B,f,hg₁,hB,h₁,ht,hf,hs⟩ :=
    Design.hashed_teaching univ e (informationWeight q z Y) q.prob
      (fun i _ => information_nonneg _ _ _ i) (fun i _ => q.nonneg i) m hm hsize M k hM hn
  let s : Scheme A Y z m M k :=
    ⟨hv, g₀, g₁, c, hpred, B, hB, f, hg₀, hg₁, hf, fun v => (hs v).2.2.2⟩
  have hinfo : ∑ i, informationWeight q z Y i = cond q z Y := info_sum _ _ _
  rw [hinfo] at h₁
  rw [q.total, mul_one] at ht
  have hc := s.conditional_cost q h₀ h₁ ht
  refine ⟨s, hc, ?_, fun Q h => ⟨s.old_preserved h, fun U _ _ _ extra =>
    s.return_inequality h U extra⟩⟩
  linarith only [hc, s.initial_recovery q]

end SampleCompression.Teaching.Encoding
end

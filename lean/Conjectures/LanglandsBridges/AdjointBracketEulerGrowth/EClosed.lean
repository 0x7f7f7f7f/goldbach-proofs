import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.ETransfer

noncomputable section
open scoped Classical
open ACG EIC
namespace ABEG.Passage

variable (δ : Direction)

private theorem comp_vanish (t : ℝ) (n : ℕ) {i j : Letter} (h : ¬ Std i j) :
    (compM δ t ^ (n+1)) i j = 0 := by
  induction n generalizing i with
  | zero => simp [compM,h]
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : Std i k
    · rw [ih (fun hkj => h (std_poset.trans hik hkj)),mul_zero]
    · simp [compM,hik]

theorem comp_diag (t : ℝ) (n : ℕ) (i : Letter) :
    (compM δ t ^ n) i i = (compM δ t i i)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · simp
    rw [pow_succ,pow_succ (compM δ t i i),Matrix.mul_apply,Finset.sum_eq_single_of_mem i
      (Finset.mem_univ i),ih]
    intro k _ hki
    by_cases h : Std k i
    · rw [comp_vanish δ t n (fun hi => hki (std_poset.antisymm h hi)),zero_mul]
    · simp [compM,h]

theorem comp_trace_bound (t : ℝ) (ht : ∀ j, tilt δ t (wtL j) ≤ 2) (n : ℕ) :
    |Matrix.trace (compM δ t ^ n)| ≤ 248 * 2^n := by
  rw [Matrix.trace]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Letter, (2 : ℝ) ^ n := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Matrix.diag_apply,comp_diag,abs_pow]
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [compM,Matrix.of_apply]
      split
      · rw [abs_neg, abs_of_pos (show 0 < tilt δ t (wtL i) from Real.exp_pos _)]
        exact ht i
      · norm_num
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,card_letter,nsmul_eq_mul]; norm_num

private theorem outside_vanish (t : ℝ) (n : ℕ) {i j x : Letter} (hx : x ∉ core)
    (hi : Std i x) (hj : Std x j) : (allM δ t ^ (n+1)) i j = 0 := by
  induction n generalizing i with
  | zero => simp [allM,std_poset.trans hi hj]
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases core_universal x hx k with h | h
    · simp [allM,std_poset.trans hi h]
    · rw [ih h,mul_zero]

private theorem outside_diag (t : ℝ) (n : ℕ) {i : Letter} (hi : i ∉ core) :
    (allM δ t ^ (n+1)) i i = 0 := by
  have hii := or_self_iff.mp (core_universal i hi i)
  exact outside_vanish δ t n hi hii hii

theorem allM_core (t : ℝ) (i j : ↥core) : allM δ t i.val j.val = Boost.tilted δ t i j := by
  simp only [allM,Boost.tilted,Boost.graph,Boost.y,matN,Matrix.of_apply,tilt]
  split <;> simp

private theorem core_power (t : ℝ) (n : ℕ) (i j : ↥core)
    (hc : ∀ x, x ∉ core → Std x i.val → Std j.val x → False) :
    (allM δ t ^ (n+1)) i.val j.val = (Boost.tilted δ t ^ (n+1)) i j := by
  induction n generalizing i with
  | zero => rw [pow_one,pow_one,allM_core]
  | succ n ih =>
    rw [pow_succ',pow_succ' (Boost.tilted δ t),Matrix.mul_apply,Matrix.mul_apply]
    let g (k : Letter) := allM δ t i.val k * (allM δ t ^ (n+1)) k j.val
    have hzero (k : Letter) (hk : k ∉ core) : g k = 0 := by
      by_cases hki : Std i.val k
      · simp [g,allM,hki]
      have hi := (core_universal k hk i.val).resolve_right hki
      have hj := (core_universal k hk j.val).resolve_right (hc k hk hi)
      have hkk := or_self_iff.mp (core_universal k hk k)
      unfold g
      rw [outside_vanish δ t n hk hkk hj,mul_zero]
    change (∑ k : Letter, g k) = _
    rw [← Finset.sum_subset (Finset.subset_univ core) (fun k _ hk => hzero k hk),
      core.sum_subtype (p := (· ∈ core)) (fun _ => Iff.rfl)]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold g
    rw [← allM_core]
    by_cases h : Std i.val k.val
    · simp [allM,h]
    rw [ih k]
    intro x hx hxk hjx
    have hxi := (core_universal x hx i.val).resolve_right (fun hix =>
      h (std_poset.trans hix hxk))
    exact hc x hx hxi hjx

theorem core_trace (t : ℝ) (n : ℕ) :
    Matrix.trace (allM δ t ^ (n+1)) = Matrix.trace (Boost.tilted δ t ^ (n+1)) := by
  simp only [Matrix.trace,Matrix.diag_apply]
  rw [← Finset.sum_subset (Finset.subset_univ core)
    (fun _ _ hi => outside_diag δ t n hi),core.sum_subtype (p := (· ∈ core)) (fun _ => Iff.rfl)]
  refine Finset.sum_congr rfl fun i _ => core_power δ t n i i ?_
  intro x hx hxi hix
  exact hx ((std_poset.antisymm hxi hix).symm ▸ i.property)

end ABEG.Passage

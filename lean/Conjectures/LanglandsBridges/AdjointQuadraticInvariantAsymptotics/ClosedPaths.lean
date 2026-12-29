import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.Transfer

noncomputable section
open scoped Classical
open ACG EIC
namespace AQ

private theorem comp_vanish (t : Ang) (n : ℕ) {i j : Letter} (h : ¬ Std i j) :
    (compM t ^ (n+1)) i j = 0 := by
  induction n generalizing i with
  | zero => simp [compM,h]
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : Std i k
    · rw [ih (fun hkj => h (std_poset.trans hik hkj)),mul_zero]
    · simp [compM,hik]

theorem comp_diag (t : Ang) (n : ℕ) (i : Letter) :
    (compM t ^ n) i i = (compM t i i)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · simp
    rw [pow_succ,pow_succ (compM t i i),Matrix.mul_apply,Finset.sum_eq_single_of_mem i
      (Finset.mem_univ i),ih]
    intro k _ hki
    by_cases h : Std k i
    · rw [comp_vanish t n (fun hi => hki (std_poset.antisymm h hi)),zero_mul]
    · simp [compM,h]

theorem comp_trace_bound (t : Ang) (n : ℕ) : ‖Matrix.trace (compM t ^ n)‖ ≤ 248 := by
  rw [Matrix.trace]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Letter, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Matrix.diag_apply,comp_diag,norm_pow]
      apply pow_le_one₀ (norm_nonneg _)
      rw [compM,Matrix.of_apply]
      split <;> simp [norm_psi]
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,card_letter,nsmul_eq_mul]; norm_num

private theorem outside_vanish (t : Ang) (n : ℕ) {i j x : Letter} (hx : x ∉ core)
    (hi : Std i x) (hj : Std x j) : (allM t ^ (n+1)) i j = 0 := by
  induction n generalizing i with
  | zero => simp [allM,std_poset.trans hi hj]
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases core_universal x hx k with h | h
    · simp [allM,std_poset.trans hi h]
    · rw [ih h,mul_zero]

private theorem outside_diag (t : Ang) (n : ℕ) {i : Letter} (hi : i ∉ core) :
    (allM t ^ (n+1)) i i = 0 := by
  have hii := or_self_iff.mp (core_universal i hi i)
  exact outside_vanish t n hi hii hii

theorem allM_core (t : Ang) (i j : ↥core) : allM t i.val j.val = twist t i j := by
  simp only [allM,twist,matN,Matrix.of_apply]
  split <;> simp

private theorem core_power (t : Ang) (n : ℕ) (i j : ↥core)
    (hc : ∀ x, x ∉ core → Std x i.val → Std j.val x → False) :
    (allM t ^ (n+1)) i.val j.val = (twist t ^ (n+1)) i j := by
  induction n generalizing i with
  | zero => rw [pow_one,pow_one,allM_core]
  | succ n ih =>
    rw [pow_succ',pow_succ' (twist t),Matrix.mul_apply,Matrix.mul_apply]
    let g (k : Letter) := allM t i.val k * (allM t ^ (n+1)) k j.val
    have hzero (k : Letter) (hk : k ∉ core) : g k = 0 := by
      by_cases hki : Std i.val k
      · simp [g,allM,hki]
      have hi := (core_universal k hk i.val).resolve_right hki
      have hj := (core_universal k hk j.val).resolve_right (hc k hk hi)
      have hkk := or_self_iff.mp (core_universal k hk k)
      unfold g
      rw [outside_vanish t n hk hkk hj,mul_zero]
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

theorem core_trace (t : Ang) (n : ℕ) :
    Matrix.trace (allM t ^ (n+1)) = Matrix.trace (twist t ^ (n+1)) := by
  simp only [Matrix.trace,Matrix.diag_apply]
  rw [← Finset.sum_subset (Finset.subset_univ core)
    (fun _ _ hi => outside_diag t n hi),core.sum_subtype (p := (· ∈ core)) (fun _ => Iff.rfl)]
  refine Finset.sum_congr rfl fun i _ => core_power t n i i ?_
  intro x hx hxi hix
  exact hx ((std_poset.antisymm hxi hix).symm ▸ i.property)

theorem character_trace_bound {K : Type} [Field K] [CharZero K] {f : V8 K →ₗ[K] Space K}
    (hf : Model K f) (t : Ang) {n : ℕ} (hn : 1 ≤ n) :
    ‖(n:ℂ) * character hf n t - Matrix.trace (twist t ^ n)‖ ≤ (n:ℝ)^2 * 16^n + 248 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have he := matrix_witt hf t k
  rw [core_trace] at he
  rw [← sub_add_cancel (Matrix.trace (twist t ^ (k+1))) (Matrix.trace (compM t ^ (k+1))),
    ← he, ← sub_sub]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (comp_trace_bound t (k+1)))
  rw [norm_sub_rev]
  exact witt_error hf t k

end AQ

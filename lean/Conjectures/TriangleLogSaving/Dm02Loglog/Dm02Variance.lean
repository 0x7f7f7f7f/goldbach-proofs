import Conjectures.TriangleLogSaving.Dm02Loglog.Dm02Gaussian

/-! 从互不相交的区间独立选点。不同观测坐标可以相关。 -/

open scoped Classical
open Finset
namespace DM02
noncomputable section

variable {J T I : Type*} [Fintype J] [Fintype T] [Fintype I]

/-- 只在选点位置不同的时候用独立性。 -/
private theorem cross_zero {j l : J} (h : l ≠ j) (a b : T → ℝ)
    (ha : ∑ t, a t = 0) :
    ∑ f : J → T, a (f j) * b (f l) = 0 := by
  classical
  rw [← (Equiv.piSplitAt j (fun _ => T)).symm.sum_comp
    (fun f => a (f j) * b (f l)), Fintype.sum_prod_type, sum_comm]
  apply sum_eq_zero
  intro f _
  simp [Equiv.piSplitAt_symm_apply, h]
  rw [← sum_mul, ha, zero_mul]

private theorem centered_zero (j : J) (a : T → ℝ) (ha : ∑ t, a t = 0) :
    ∑ f : J → T, a (f j) = 0 := by
  classical
  rw [← (Equiv.piSplitAt j (fun _ => T)).symm.sum_comp
    (fun f => a (f j)), Fintype.sum_prod_type, sum_comm]
  apply sum_eq_zero
  intro f _
  simp [Equiv.piSplitAt_symm_apply, ha]

theorem orthogonal_choices (a : J → T → ℝ) (ha : ∀ j, ∑ t, a j t = 0) :
    (∑ f : J → T, (∑ j, a j (f j))^2) =
      ∑ j, ∑ f : J → T, (a j (f j))^2 := by
  classical
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm, Fintype.sum_eq_single j]
  intro l hl
  exact cross_zero (Ne.symm hl) (a l) (a j) (ha l)

private theorem variance_le (j : J) (a : T → ℝ) (c : ℝ) (ha : ∑ t, (a t - c) = 0) :
    (∑ f : J → T, (a (f j) - c)^2) ≤ ∑ f : J → T, a (f j)^2 := by
  classical
  have hz := centered_zero j (fun t => a t - c) ha
  calc
    _ ≤ ∑ f : J → T, (a (f j)^2 - 2*c*(a (f j)-c)) := by
      exact sum_le_sum fun _ _ => by nlinarith [sq_nonneg c]
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, hz, mul_zero, sub_zero]

def centre (a : J → T → I → ℕ) (j : J) (i : I) : ℝ :=
  (∑ t, (a j t i : ℝ)) / Fintype.card T

theorem choice_variance [Nonempty T] (a : J → T → I → ℕ)
    {D : ℝ} (ha : ∀ j t, (∑ i, (a j t i : ℝ)^2) ≤ D) :
    (∑ f : J → T, cost (fun i => ∑ j, centre a j i) (fun i => ∑ j, a j (f j) i)) ≤
      Fintype.card (J → T) * (Fintype.card J : ℝ) * D := by
  classical
  let b (j : J) (t : T) (i : I) : ℝ := a j t i - centre a j i
  have hb (j : J) (i : I) : ∑ t, b j t i = 0 := by
    have hn : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
    unfold b centre
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn, sub_self]
  simp only [cost, Nat.cast_sum, ← sum_sub_distrib]
  rw [sum_comm]
  calc
    _ = ∑ i, ∑ j, ∑ f : J → T, (b j (f j) i)^2 :=
      sum_congr rfl fun i _ => orthogonal_choices (fun j t => b j t i) (fun j => hb j i)
    _ ≤ ∑ i, ∑ j, ∑ f : J → T, (a j (f j) i : ℝ)^2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      exact variance_le j (fun t => a j t i) (centre a j i) (hb j i)
    _ ≤ ∑ _j : J, ∑ _f : J → T, D := by
      rw [sum_comm]
      refine sum_le_sum fun j _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun f _ => ha j (f j)
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring

/-- 有限表上通用的碰撞判据。每个可选项可以贡献任意非负整数向量。 -/
theorem exists_collision [Nonempty T] (a : J → T → I → ℕ)
    {D : ℝ} (hd : 1 ≤ D) (ha : ∀ j t, (∑ i, (a j t i : ℝ)^2) ≤ D)
    (hsize : Real.exp (Fintype.card J) * (12*Real.sqrt D)^Fintype.card I <
      (Fintype.card T : ℝ)^Fintype.card J) :
    ∃ f g : J → T, f ≠ g ∧ ∀ i, (∑ j, a j (f j) i) = ∑ j, a j (g j) i := by
  classical
  let p (f : J → T) (i : I) := ∑ j, a j (f j) i
  let n := (∑ f : J → T, ∑ i, p f i) + 1
  have hn (f : J → T) (i : I) : p f i < n := by
    apply Nat.lt_succ_of_le
    exact (single_le_sum (f := p f) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (single_le_sum (f := fun g => ∑ i, p g i) (fun _ _ => Nat.zero_le _) (mem_univ f))
  by_contra! h
  have hinj : Function.Injective p := by
    intro f g he
    by_contra hne
    obtain ⟨i, hi⟩ := h f g hne
    exact hi (congrFun he i)
  have ht := gaussian_capacity hd p _ _ n hn (choice_variance a ha) hinj
  rw [Fintype.card_fun, Nat.cast_pow] at ht
  exact hsize.not_ge ht

end
end DM02

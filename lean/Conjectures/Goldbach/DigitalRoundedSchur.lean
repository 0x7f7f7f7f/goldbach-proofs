import Mathlib
open Finset
namespace DigitalPivots
noncomputable section

private def E (k n : ℕ) (x : ℕ → ℝ) : ℝ := ∑ i ∈ Ico k n, x i ^ 2

private def Q (k n : ℕ) (A : ℕ → ℕ → ℤ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Ico k n, ∑ j ∈ Ico k n, (A i j : ℝ) * x i * x j

private def Pos (k n : ℕ) (A : ℕ → ℕ → ℤ) (b : ℝ) : Prop :=
  ∀ x : ℕ → ℝ, 0 < E k n x → b * E k n x < Q k n A x

private def cost (k n : ℕ) : ℝ := (↑(n-k) : ℝ) * (↑(n-k) - 1 : ℝ)

private def nextStep (k n : ℕ) (A B : ℕ → ℕ → ℤ) : Prop :=
  0 < A k k ∧ ∀ i ∈ Ico (k+1) n, ∀ j ∈ Ico (k+1) n,
    B i j = A i j - A i k * A j k / A k k - if i = j then (↑(n-(k+1)) : ℤ) else 0

private def cross (k n : ℕ) (A : ℕ → ℕ → ℤ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Ico (k+1) n, (A i k : ℝ) * x i

private def comp (k n : ℕ) (A : ℕ → ℕ → ℤ) (x : ℕ → ℝ) : ℝ :=
  Q (k+1) n A x - (cross k n A x)^2 / (A k k : ℝ)

private def rem (z p : ℤ) : ℝ := (z : ℝ) / p - (↑(z / p) : ℝ)

private theorem rem_le (z p : ℤ) (hp : 0 < p) : |rem z p| ≤ 1 := by
  have h : (0:ℝ) < p := by exact_mod_cast hp
  have h₁ : (↑(z / p) : ℝ) * p ≤ z := by exact_mod_cast Int.ediv_mul_le z hp.ne'
  have h₂ : (z:ℝ) < (↑(z / p) + 1 : ℝ) * p := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self z hp
  have hl := (le_div_iff₀ h).mpr h₁
  have hu := (div_lt_iff₀ h).mpr h₂
  unfold rem
  rw [abs_le]
  constructor <;> linarith

/-- 逐项取整的二次型误差不超过尾块阶数乘平方和。 -/
private theorem round_abs (s : Finset ℕ) (x : ℕ → ℝ) (e : ℕ → ℕ → ℝ)
    (h : ∀ i j, |e i j| ≤ 1) :
    |∑ i ∈ s, ∑ j ∈ s, e i j*x i*x j| ≤ (s.card : ℝ)*∑ i ∈ s, (x i)^2 := by
  calc
    _ ≤ ∑ i ∈ s, |∑ j ∈ s, e i j*x i*x j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ((x i)^2/2+(x j)^2/2) := by
      refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans ?_
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_mul, mul_assoc]
      have hl := mul_le_mul_of_nonneg_right (h i j)
        (mul_nonneg (abs_nonneg (x i)) (abs_nonneg (x j)))
      rw [one_mul] at hl
      exact hl.trans (by nlinarith [sq_nonneg (|x i|-|x j|), sq_abs (x i), sq_abs (x j)])
    _ = _ := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_div]
      ring

variable {k n : ℕ} {A B : ℕ → ℕ → ℤ}

private theorem interval (hk : k < n) :
    Ico k n = insert k (Ico (k+1) n) := by
  ext i
  simp only [mem_Ico, mem_insert]
  omega

private theorem energy (hk : k < n) (x : ℕ → ℝ) :
    E k n x = x k ^ 2 + E (k+1) n x := by
  unfold E
  rw [interval hk, sum_insert (by simp)]

private theorem decompose (hk : k < n) (sym : ∀ i ∈ Ico k n, ∀ j ∈ Ico k n, A i j = A j i)
    (hp : 0 < A k k) (x : ℕ → ℝ) :
    Q k n A x = A k k * (x k + cross k n A x / (A k k : ℝ)) ^ 2 + comp k n A x := by
  have h0 : (0:ℝ) < A k k := by exact_mod_cast hp
  have zero : k ∉ Ico (k+1) n := by simp
  have eq : (∑ j ∈ Ico (k+1) n, (A k j : ℝ)*x k*x j) = x k * cross k n A x := by
    unfold cross
    rw [mul_sum]
    refine sum_congr rfl (fun j hj => ?_)
    rw [sym k (mem_Ico.mpr ⟨le_rfl,hk⟩) j (mem_Ico.mpr (by
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
      exact ⟨by omega,h₂⟩))]
    ring
  unfold comp Q
  rw [interval hk, sum_insert zero, sum_insert zero, eq]
  simp only [sum_insert zero, sum_add_distrib]
  rw [← sum_mul]
  unfold cross
  field_simp
  ring

private theorem compare (h : nextStep k n A B) (x : ℕ → ℝ) :
    comp k n A x - 2 * (↑(n-(k+1)) : ℝ) * E (k+1) n x ≤ Q (k+1) n B x ∧
    Q (k+1) n B x ≤ comp k n A x := by
  let s := Ico (k+1) n
  let m : ℝ := ↑(n-(k+1))
  let f := fun i j => rem (A i k * A j k) (A k k)
  have bound := round_abs s x f (fun i j => rem_le _ _ h.1)
  rw [show (s.card : ℝ) = m by simp [s,m], abs_le] at bound
  have eq : Q (k+1) n B x =
      comp k n A x + (∑ i ∈ s, ∑ j ∈ s, f i j * x i * x j) - m * E (k+1) n x := by
    have diag : m * E (k+1) n x =
        ∑ i ∈ s, ∑ j ∈ s, if i = j then m * x i ^ 2 else 0 := by
      unfold E
      rw [mul_sum]
      refine sum_congr rfl (fun i hi => ?_)
      rw [sum_ite_eq, ite_eq_left hi]
    rw [diag]
    unfold comp Q cross
    rw [sq, sum_mul, sum_div]
    simp only [mul_sum, sum_div]
    simp only [s] at *
    rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [h.2 i hi j hj]
    dsimp [f,rem,m]
    split <;> push_cast
    · subst j; ring
    · ring
  rw [eq]
  change -(m * E (k+1) n x) ≤ _ ∧ _ ≤ m * E (k+1) n x at bound
  change comp k n A x - 2*m*E (k+1) n x ≤ _ ∧ _
  constructor <;> linarith only [bound.1,bound.2]

/-- 从尾块的正定性返回上一主块，最后一个主元也包括在内。 -/
private theorem back (hk : k < n) (sy : ∀ i ∈ Ico k n, ∀ j ∈ Ico k n, A i j = A j i)
    (h : nextStep k n A B) (hb : Pos (k+1) n B 0) : Pos k n A 0 := by
  intro x hx
  rw [zero_mul, decompose hk sy h.1]
  have hp : (0:ℝ) < A k k := by exact_mod_cast h.1
  by_cases ht : 0 < E (k+1) n x
  · have b := hb x ht
    rw [zero_mul] at b
    exact add_pos_of_nonneg_of_pos (mul_nonneg hp.le (sq_nonneg _))
      (lt_of_lt_of_le b (compare h x).2)
  · have hz : ∀ i ∈ Ico (k+1) n, x i = 0 := by
      intro i hi
      have hh : x i ^ 2 ≤ E (k+1) n x := single_le_sum (fun _ _ => sq_nonneg _) hi
      nlinarith
    have he : cross k n A x = 0 :=
      sum_eq_zero fun i hi => by rw [hz i hi, mul_zero]
    have hf : Q (k+1) n A x = 0 :=
      sum_eq_zero fun i hi => sum_eq_zero fun _ _ => by rw [hz i hi, mul_zero, zero_mul]
    rw [energy hk] at hx
    have hq : 0 < x k ^ 2 := by linarith
    simp only [comp, he, hf, zero_div, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero]
    exact mul_pos hp hq

/-- 选使平方项消失的首坐标，向尾块传递剩余正定余量。 -/
private theorem forward (hk : k < n)
    (sy : ∀ i ∈ Ico k n, ∀ j ∈ Ico k n, A i j = A j i)
    (h : nextStep k n A B) (ha : Pos k n A (cost k n)) : Pos (k+1) n B (cost (k+1) n) := by
  intro x hx
  let y : ℕ → ℝ := fun i => if i = k then -(cross k n A x / (A k k : ℝ)) else x i
  have hy (i) (hi : i ∈ Ico (k+1) n) : y i = x i := by
    have hk' := (mem_Ico.mp hi).1
    simp [y, show i ≠ k by omega]
  have he : E (k+1) n y = E (k+1) n x := sum_congr rfl fun i hi => by rw [hy i hi]
  have he' : E (k+1) n x ≤ E k n y := by
    rw [energy hk, he]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hc : cross k n A y = cross k n A x :=
    sum_congr rfl fun i hi => by rw [hy i hi]
  have hq : Q (k+1) n A y = Q (k+1) n A x :=
    sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [hy i hi, hy j hj]
  have hcost : cost k n = cost (k+1) n + 2 * (↑(n-(k+1)) : ℝ) := by
    unfold cost
    rw [show n-k = n-(k+1)+1 by omega]
    push_cast
    ring
  have hc0 : 0 ≤ cost k n :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast show 1 ≤ n-k by omega))
  have hz := lt_of_le_of_lt (mul_le_mul_of_nonneg_left he' hc0) (ha y (lt_of_lt_of_le hx he'))
  rw [decompose hk sy h.1, hc, show y k = -(cross k n A x / (A k k : ℝ)) by simp [y],
      neg_add_cancel, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, hcost,
      show comp k n A y = comp k n A x by unfold comp; rw [hc,hq]] at hz
  linarith only [hz, (compare h x).1]

private theorem chain (n r : ℕ) (T : ℕ → ℕ → ℕ → ℤ)
    (hn : r ≤ n) (sy : ∀ i < n, ∀ j < n, T 0 i j = T 0 j i)
    (h : ∀ k < r, nextStep k n (T k) (T (k+1))) :
    (∀ i ∈ Ico r n, ∀ j ∈ Ico r n, T r i j = T r j i) ∧
    (Pos r n (T r) 0 → Pos 0 n (T 0) 0) ∧
    (Pos 0 n (T 0) (cost 0 n) → Pos r n (T r) (cost r n)) := by
  induction r with
  | zero => exact ⟨fun i hi j hj => sy i (mem_Ico.mp hi).2 j (mem_Ico.mp hj).2, id, id⟩
  | succ r ih =>
    have hh := h r (by omega)
    obtain ⟨hs,hb,hf⟩ := ih (by omega) (fun k hk => h k (by omega))
    refine ⟨?_,fun hp => hb (back hn hs hh hp), fun hp => forward hn hs hh (hf hp)⟩
    intro i hi j hj
    have sub : Ico (r+1) n ⊆ Ico r n := by
      intro u hu
      simp only [mem_Ico] at hu ⊢
      omega
    rw [hh.2 i hi j hj, hh.2 j hj i hi, hs i (sub hi) j (sub hj),
        mul_comm (T r i r)]
    simp only [eq_comm (a := i) (b := j)]

end
end DigitalPivots
open DigitalPivots

theorem Conjectures.Goldbach.DigitalRoundedSchur :
  (by
  classical
  exact ∀ (n r : ℕ) (T : ℕ → ℕ → ℕ → ℤ), r ≤ n →
    (∀ i < n, ∀ j < n, T 0 i j = T 0 j i) →
    (∀ k < r, 0 < T k k k ∧
      ∀ i ∈ Finset.Ico (k+1) n, ∀ j ∈ Finset.Ico (k+1) n,
        T (k+1) i j = T k i j - (T k i k * T k j k) / T k k k -
          (if i = j then (↑(n-(k+1)) : ℤ) else 0)) →
    let positive := fun (k : ℕ) (b : ℝ) =>
      ∀ x : ℕ → ℝ, 0 < ∑ i ∈ Finset.Ico k n, x i ^ 2 →
        b * (∑ i ∈ Finset.Ico k n, x i ^ 2) <
          ∑ i ∈ Finset.Ico k n, ∑ j ∈ Finset.Ico k n, (T k i j : ℝ) * x i * x j
    (positive r 0 → positive 0 0) ∧
    (positive 0 ((n : ℝ) * (n - 1 : ℝ)) → positive r 0)) := by
  intro n r T hn sy h pos
  obtain ⟨_,hb,hf⟩ := chain n r T hn sy h
  refine ⟨hb, fun hp => ?_⟩
  have h₁ : Pos 0 n (T 0) (cost 0 n) := by
    simpa only [cost,Nat.sub_zero] using (show Pos 0 n (T 0) ((n:ℝ)*(n-1:ℝ)) from hp)
  intro x hx
  have h₂ : 0 ≤ cost r n := by
    by_cases he : n-r = 0
    · simp [cost,he]
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast show 1 ≤ n-r by omega))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h₂ hx.le) (hf h₁ x hx)

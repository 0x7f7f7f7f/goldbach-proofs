import Conjectures.Collatz.InverseUniformGrowth.G051
section
 



noncomputable section

namespace Ternary.Critical

open Filter Finset
open scoped Topology


 
theorem discount_unique {f g : Weight} {A B : ℝ} (hf : Between 0 A f) (hg : Between 0 B g)
    (he : ∀ t : Target, f t - g t = q*(f (double t) - g (double t))) : f = g := by
  funext t
  have hrec (n : ℕ) :
      f t - g t = q^n * (f (double^[n] t) - g (double^[n] t)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ,mul_assoc,← he,← ih]
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one q_pos.le q_lt
  have hl := ht.mul_const (-B)
  have hu := ht.mul_const A
  rw [zero_mul] at hl hu
  have hh : Tendsto (fun _ : ℕ => f t - g t) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu ?_ ?_
    · intro n
      change q^n * -B ≤ f t - g t
      rw [hrec n]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg q_pos.le _)
      linarith only [(hf (double^[n] t)).1, (hg (double^[n] t)).2]
    · intro n
      change f t - g t ≤ q^n * A
      rw [hrec n]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg q_pos.le _)
      linarith only [(hf (double^[n] t)).2, (hg (double^[n] t)).1]
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hh)


 
def child (n : ℕ) (t : Target) (i : ℤ) : Target :=
  ⟨t.val + i*3^(n+1), by
    have h : (3:ℤ) ∣ i*3^(n+1) := dvd_mul_of_dvd_right
      (dvd_pow_self _ (Nat.succ_ne_zero n)) i
    exact fun ht => t.property ((dvd_add_left h).mp ht)⟩

@[simp] theorem child_val (n : ℕ) (t : Target) (i : ℤ) :
    (child n t i).val = t.val + i*3^(n+1) := rfl

theorem child_zero (n : ℕ) (t : Target) : child n t 0 = t := by
  apply Subtype.ext
  simp

theorem double_child (n : ℕ) (t : Target) (i : ℤ) :
    double (child n t i) = child n (double t) (2*i) := by
  apply Subtype.ext
  simp only [double,child_val]
  ring

theorem child_cycle {n : ℕ} {f : Weight} (hf : AtDepth (n+2) f)
    (t : Target) (i : ℤ) : f (child n t (i+3)) = f (child n t i) := by
  apply hf
  rw [Int.modEq_iff_dvd,child_val,child_val]
  refine ⟨-1,?_⟩
  rw [pow_succ' (3:ℤ) (n+1)]
  ring

def childSum (n : ℕ) (f : Weight) (t : Target) : ℝ :=
  f t + f (child n t 1) + f (child n t 2)

theorem childSum_between {f : Weight} {b : ℝ} (hf : Between 0 b f) (n : ℕ) :
    Between 0 (3*b) (childSum n f) := by
  intro t
  have h0 := hf t
  have h1 := hf (child n t 1)
  have h2 := hf (child n t 2)
  unfold childSum
  constructor <;> linarith

theorem childSum_D {n : ℕ} {f : Weight} (hf : AtDepth (n+2) f) (t : Target) :
    childSum n (D f) t = childSum n f (double t) := by
  have he := child_cycle hf (double t) 1
  simp only [childSum,D,double_child,mul_one]
  norm_num at he ⊢
  rw [he]
  ring



 
theorem child_jump (n : ℕ) (t : Target) (i : ℤ) (f : Weight) :
    V f (child (n+1) t i) =
    if ht : t.val % 9 = 2 ∨ t.val % 9 = 8 then
      f (child n ⟨(2*t.val-1)/3,by omega⟩ (2*i)) else 0 := by
  have hm : (child (n+1) t i).val % 9 = t.val % 9 := by
    rw [child_val, pow_succ, pow_succ]
    rw [show i*(3^n*3*3) = (i*3^n)*9 by ring]
    exact Int.add_mul_emod_self_right _ _ _
  unfold V jump
  split
  next ht =>
    split
    next =>
      congr 1
      apply Subtype.ext
      simp only [child_val]
      rw [show 2*(t.val+i*3^(n+1+1))-1 =
          (2*t.val-1)+ (2*i*3^(n+1))*3 by rw [pow_succ (3:ℤ) (n+1)]; ring,
        Int.add_mul_ediv_right _ _ (by decide : (3:ℤ) ≠ 0)]
    next h => exact False.elim (h (by rwa [hm] at ht))
  next ht =>
    split
    next h => exact False.elim (ht (by rwa [hm]))
    next => rfl

theorem childSum_V {n : ℕ} {f : Weight} (hf : AtDepth (n+2) f) (t : Target) :
    childSum (n+1) (V f) t = V (childSum n f) t := by
  rw [childSum, child_jump, child_jump]
  by_cases h : t.val % 9 = 2 ∨ t.val % 9 = 8
  · let v : Target := ⟨(2*t.val-1)/3,by omega⟩
    have he := child_cycle hf v 1
    norm_num at he
    simp only [V,jump,h,↓reduceDIte,mul_one,childSum]
    change f v + f (child n v 2) + f (child n v 4) =
      f v + f (child n v 1) + f (child n v 2)
    rw [he]
    ring
  · simp [V,jump,h]


 
theorem childSum_recurrence (n : ℕ) (t : Target) :
    childSum n (W (n+1)) t =
      q*childSum n (W (n+1)) (double t) + q*childSum n (V (W n)) t := by
  rw [← childSum_D (W_periodic (n+1))]
  simp only [childSum, W_recurrence]
  ring


 
theorem V_seed (t : Target) :
    V (W 0) t = if t.val % 9 = 2 then 6/7 else if t.val % 9 = 8 then 8/7 else 0 := by
  unfold V jump
  by_cases h2 : t.val % 9 = 2
  · have h : (2*t.val-1)/3 % 3 = 1 := by omega
    simp [h2,W_zero,h]
  by_cases h8 : t.val % 9 = 8
  · have h : (2*t.val-1)/3 % 3 ≠ 1 := by omega
    simp [h8,W_zero,h]
  · simp [h2,h8]

theorem seed_recurrence (t : Target) :
    3 * W 0 t = q*(3 * W 0 (double t)) + q*childSum 0 (V (W 0)) t := by
  have h3 : t.val % 3 = t.val % 9 % 3 :=
    (Int.emod_emod_of_dvd _ (by decide : (3:ℤ) ∣ 9)).symm
  have hd : (2*t.val) % 3 = (2*(t.val % 9)) % 3 :=
    (Int.ModEq.mul_left 2 (show t.val ≡ t.val % 9 [ZMOD 3] from h3)).eq
  have ht := t.property
  have hres : t.val % 9 = 1 ∨ t.val % 9 = 2 ∨ t.val % 9 = 4 ∨
      t.val % 9 = 5 ∨ t.val % 9 = 7 ∨ t.val % 9 = 8 := by omega
  have he (x : ℤ) : (t.val+x) % 9 = (t.val % 9+x) % 9 :=
    (Int.emod_add_emod _ _ _).symm
  simp only [childSum,V_seed,W_zero,child_val,double,h3,hd,he,q]
  rcases hres with h|h|h|h|h|h <;> norm_num [h]

private theorem childSum_unique (n : ℕ)
    (h : ∀ t, 3 * W n t = q*(3*W n (double t)) + q*childSum n (V (W n)) t) :
    childSum n (W (n+1)) = fun t => 3*W n t := by
  have hb : Between 0 (3*(3^n*(8/7))) (fun t => 3 * W n t) := by
    intro t
    have ht := W_nonneg n t
    constructor <;> linarith
  apply discount_unique (childSum_between (W_nonneg (n+1)) n) hb
  intro t
  linarith only [h t,childSum_recurrence n t]


 
theorem W_three_children (n : ℕ) :
    childSum n (W (n+1)) = fun t => 3 * W n t := by
  induction n with
  | zero => exact childSum_unique 0 seed_recurrence
  | succ n ih =>
    apply childSum_unique
    intro t
    rw [childSum_V (W_periodic (n+1)),ih]
    have he : V (fun s => 3 * W n s) t = 3 * V (W n) t := by
      unfold V jump
      split <;> simp
    rw [he]
    have hr := W_recurrence n t
    rw [D] at hr
    linarith only [hr]

theorem W_child_sum (n : ℕ) (t : Target) :
    (∑ i ∈ range 3, W (n+1) (child n t i)) = 3 * W n t := by
  have he := congrFun (W_three_children n) t
  simpa only [sum_range_succ,sum_range_zero,zero_add,Nat.cast_zero,Nat.cast_one,
    Nat.cast_ofNat,child_zero,childSum] using he

theorem W_child_average (n : ℕ) (t : Target) :
    (∑ i ∈ range 3, W (n+1) (child n t i)) / 3 = W n t := by
  rw [W_child_sum]
  ring

end Ternary.Critical
end
end

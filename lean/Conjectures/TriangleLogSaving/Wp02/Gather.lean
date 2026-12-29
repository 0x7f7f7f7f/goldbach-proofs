import Conjectures.TriangleLogSaving.Wp02.Slice

noncomputable section
namespace WLo
open Real Finset
open scoped Classical

private lemma window {X : ℝ} (hx : 16 ≤ X) :
    let k := ⌊logb 2 X⌋₊
    Y k ≤ X ∧ X ≤ Y (k+1) := by
  have hp : 0 < X := by linarith
  have h : 0 ≤ logb 2 X := logb_nonneg (by norm_num) (by linarith)
  dsimp only
  have ha := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (Nat.floor_le h)
  have hb := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (Nat.lt_floor_add_one (logb 2 X)).le
  rw [rpow_natCast, rpow_logb (by norm_num) (by norm_num) hp] at ha
  rw [rpow_logb (by norm_num) (by norm_num) hp, ← Nat.cast_add_one, rpow_natCast] at hb
  exact ⟨ha,hb⟩

private lemma j_le {X : ℝ} {j : ℕ} (hj : j ∈ J X) : j ≤ ⌊logb 2 X⌋₊ :=
  Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)

private lemma decay (i : ℕ) : 1 / Y i ≤ (3/4:ℝ)^i := by
  rw [Y, one_div, ← inv_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

private lemma low {X : ℝ} {k m j : ℕ} (hk : Y k ≤ X) (hj : j ≤ k) (hm : m ≤ k) :
    weight X m * (Y m^2 * Y (j-m)) ≤ 4 * (3/4:ℝ)^(k-m) := by
  have hp := ypos m
  have hd := ypos (k-m)
  have hk' : Y k = Y m * Y (k-m) := by
    unfold Y
    rw [← pow_add, Nat.add_sub_of_le hm]
  have hu : Y (j-m) ≤ Y (k-m) :=
    pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.sub_le_sub_right hj _)
  calc
    _ ≤ 4 / (Y k)^2 * (Y m^2 * Y (k-m)) := by
      have := ypos k
      exact mul_le_mul ((min_le_left _ _).trans (by gcongr))
        (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
        (mul_nonneg (sq_nonneg _) (ypos _).le) (by positivity)
    _ = 4 * (1 / Y (k-m)) := by rw [hk']; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (decay _) (by norm_num)

private lemma high {X : ℝ} {k m j : ℕ} (hx : 0 < X) (hk : X ≤ Y (k+1))
    (hj : j ≤ k) (hm : k ≤ m) :
    weight X m * (Y m^2 * Y (j-m)) ≤ 4 * (3/4:ℝ)^(m-k) := by
  have hp := ypos k
  have hd := ypos (m-k)
  have hm' : Y m = Y k * Y (m-k) := by
    unfold Y
    rw [← pow_add, Nat.add_sub_of_le hm]
  have hz : Y (j-m) = 1 := by rw [Nat.sub_eq_zero_of_le (hj.trans hm), Y, pow_zero]
  rw [hz,mul_one]
  calc
    _ ≤ (Y (k+1)^2 / Y m^4) * Y m^2 := by
      exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (by gcongr)) (sq_nonneg _)
    _ = 4 * ((1 / Y (m-k)) / Y (m-k)) := by
      rw [hm', show Y (k+1) = Y k * 2 by simp [Y,pow_succ]]
      field_simp
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((div_le_self (by positivity) (ypos1 _)).trans (decay _)) (by norm_num)

theorem closeScale {X : ℝ} (hx : 16 ≤ X) (m i : ℕ)
    (hm : m = ⌊Real.logb 2 X⌋₊-i ∨ m = ⌊Real.logb 2 X⌋₊+i) :
    |Real.log (Y (m+4)) - Real.log X| ≤ (i:ℝ)+5 ∧
      (∀ j ∈ J X, j ≤ m+i) := by
  let k := ⌊logb 2 X⌋₊
  have hkm : k ≤ m+i := by unfold k; omega
  have hmk : m ≤ k+i := by unfold k; omega
  refine ⟨?_,fun j hj => (j_le hj).trans hkm⟩
  obtain ⟨hl,hu⟩ := window hx
  have hb : log (Y k) ≤ log X := log_le_log (ypos k) hl
  have hc : log X ≤ log (Y (k+1)) := log_le_log (by linarith) hu
  have ha : (k:ℝ) ≤ m+i := by exact_mod_cast hkm
  have hd : (m:ℝ) ≤ k+i := by exact_mod_cast hmk
  rw [Y,log_pow] at hb hc ⊢
  push_cast at hc ⊢
  have ht : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hv : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_right ha ht, mul_le_mul_of_nonneg_right hd ht,
    mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) i)]

private lemma reindex {s t : Finset ℕ} (u v : ℕ → ℝ) (g : ℕ → ℕ)
    (hv : ∀ i, 0 ≤ v i) (hg : Set.InjOn g s) (ht : ∀ m ∈ s, g m ∈ t)
    (h : ∀ m ∈ s, u m ≤ v (g m)) :
    ∑ m ∈ s, u m ≤ ∑ i ∈ t, v i := by
  refine (sum_le_sum h).trans ?_
  rw [← sum_image hg]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr ht) (fun i _ _ => hv i)

theorem gather {X : ℝ} (hx : 16 ≤ X) (M : ℕ) (f : ℕ → ℝ)
    (hf : ∀ m, 0 ≤ f m) (j : ℕ) (hj : j ∈ J X) :
    let k := ⌊Real.logb 2 X⌋₊
    (∑ m ∈ Finset.range M, weight X m * (Y m ^ 2 * Y (j-m) * f m)) ≤
      4 * ∑ i ∈ Finset.range (k+M+1), (3/4:ℝ)^i * (f (k-i) + f (k+i)) := by
  intro k
  obtain ⟨hl,hu⟩ := window hx
  have hjk : j ≤ k := j_le hj
  simp only [mul_add, sum_add_distrib, mul_sum]
  rw [← sum_filter_add_sum_filter_not (range M) (fun m => m ≤ k)]
  apply add_le_add
  · apply reindex _ _ (fun m => k-m)
    · intro i
      have := hf (k-i)
      positivity
    · intro x hx y hy he
      simp only [mem_coe,mem_filter] at hx hy
      dsimp only at he
      omega
    · intro m _
      rw [mem_range]
      omega
    · intro m hm
      have hmk := (mem_filter.mp hm).2
      rw [Nat.sub_sub_self hmk, ← mul_assoc, ← mul_assoc (4:ℝ)]
      exact mul_le_mul_of_nonneg_right (low hl hjk hmk) (hf _)
  · apply reindex _ _ (fun m => m-k)
    · intro i
      have := hf (k+i)
      positivity
    · intro x hx y hy he
      simp only [mem_coe,mem_filter] at hx hy
      dsimp only at he
      omega
    · intro m hm
      have := mem_range.mp (mem_filter.mp hm).1
      rw [mem_range]
      omega
    · intro m hm
      have hkm := (lt_of_not_ge (mem_filter.mp hm).2).le
      rw [Nat.add_sub_of_le hkm, ← mul_assoc, ← mul_assoc (4:ℝ)]
      exact mul_le_mul_of_nonneg_right (high (by linarith) hu hjk hkm) (hf _)

end WLo

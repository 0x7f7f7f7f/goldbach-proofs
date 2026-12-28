import Conjectures.TriangleLogSaving.Bv03.Base
import Conjectures.TriangleLogSaving.Bv01

-- The progression estimate is BV01 by itskashira.
open Finset
noncomputable section
namespace BG3

private theorem by_class {d M : ℕ} (hd : 0 < d) (g : ℕ → ℂ) (f : Fin d → ℂ) :
    avg d M (fun n => g n * f (cls hd n)) =
      (∑ i : Fin d, ((∑ j ∈ range M, g (d*j + (i.val+1))) / (M:ℂ)) * f i) / d := by
  have eq : (∑ i : Fin d, ∑ j ∈ range M, g (d*j + (i.val+1)) * f i) =
      ∑ n ∈ Icc 1 (d*M), g n * f (cls hd n) := by
    rw [← sum_product']
    refine sum_bij' (fun p _ => d*p.2 + (p.1.val+1))
      (fun n _ => (cls hd n, (n-1)/d)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨i,j⟩ hp
      obtain ⟨_,hj⟩ := mem_product.mp hp
      have h := Nat.mul_le_mul_left d (mem_range.mp hj : j+1 ≤ M)
      rw [Nat.mul_succ] at h
      simp only [mem_Icc]
      omega
    · intro n hn
      refine mem_product.mpr ⟨mem_univ _, mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr ?_)⟩
      rw [Nat.mul_comm M]
      simp only [mem_Icc] at hn
      omega
    · rintro ⟨i,j⟩ _
      apply Prod.ext
      · apply Fin.ext
        simp [cls, ← Nat.add_assoc, Nat.mod_eq_of_lt i.isLt]
      · simp [← Nat.add_assoc, Nat.mul_add_div hd, Nat.div_eq_of_lt i.isLt]
    · intro n hn
      change d*((n-1)/d) + ((n-1) % d+1) = n
      rw [← Nat.add_assoc, Nat.div_add_mod, Nat.sub_add_cancel (mem_Icc.mp hn).1]
    · rintro ⟨i,j⟩ _
      have hi : cls hd (d*j+(i.val+1)) = i := by
        apply Fin.ext
        simp [cls, ← Nat.add_assoc, Nat.mod_eq_of_lt i.isLt]
      simp only [hi]
  unfold avg
  rw [← eq, mul_comm (d:ℂ), ← div_div, sum_div]
  simp only [← sum_mul, div_mul_eq_mul_div]

theorem periodic {d : ℕ} (hd : 0 < d) {M : ℕ} (hM : 1 ≤ M)
    (f : Fin d → ℂ) :
    avg d M (fun n => f (cls hd n)) = (∑ h, f h) / d := by
  have hm : (M:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simpa [hm] using by_class (M := M) hd (fun _ => 1) f

private theorem compare_rate {d M : ℕ} (hd : 0 < d) (hM : 1 ≤ M)
    (v δ u : ℝ) (hδ : 0 < δ) (hgap : δ ≤ |u-v|) :
    ((d:ℝ)^3 * |u-v| / M)^((1:ℝ)/4) + 1 / ((d:ℝ)*M*Real.sqrt |u-v|) ≤
      (d:ℝ)^3 * loss v u * rate M v δ := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hm : (0:ℝ) < M := by exact_mod_cast (show 0 < M from hM)
  have ht : 0 < T v := by unfold T; positivity
  have hw : |u-v| ≤ loss v u * T v := by
    rw [loss, add_mul, div_mul_cancel₀ _ ht.ne', one_mul]
    unfold T
    linarith [abs_sub u v]
  have hB : 1 ≤ (d:ℝ)^3 * loss v u :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1) (one_loss v u)
  rw [rate, mul_add]
  apply add_le_add
  · calc
      _ ≤ ((d:ℝ)^3 * loss v u * (T v / M))^((1:ℝ)/4) := by
        apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
        rw [← mul_div_assoc, mul_assoc]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity)) hm.le
      _ ≤ _ := by
        rw [Real.mul_rpow (by linarith) (by positivity)]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hB (by norm_num))
          (by positivity)
  · refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hB)
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul (le_mul_of_one_le_left hm.le hd1) (Real.sqrt_le_sqrt hgap)
      (by positivity) (by positivity)

theorem kernel {d : ℕ} (hd : 0 < d) :
    ∃ K : ℝ, 0 < K ∧ ∀ {M : ℕ}, 1 ≤ M → ∀ (v δ u : ℝ), 0 < δ → δ ≤ |u-v| →
    ∀ f : Fin d → ℂ, (∀ i, ‖f i‖ ≤ (d:ℝ)^2) →
    ‖avg d M (fun n => osc (u-v) n * f (cls hd n))‖ ≤
      K * rate M v δ * loss v u := by
  obtain ⟨C, _, hC, _, hprog, _⟩ := Conjectures.TriangleLogSaving.Bv01
  refine ⟨C * (d:ℝ)^5, by positivity, ?_⟩
  intro M hM v δ u hδ hgap f hf
  have hw : u-v ≠ 0 := abs_pos.mp (hδ.trans_le hgap)
  rw [by_class hd (osc (u-v)) f, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < d)).mpr
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin d, C * (d:ℝ)^5 * rate M v δ * loss v u := by
      apply sum_le_sum
      intro i _
      rw [norm_mul, norm_div, Complex.norm_natCast]
      have hp := hprog d (i.val+1) M hd (Nat.succ_pos _) i.isLt hM (u-v) hw
      have hq := hp.trans (mul_le_mul_of_nonneg_left (compare_rate hd hM v δ u hδ hgap) hC.le)
      refine (mul_le_mul_of_nonneg_left (hf i) (by positivity)).trans ?_
      refine (mul_le_mul_of_nonneg_right hq (sq_nonneg (d:ℝ))).trans ?_
      exact le_of_eq (by ring)
    _ = _ := by simp [mul_comm]

end BG3

import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.Count
import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.Basic
open Finset
open scoped ComplexConjugate
noncomputable section
namespace FWL

theorem z_diff (q r : ℕ) {a b : ℕ} (h : b ≤ a) :
    Z q a r * conj (Z q b r) = Z q (a-b) r := by
  unfold Z
  rw [fw_conj, ← fw_add, Nat.cast_sub h, sub_mul, sub_eq_add_neg]

theorem geom_hz {q : ℕ} (hq : 0 < q) (a : ℕ) (ha : ¬ q ∣ a) :
    ∑ r ∈ range q, Z q a r = 0 := by
  let z := E ((a : ℝ) / q)
  have hz : z ≠ 1 := by
    show Complex.exp _ ≠ 1
    convert (not_congr (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k:=a) hq.ne')).mpr ha using 3
    push_cast
    ring
  have hzq : z ^ q = 1 := by
    rw [show z = E ((a:ℝ) / q) from rfl, fw_pow, div_mul_cancel₀ _ (by positivity),fw_nat]
  have hp (r : ℕ) : Z q a r = z ^ r := by
    rw [show z = E ((a:ℝ) / q) from rfl, fw_pow,Z]
    congr 1; ring
  simp only [hp]
  rw [geom_sum_eq hz, hzq, sub_self, zero_div]

theorem orthog_zero {q : ℕ} (hq : 0 < q) (a b : ℕ) (h : ¬ a ≡ b [MOD q]) :
    ∑ r ∈ range q, Z q a r * conj (Z q b r) = 0 := by
  rcases le_total b a with hba|hab
  · simp only [z_diff q _ hba]
    exact geom_hz hq _ fun hd => h ((Nat.modEq_iff_dvd' hba).mpr hd).symm
  · apply (starRingEnd ℂ).injective
    rw [map_zero,map_sum]
    simp only [map_mul,starRingEnd_self_apply,mul_comm (conj _),z_diff q _ hab]
    exact geom_hz hq _ fun hd => h ((Nat.modEq_iff_dvd' hab).mpr hd)

theorem orthog_le {q : ℕ} (hq : 0 < q) (a b : ℕ) :
    ‖∑ r ∈ range q, Z q a r * conj (Z q b r)‖ ≤
    if a ≡ b [MOD q] then (q:ℝ) else 0 := by
  split_ifs with h
  · apply (norm_sum_le _ _).trans
    simp [norm_mul,z_norm]
  · rw [orthog_zero hq a b h,norm_zero]

theorem pair_bound {q : ℕ} (hq : 0 < q) (a : ℕ) (v : ℕ → ℝ) :
    ∑ b ∈ range q, ∑ c ∈ range q, |v b| * |v c| *
       (if a * b ≡ a * c [MOD q] then (q:ℝ) else 0) ≤
       (2 * (q:ℝ) * (a.gcd q : ℝ)) * ∑ b ∈ range q, v b ^ 2 := by
  let w (b c : ℕ) := if a * b ≡ a * c [MOD q] then (q:ℝ) else 0
  have he (b c : ℕ) : w b c = w c b := by
    unfold w
    split_ifs with h k k
    · rfl
    · exact (k h.symm).elim
    · exact (h k.symm).elim
    · rfl
  have hw (b : ℕ) : ∑ c ∈ range q, w b c ≤ 2 * (q:ℝ) * (a.gcd q : ℝ) := by
    calc
      _ = ∑ c ∈ range q, w c b := sum_congr rfl fun c _ => he b c
      _ ≤ (q:ℝ) * q.gcd a + q :=
        class_count_real _ (u:=0) hq fun _ hx => ⟨by omega, by simpa using (mem_range.mp hx).le⟩
      _ ≤ _ := by
        rw [Nat.gcd_comm q a]
        have hg : 1 ≤ (a.gcd q : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_right a hq
        nlinarith only [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) q)]
  let t := fun b c => v b ^ 2 * w b c
  have ht : ∑ b ∈ range q, ∑ c ∈ range q, t b c ≤
      2 * (q:ℝ) * (a.gcd q : ℝ) * ∑ b ∈ range q, v b ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun b _ => ?_
    unfold t; rw [← mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (hw b) (sq_nonneg _)
  calc
    _ ≤ ∑ b ∈ range q, ∑ c ∈ range q, (t b c + t c b) / 2 := by
      refine sum_le_sum fun b _ => sum_le_sum fun c _ => ?_
      have h0 : 0 ≤ w b c := by unfold w; split_ifs <;> positivity
      have h1 : |v b| * |v c| ≤ (v b ^ 2 + v c ^ 2) / 2 := by
        nlinarith only [sq_nonneg (|v b|-|v c|),sq_abs (v b),sq_abs (v c)]
      refine (mul_le_mul_of_nonneg_right h1 h0).trans ?_
      unfold t
      rw [he c b]; exact le_of_eq (by ring)
    _ ≤ _ := by
      simp only [← sum_div,sum_add_distrib]
      rw [sum_comm (f := fun b c => t c b)]
      linarith only [ht]

theorem fourier_sq {q : ℕ} (hq : 0 < q) (a : ℕ) (v : ℕ → ℝ) :
    ∑ r ∈ units q, ‖∑ b ∈ range q, (v b : ℂ) * Z q (a * b) r‖^2 ≤
      (2 * (q:ℝ) * (a.gcd q : ℝ)) * ∑ b ∈ range q, v b ^ 2 := by
  let z := fun b r => (v b : ℂ) * Z q (a * b) r
  have he : ((∑ r ∈ range q, ‖∑ b ∈ range q, z b r‖^2 : ℝ) : ℂ) =
      ∑ b ∈ range q, ∑ c ∈ range q,
        (v b : ℂ) * (v c : ℂ) * ∑ r ∈ range q, Z q (a*b) r * conj (Z q (a*c) r) := by
    simp only [Complex.ofReal_sum,Complex.ofReal_pow,← Complex.mul_conj',map_sum,sum_mul,mul_sum]
    conv_rhs => rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun c _ => sum_congr rfl fun r _ => ?_
    unfold z; rw [map_mul, Complex.conj_ofReal]; ring
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans ?_
  have hs := congrArg norm he
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hs
  rw [hs]
  refine (norm_sum_le _ _).trans (le_trans ?_ (pair_bound hq a v))
  refine sum_le_sum fun b _ => (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (orthog_le hq _ _) (by positivity)

end FWL

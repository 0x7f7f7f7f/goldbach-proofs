import Mathlib

open Finset
open scoped ComplexConjugate

namespace BV

private theorem unit_conj {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj', hz]
  norm_num

private theorem grid_mixed {s : ℕ} (hs : 0 < s) {w z : ℂ}
    (hw : IsPrimitiveRoot w s) (hz : ‖z‖ = 1) {a b : ℕ} (ha : a < s) (hb : b < s) :
    ∑ i : Fin s, (z * w ^ i.val) ^ a * conj (z * w ^ i.val) ^ b =
      ∑ i : Fin s, (w ^ i.val) ^ a * conj (w ^ i.val) ^ b := by
  have hfactor (i : Fin s) :
      (z * w ^ i.val) ^ a * conj (z * w ^ i.val) ^ b =
        z ^ a * conj z ^ b * ((w ^ i.val) ^ a * conj (w ^ i.val) ^ b) := by
    rw [map_mul, mul_pow, mul_pow]
    ring
  simp_rw [hfactor]
  rw [← mul_sum]
  by_cases h : a = b
  · rw [h, ← mul_pow, unit_conj hz, one_pow, one_mul]
  have hn : w ^ a * conj w ^ b ≠ 1 := by
    intro he
    apply h
    apply hw.pow_inj ha hb
    calc
      w ^ a = w ^ a * (w ^ b * conj w ^ b) := by
        rw [← mul_pow, unit_conj (hw.norm'_eq_one hs.ne'), one_pow, mul_one]
      _ = w ^ a * conj w ^ b * w ^ b := by ring
      _ = w ^ b := by rw [he, one_mul]
  have hp : (w ^ a * conj w ^ b) ^ s = 1 := by
    rw [mul_pow, pow_right_comm w a s, pow_right_comm (conj w) b s, ← map_pow,
      hw.pow_eq_one, map_one, one_pow, one_pow, one_mul]
  have hv : (∑ i : Fin s, (w ^ i.val) ^ a * conj (w ^ i.val) ^ b) = 0 := by
    calc
      _ = ∑ i : Fin s, (w ^ a * conj w ^ b) ^ i.val := by
        apply sum_congr rfl
        intro i _
        rw [map_pow, mul_pow, pow_right_comm w, pow_right_comm (conj w)]
      _ = 0 := by rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hn, hp, sub_self, zero_div]
  rw [hv, mul_zero]

private theorem grid_pow {s : ℕ} (hs : 0 < s) {w z : ℂ}
    (hw : IsPrimitiveRoot w s) (hz : ‖z‖ = 1) {k : ℕ} (hk : k < s) :
    ∑ i : Fin s, (z * w ^ i.val).re ^ k = ∑ i : Fin s, (w ^ i.val).re ^ k := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.re_eq_add_conj, div_pow,
    ← sum_div, add_pow]
  congr 1
  rw [sum_comm, sum_comm (s := univ)]
  apply sum_congr rfl
  intro a ha
  have ht := mem_range.mp ha
  rw [← sum_mul, ← sum_mul]
  exact congrArg (· * (k.choose a : ℂ)) (grid_mixed hs hw hz (a := a) (b := k-a)
    (by omega) (by omega))

private theorem unit_re_one {z : ℂ} (hz : ‖z‖ = 1) (hr : z.re = 1) : z = 1 := by
  have hi := Complex.sq_norm_sub_sq_re z
  rw [hz, hr] at hi
  apply Complex.ext
  · exact hr
  · rw [Complex.one_im]
    nlinarith

theorem extremal (s : ℕ) (hs : 0 < s) :
    ∃ x y : Fin s → ℝ, Monotone x ∧ Monotone y ∧
      (∀ i, |x i| ≤ 1) ∧ (∀ i, |y i| ≤ 1) ∧ (∃ i, 0 < |x i - y i|) ∧
      ∀ k : ℕ, k < s → ∑ i, x i ^ k = ∑ i, y i ^ k := by
  obtain ⟨w, hw⟩ : ∃ w : ℂ, IsPrimitiveRoot w s :=
    ⟨_, Complex.isPrimitiveRoot_exp s hs.ne'⟩
  obtain ⟨z, hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z (s+1) :=
    ⟨_, Complex.isPrimitiveRoot_exp (s+1) (by omega)⟩
  have nw := hw.norm'_eq_one hs.ne'
  have nz := hz.norm'_eq_one (by omega)
  let f : Fin s → ℝ := fun i => (w ^ i.val).re
  let g : Fin s → ℝ := fun i => (z * w ^ i.val).re
  have hg (i : Fin s) : ‖z * w ^ i.val‖ = 1 := by
    rw [norm_mul, norm_pow, nw, nz, one_pow, one_mul]
  refine ⟨f ∘ Tuple.sort f, g ∘ Tuple.sort g, Tuple.monotone_sort f, Tuple.monotone_sort g,
    ?_, ?_, ?_, ?_⟩
  · intro i
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_pow, nw, one_pow])
  · intro i
    exact (Complex.abs_re_le_norm _).trans (hg _).le
  · let j : Fin s := ⟨0, hs⟩
    refine ⟨(Tuple.sort f).symm j, abs_pos.mpr (sub_ne_zero.mpr ?_)⟩
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    have hf : f j = 1 := by simp [f, j]
    rw [hf]
    intro he
    have h := unit_re_one (hg _) he.symm
    have hh := congrArg (fun a : ℂ => a ^ s) h
    rw [mul_pow, pow_right_comm w, hw.pow_eq_one, one_pow, mul_one, one_pow] at hh
    exact hs.ne' (hz.pow_inj (Nat.lt_succ_self s) (Nat.succ_pos s) (by rw [pow_zero, hh]))
  · intro k hk
    exact (Equiv.sum_comp (Tuple.sort f) (fun i => f i ^ k)).trans
      ((grid_pow hs hw nz hk).symm.trans (Equiv.sum_comp (Tuple.sort g) (fun i => g i ^ k)).symm)

end BV

import Conjectures.LonelyRunner.SineHeightStrictGridWitness.Defs

-- The wave convention is from tiphereth-a's FiniteSpeed framework.
noncomputable section
open FiniteSpeed ComplexConjugate
namespace SGrid

private theorem wave_plus (x y : ℝ) : wave (x+y) = wave x * wave y := by
  simp only [wave, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem wave_bar (x : ℝ) : conj (wave x) = wave (-x) := by
  simp only [wave, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, map_ofNat,
    Complex.conj_I, Complex.ofReal_neg]
  congr 1
  ring

private theorem wave_pair (u v : ℝ) (i j : ℤ) (x : ℝ) :
    ((u : ℂ) * wave (i*x)) * conj ((v : ℂ) * wave (j*x)) =
      ((u*v : ℝ) : ℂ) * wave (((i-j : ℤ) : ℝ)*x) := by
  rw [map_mul, Complex.conj_ofReal, wave_bar, Complex.ofReal_mul, Int.cast_sub,
    sub_mul, sub_eq_add_neg, wave_plus]
  ring

private theorem wave_cos (x : ℝ) :
    2 * (Real.cos (2 * Real.pi * x) : ℂ) = wave x + wave (-x) := by
  rw [Complex.ofReal_cos, Complex.cos]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, wave, Complex.ofReal_neg]
  rw [show (2:ℂ) * Real.pi * x * Complex.I = x * (2 * Real.pi * Complex.I) by ring,
    show -((2:ℂ) * Real.pi * x) * Complex.I = - (x : ℂ) * (2 * Real.pi * Complex.I) by ring]
  ring

private def u (t : ℝ) (k : ℕ) : ℝ := Real.sin (k*t)

private theorem rec_u (t : ℝ) (k : ℕ) :
    (u t (k+2) : ℂ) + u t k = 2 * Real.cos t * (u t (k+1) : ℂ) := by
  have e : u t (k+2) + u t k = 2 * Real.cos t * u t (k+1) := by
    simp only [u, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rw [show ((k:ℝ)+2)*t = (k+1)*t + t by ring,
      show (k:ℝ)*t = (k+1)*t - t by ring, Real.sin_add, Real.sin_sub]
    ring
  exact_mod_cast e

private def boundary (t x : ℝ) (k : ℕ) : ℂ :=
  (u t k : ℂ) * wave (k*x) - (u t (k+1) : ℂ) * wave (((k:ℝ)-1)*x)

private theorem step_window (t x : ℝ) (k : ℕ) :
    2 * ((Real.cos (2 * Real.pi * x) : ℂ) - Real.cos t) *
      ((u t (k+1) : ℂ) * wave (k*x)) = boundary t x (k+1) - boundary t x k := by
  simp only [boundary, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  rw [show ((k:ℝ)+1)*x = k*x + x by ring,
      show ((k:ℝ)-1)*x = k*x + -x by ring, wave_plus, wave_plus, mul_sub, wave_cos]
  linear_combination wave (k*x) * rec_u t k

private def packet (B : ℕ) (t x : ℝ) : ℂ :=
  ∑ i : Fin B, (u t (i.val+1) : ℂ) * wave (i.val*x)

private theorem ends (B : ℕ) (t x : ℝ) (ht : t = Real.pi / (B+1 : ℝ)) :
    ((Real.cos (2 * Real.pi * x) : ℂ) - Real.cos t) * packet B t x =
      ((u t 1 / 2 : ℝ) : ℂ) * wave (((-1:ℤ) : ℝ)*x) +
      ((u t B / 2 : ℝ) : ℂ) * wave (((B:ℤ) : ℝ)*x) := by
  have e : u t (B+1) = 0 := by
    rw [u, Nat.cast_add, Nat.cast_one, ht,
      mul_div_cancel₀ _ (show (B:ℝ) + 1 ≠ 0 by positivity), Real.sin_pi]
  have z : u t 0 = 0 := by simp [u]
  have h := Finset.sum_range_sub (boundary t x) B
  rw [← Fin.sum_univ_eq_sum_range] at h
  simp_rw [← step_window, ← Finset.mul_sum] at h
  change 2 * _ * packet B t x = _ at h
  simp only [boundary, e, z, Complex.ofReal_zero, zero_mul, sub_zero, Nat.cast_zero,
    Nat.zero_add, zero_sub] at h
  simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Int.cast_neg, Int.cast_one,
    Int.cast_natCast]
  linear_combination h / 2

private theorem positive_u {B : ℕ} {t : ℝ} (ht : t = Real.pi / (B+1 : ℝ))
    {k : ℕ} (hk : 0 < k) (hle : k ≤ B) : 0 < u t k := by
  rw [u, ht]
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast Nat.lt_succ_of_le hle) Real.pi_pos

private theorem main_spec {B : ℕ} (hB : 1 ≤ B) (t : ℝ)
    (ht : t = Real.pi / (B+1 : ℝ)) :
    spec B (fun x => ‖packet B t x‖ ^ 2) (u t 1 * u t 1) := by
  let j : Fin B := ⟨0, hB⟩
  have hu (i : Fin B) : 0 < u t (i.val+1) := positive_u ht (by omega) i.isLt
  refine ⟨Fin B × Fin B, inferInstance, fun ij => (ij.1.val : ℤ) - ij.2.val,
    fun ij => u t (ij.1.val+1) * u t (ij.2.val+1), ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, l⟩
    dsimp
    omega
  · exact fun ij => (mul_pos (hu _) (hu _)).le
  · exact ⟨(j,j), sub_self _, le_rfl⟩
  · intro x
    dsimp only
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, packet, map_sum,
      Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    simpa only [Int.cast_natCast] using wave_pair (u t (i.val+1)) (u t (l.val+1))
      i.val l.val x

private theorem edge_spec {B : ℕ} (hB : 1 ≤ B) (t : ℝ)
    (ht : t = Real.pi / (B+1 : ℝ)) :
    spec B (fun x => (Real.cos (2 * Real.pi * x) - Real.cos t) * ‖packet B t x‖ ^ 2) 0 := by
  let a : Option (Fin B ⊕ Fin B) → ℤ
    | none => 0
    | some (.inl i) => -1 - i.val
    | some (.inr i) => (B : ℤ) - i.val
  let c : Option (Fin B ⊕ Fin B) → ℝ
    | none => 0
    | some (.inl i) => u t 1 / 2 * u t (i.val+1)
    | some (.inr i) => u t B / 2 * u t (i.val+1)
  have hu (i : Fin B) : 0 < u t (i.val+1) := positive_u ht (by omega) i.isLt
  have h1 := positive_u ht (by decide : 0 < 1) hB
  have h2 := positive_u ht (show 0 < B from hB) le_rfl
  refine ⟨Option (Fin B ⊕ Fin B), inferInstance, a, c, ?_, ?_, ⟨none, rfl, le_rfl⟩, ?_⟩
  · rintro (_ | (i | i)) <;> simp only [a] <;> omega
  · rintro (_ | (i | i))
    · exact le_rfl
    · exact (mul_pos (div_pos h1 (by norm_num)) (hu i)).le
    · exact (mul_pos (div_pos h2 (by norm_num)) (hu i)).le
  · intro x
    dsimp only
    rw [Complex.ofReal_mul, Complex.ofReal_sub, ← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj, ← mul_assoc, ends B t x ht, packet, map_sum, add_mul,
      Finset.mul_sum, Finset.mul_sum, Fintype.sum_option, Fintype.sum_sum_type]
    simp only [a, c, Complex.ofReal_zero, zero_mul, zero_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simpa only [Int.cast_natCast] using wave_pair (u t 1 / 2) (u t (i.val+1)) (-1) i.val x
    · refine Finset.sum_congr rfl fun i _ => ?_
      simpa only [Int.cast_natCast] using wave_pair (u t B / 2) (u t (i.val+1)) B i.val x

theorem window {B : ℕ} (hB : 1 ≤ B) :
    ∃ (f : ℝ → ℝ) (r : ℝ), 0 < r ∧ (∀ x, 0 ≤ f x) ∧ spec B f r ∧
    spec B (fun x => (Real.cos (2 * Real.pi * x) - Real.cos (Real.pi / (B+1 : ℝ))) * f x) 0 := by
  let t := Real.pi / (B+1 : ℝ)
  have hu : 0 < u t 1 := positive_u rfl (by decide) hB
  exact ⟨fun x => ‖packet B t x‖ ^ 2, u t 1 * u t 1, mul_pos hu hu,
    fun x => sq_nonneg _, main_spec hB t rfl, edge_spec hB t rfl⟩

end SGrid

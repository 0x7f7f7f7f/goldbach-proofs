import Conjectures.LonelyRunner.SineHeightStrictGridWitness.Defs

-- Uses tiphereth-a's FiniteSpeed.wave and its integer identity.
open FiniteSpeed
namespace SGrid

private theorem grid_sum (k : ℤ) (Q : ℕ) (hk : k.natAbs < Q) (t : ℝ)
    (ht : k = 0 → t = 0) :
    ∑ j ∈ Finset.range Q, wave ((k : ℝ) * (j / (Q : ℝ)) - t) =
      if k = 0 then (Q : ℂ) else 0 := by
  by_cases h : k = 0
  · rw [ht h, h]
    simp [wave]
  have hQ : (Q : ℝ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
  let z := wave ((k : ℝ) / Q)
  have hz : z ≠ 1 := by
    intro he
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp he
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have heq : (k : ℝ) / Q = m := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_intCast]
      exact mul_right_cancel₀ hpi hm
    have hkm : k = m * (Q : ℤ) := by exact_mod_cast (div_eq_iff hQ).mp heq
    have hm0 : m ≠ 0 := by rintro rfl; simp_all
    rw [hkm, Int.natAbs_mul, Int.natAbs_natCast] at hk
    exact (not_lt_of_ge (Nat.le_mul_of_pos_left Q (Int.natAbs_pos.mpr hm0))) hk
  have hw (j : ℕ) : z ^ j = wave ((k : ℝ) * (j / (Q : ℝ))) := by
    unfold z wave
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  have hzQ : z ^ Q = 1 := by rw [hw, div_self hQ, mul_one, wave_int]
  rw [ite_eq_right h]
  calc
    _ = ∑ j ∈ Finset.range Q, z ^ j * wave (-t) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hw, sub_eq_add_neg]
      simp only [wave, Complex.ofReal_add, add_mul, Complex.exp_add]
    _ = 0 := by rw [← Finset.sum_mul, geom_sum_eq hz, hzQ, sub_self, zero_div, zero_mul]

private theorem grid_prod {n B : ℕ} (v : Fin n → ℕ) (x : Fin n → ℝ) (hx : annih v B x)
    (Q : ℕ) (hQ : Q = 1 + B * ∑ i, v i) (a : Fin n → ℤ) (ha : ∀ i, (a i).natAbs ≤ B) :
    ∑ j ∈ Finset.range Q, ∏ i, wave (a i * y v x Q j i) =
      if ∑ i, a i * (v i : ℤ) = 0 then (Q : ℂ) else 0 := by
  have hk : (∑ i, a i * (v i : ℤ)).natAbs < Q := by
    apply lt_of_le_of_lt (Int.natAbs_sum_le _ _)
    refine lt_of_le_of_lt (b := B * ∑ i, v i) ?_ (by omega)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_right _ (ha i)
  rw [← grid_sum _ _ hk (∑ i, (a i : ℝ) * x i) (fun h => hx a ⟨ha, h⟩)]
  apply Finset.sum_congr rfl
  intro j _
  have he : (∑ i, (a i : ℝ) * y v x Q j i) =
      ((∑ i, a i * (v i : ℤ) : ℤ) : ℝ) * (j / (Q : ℝ)) - ∑ i, (a i : ℝ) * x i := by
    push_cast
    simp only [y, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, Finset.sum_mul]
  rw [← he]
  simp only [wave, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

theorem average {n B : ℕ} (v : Fin n → ℕ) (x : Fin n → ℝ) (hx : annih v B x)
    (Q : ℕ) (hQ : Q = 1 + B * ∑ i, v i) (f : Fin n → ℝ → ℝ) (r : Fin n → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hf : ∀ i, spec B (f i) (r i)) :
    (Q : ℝ) * ∏ i, r i ≤ ∑ j ∈ Finset.range Q, ∏ i, f i (y v x Q j i) := by
  classical
  unfold spec at hf
  choose I inst a c ha hc hz he using hf
  let _ : ∀ i, Fintype (I i) := inst
  choose u hu hru using hz
  let freq := fun p : ∀ i, I i => ∑ i, a i (p i) * (v i : ℤ)
  let term := fun p : ∀ i, I i =>
    (∏ i, c i (p i)) * (if freq p = 0 then (Q : ℝ) else 0)
  have hexp (j : ℕ) :
      ((∏ i, f i (y v x Q j i) : ℝ) : ℂ) =
        ∑ p : ∀ i, I i, ((∏ i, c i (p i) : ℝ) : ℂ) *
          ∏ i, wave (a i (p i) * y v x Q j i) := by
    rw [Complex.ofReal_prod]
    simp only [he]
    rw [Fintype.prod_sum (κ := I)]
    simp only [Finset.prod_mul_distrib, Complex.ofReal_prod]
  have heq : (∑ j ∈ Finset.range Q, ∏ i, f i (y v x Q j i)) = ∑ p, term p := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_sum]
    simp only [hexp]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [← Finset.mul_sum, grid_prod v x hx Q hQ (fun i => a i (p i)) (fun i => ha i (p i))]
    simp only [term, freq, Complex.ofReal_mul, apply_ite Complex.ofReal,
      Complex.ofReal_natCast, Complex.ofReal_zero]
  rw [heq]
  have hterm (p : ∀ i, I i) : 0 ≤ term p := by
    apply mul_nonneg (Finset.prod_nonneg fun i _ => hc i (p i))
    split <;> positivity
  apply le_trans _ (Finset.single_le_sum (f := term) (fun p _ => hterm p) (Finset.mem_univ u))
  have hzero : freq u = 0 := by simp [freq, hu]
  unfold term
  rw [ite_eq_left hzero, mul_comm (Q : ℝ)]
  exact mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod₀ (fun i _ => hr i) (fun i _ => hru i)) (by positivity)

end SGrid

import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrdEnergy

/-! The sum of the masses after restricting the frequency to multiples of d. -/
namespace AdjacentPair.Projective.Stage
open Finset Filter
open scoped Classical Topology
noncomputable section

def sliceMass (F : Finset ℕ) (ω : ℕ → ℂ) (d : ℕ) :=
  ∑ f ∈ F with d ∣ f, ‖ω f‖

theorem sliceMass_nonneg (F : Finset ℕ) (ω : ℕ → ℂ) (d : ℕ) :
    0 ≤ sliceMass F ω d := sum_nonneg fun _ _ => norm_nonneg _

variable {F : Finset ℕ} {X : ℕ} {ω : ℕ → ℂ} {T : ℝ}

theorem sliceMass_sum (hF : F ⊆ Icc 1 X)
    (hω : (∑ f ∈ F, ‖ω f‖) ≤ 1) (hT : 0 ≤ T)
    (hτ : ∀ f ∈ Icc 1 X, (f.divisors.card:ℝ) ≤ T) :
    ∑ d ∈ Icc 1 X, sliceMass F ω d ≤ T := by
  simp only [sliceMass,sum_filter]
  rw [sum_comm]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hω hT).trans_eq (mul_one _))
  rw [mul_sum]
  refine sum_le_sum fun f hf => ?_
  have hsub : (Icc 1 X).filter (fun d => d ∣ f) ⊆ f.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,(Nat.ne_of_gt (mem_Icc.mp (hF hf)).1)⟩
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hsub)).trans
    (hτ _ (hF hf))) (norm_nonneg _)

theorem slice_harmonic (X : ℕ) :
    (∑ n ∈ Icc 1 X, 1/(n:ℝ)) ≤ 1+Real.log X := by
  simpa [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div] using
    harmonic_le_one_add_log X

theorem slice_root (m : ℝ) (h : 0 ≤ m) (d : ℕ) :
    Real.sqrt (m/d) ≤ m + 1/d := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [show m/(d:ℝ) = m*(1/d) by ring]
  nlinarith [sq_nonneg (m-1/d),show 0 ≤ m*(1/d) by positivity]

theorem budget_sum_bound (hF : F ⊆ Icc 1 X)
    (hω : (∑ f ∈ F, ‖ω f‖) ≤ 1) (hT : 0 ≤ T)
    (hτ : ∀ f ∈ Icc 1 X, (f.divisors.card:ℝ) ≤ T)
    (hL : 1+Real.log X ≤ T) :
    (∑ d ∈ Icc 1 X, ∑ e ∈ Icc 1 X, ∑ _ ∈ e.divisors, ∑ _ ∈ e.divisors,
      (1/(e:ℝ)) * (sliceMass F ω d + Real.sqrt (sliceMass F ω d / d))) ≤ 3*T^4 := by
  let lm := fun d : ℕ => sliceMass F ω d + Real.sqrt (sliceMass F ω d / d)
  have h1 : (∑ d ∈ Icc 1 X, lm d) ≤ 3*T := by
    have hs := sliceMass_sum hF hω hT hτ
    refine (sum_le_sum (fun d _ => add_le_add
      le_rfl (slice_root _ (sliceMass_nonneg F ω d) d))).trans ?_
    rw [sum_add_distrib,sum_add_distrib]
    linarith [(slice_harmonic X).trans hL]
  have h2 (d : ℕ) : 0 ≤ lm d := add_nonneg (sliceMass_nonneg _ _ _) (Real.sqrt_nonneg _)
  have h3 (d : ℕ) : (∑ e ∈ Icc 1 X, ∑ _ ∈ e.divisors, ∑ _ ∈ e.divisors,
      (1/(e:ℝ)) * lm d) ≤ T^3 * lm d := by
    refine (sum_le_sum (g := fun e : ℕ => (T^2 * (1/(e:ℝ))) * lm d) ?_).trans ?_
    · intro e he
      rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
        ← mul_assoc,← sq,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (hτ e he) 2) (by positivity)) (h2 d)
    · rw [← sum_mul,← mul_sum,pow_succ T 2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((slice_harmonic X).trans hL) (sq_nonneg _)) (h2 d)
  refine (sum_le_sum (fun d _ => h3 d)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ T^3)).trans_eq (by ring)

theorem budget_sum_le {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ (F : Finset ℕ) (ω : ℕ → ℂ),
      F ⊆ Icc 1 X → (∑ f ∈ F, ‖ω f‖) ≤ 1 →
      (∑ d ∈ Icc 1 X, ∑ e ∈ Icc 1 X, ∑ _ ∈ e.divisors, ∑ _ ∈ e.divisors,
        (1/(e:ℝ)) * (sliceMass F ω d + Real.sqrt (sliceMass F ω d / d))) ≤ (X:ℝ)^η := by
  have ht : 0 < η/8 := by positivity
  have hlog := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_atTop ht).bound (show (0:ℝ) < 1/2 by norm_num))
  filter_upwards [Ord.tau_small ht,hlog,Ord.rpow_eventually ht 2,
    Ord.rpow_eventually (show 0 < η/2 by positivity) 3,eventually_ge_atTop 1]
    with X hτ hl h1 h2 hX
  intro F ω hF hω
  have hx : 0 < (X:ℝ) := Nat.cast_pos.mpr hX
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg X),
    abs_of_nonneg (by positivity : 0 ≤ (X:ℝ)^(η/8))] at hl
  refine (budget_sum_bound hF hω (by positivity : 0 ≤ (X:ℝ)^(η/8))
    (fun f hf => hτ _ (mem_Icc.mp hf).1 (mem_Icc.mp hf).2) (by linarith)).trans ?_
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
  rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_add hx]
  push_cast
  ring_nf

end
end AdjacentPair.Projective.Stage

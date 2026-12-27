import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout

/- No uniform denominator or caps for legal HW layouts. For every
denominator D at least one and every scalar cap K0 there is a legal
layout (one slot pair, no steps, return prime 2) whose slot length
sqrt(2)/20 and slot product b*m are not integer multiples of 1/D'
for any denominator D' at least one, whose eta is not an integer
multiple of 1/D, and whose slot product, taxLog and N all exceed
K0. Hence the denominator and cap hypotheses of the product-form
uniformity lemmas cannot be derived from legality or from the
automatic strip and recipe facts alone: a pillar or provider proof
must feed extra input (for example a cost or cover bound that
actually controls these quantities) rather than a uniform D and K0
over all legal layouts. The extended form also has cost above K0.
This does not disprove uniform Budgets or any pillar, since the
Budget bound is allowed to charge against cost and cover. -/

noncomputable section

open OAI.NumberTheory.RankCircuits.Assembly

theorem Conjectures.Bsd.ClosureHwLegalNoUniformDenominatorCaps :
    (∀ (D : ℕ) (K0 : ℝ), 1 ≤ D → ∃ (L : OAI.NumberTheory.RankCircuits.Assembly.Layout Unit Empty) (S : Set Nat.Primes), L.Legal S ∧ (∀ D' : ℕ, 1 ≤ D' → ¬ ∃ u : ℤ, (L.slot ((), false)).ℓ = (u : ℝ) / (D' : ℝ)) ∧ (∀ D' : ℕ, 1 ≤ D' → ¬ ∃ u : ℤ, (L.slot ((), false)).b * (L.slot ((), false)).m = (u : ℝ) / (D' : ℝ)) ∧ (¬ ∃ u : ℤ, L.d.η = (u : ℝ) / (D : ℝ)) ∧ K0 < (L.slot ((), false)).b * (L.slot ((), false)).m ∧ K0 < (L.slot ((), false)).taxLog L.d ∧ K0 < (L.d.N : ℝ) ∧ (L.slot ((), false)).ℓ = Real.sqrt 2 / 20 ∧ L.d.η = (2 * (D : ℝ) + 10)⁻¹ ∧ L.d.rank = true ∧ L.ret.p.val = 2) := by
  intro D K0 hD
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hsqrtpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hℓpos : (0 : ℝ) < Real.sqrt 2 / 20 := by positivity
  have hℓle : Real.sqrt 2 / 20 ≤ 1 / 10 := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (20 * (|K0| + 1))
  have hMposR : (0 : ℝ) < (M : ℝ) := by
    have habs : (0 : ℝ) ≤ |K0| := abs_nonneg K0
    linarith [hM]
  have hMpos : 0 < M := by exact_mod_cast hMposR
  have hmpos : (0 : ℝ) < (M : ℝ) * Real.sqrt 2 / 40000 := by positivity
  have hbm_gt : |K0| + 1 < (M : ℝ) * Real.sqrt 2 / 20 := by
    have h1 : |K0| + 1 < (M : ℝ) / 20 := by linarith [hM]
    have h2 : (M : ℝ) / 20 < (M : ℝ) * Real.sqrt 2 / 20 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 20)]
      calc (M : ℝ) = (M : ℝ) * 1 := by ring
        _ < (M : ℝ) * Real.sqrt 2 := mul_lt_mul_of_pos_left hsqrt1 hMposR
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt
    (Real.exp (|K0| + 1) + 20 * (|K0| + 1) + 2)
  have hNposR : (0 : ℝ) < (N : ℝ) := by
    have hexp : (0 : ℝ) < Real.exp (|K0| + 1) := Real.exp_pos _
    have habs : (0 : ℝ) ≤ |K0| := abs_nonneg K0
    linarith [hN]
  have hNpos : 0 < N := by exact_mod_cast hNposR
  have hNK0 : K0 < (N : ℝ) := by
    have hexp : (0 : ℝ) < Real.exp (|K0| + 1) := Real.exp_pos _
    have habs : K0 ≤ |K0| := le_abs_self K0
    have habs0 : (0 : ℝ) ≤ |K0| := abs_nonneg K0
    linarith [hN]
  have hηpos : (0 : ℝ) < (2 * (D : ℝ) + 10)⁻¹ := by positivity
  have hηle : (2 * (D : ℝ) + 10)⁻¹ ≤ 1 / 10 := by
    have h : ((10 : ℝ))⁻¹ = 1 / 10 := by norm_num
    rw [← h]
    gcongr
    linarith
  have hηℓ : (2 * (D : ℝ) + 10)⁻¹ * (Real.sqrt 2 / 20) ≤ 1 / 100 := by
    calc (2 * (D : ℝ) + 10)⁻¹ * (Real.sqrt 2 / 20)
        ≤ (1 / 10) * (1 / 10) :=
          mul_le_mul hηle hℓle hℓpos.le (by norm_num)
      _ = 1 / 100 := by norm_num
  have htax_gt : |K0| + 1 <
      Real.log (2 * (N : ℝ) / ((2 * (D : ℝ) + 10)⁻¹ * (Real.sqrt 2 / 20))) := by
    have harg : Real.exp (|K0| + 1) <
        2 * (N : ℝ) / ((2 * (D : ℝ) + 10)⁻¹ * (Real.sqrt 2 / 20)) := by
      rw [lt_div_iff₀ (mul_pos hηpos hℓpos)]
      have hprod : Real.exp (|K0| + 1) *
          ((2 * (D : ℝ) + 10)⁻¹ * (Real.sqrt 2 / 20)) ≤
          Real.exp (|K0| + 1) * (1 / 100) :=
        mul_le_mul_of_nonneg_left hηℓ (Real.exp_pos _).le
      have hexp : (0 : ℝ) < Real.exp (|K0| + 1) := Real.exp_pos _
      have habs0 : (0 : ℝ) ≤ |K0| := abs_nonneg K0
      linarith [hN, hprod]
    calc |K0| + 1 = Real.log (Real.exp (|K0| + 1)) := by
          rw [Real.log_exp]
      _ < Real.log (2 * (N : ℝ) /
            ((2 * (D : ℝ) + 10)⁻¹ * (Real.sqrt 2 / 20))) :=
          Real.log_lt_log (Real.exp_pos _) harg
  refine ⟨⟨(⟨true, N, (2 * (D : ℝ) + 10)⁻¹, hNpos,
      (fun h => by simp at h), hηpos, hηle,
      ⟨D + 5, (by congr 1; push_cast; ring)⟩⟩ :
      OAI.NumberTheory.RankCircuits.Assembly.Recipe), ⟨⟨2, Nat.prime_two⟩, 1, 1, one_pos, Or.inl rfl⟩,
    fun j => if j.2 then (⟨-(2 * Real.log 2), Real.sqrt 2 / 20,
      ((M : ℝ) * Real.sqrt 2 / 40000) * Real.exp (-(2 * Real.log 2) / 2),
      1, 2000, 1, hℓpos, hℓle, mul_pos hmpos (Real.exp_pos _), one_pos,
      (by norm_num), Or.inl rfl⟩ :
      OAI.NumberTheory.RankCircuits.Assembly.Strip) else (⟨0, Real.sqrt 2 / 20, (M : ℝ) * Real.sqrt 2 / 40000,
      1, 2000, 1, hℓpos, hℓle, hmpos, one_pos, (by norm_num),
      Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip),
    fun x => nomatch x⟩, {⟨2, Nat.prime_two⟩},
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Set.mem_singleton _
    · intro i
      refine ⟨?_, rfl, ?_, rfl, rfl, ?_⟩
      · show -(2 * Real.log 2) = 0 - 2 * (1 : ℝ) * Real.log 2
        ring
      · show ((M : ℝ) * Real.sqrt 2 / 40000) *
            Real.exp (-(2 * Real.log 2) / 2) =
          ((M : ℝ) * Real.sqrt 2 / 40000) *
            Real.exp (-(2 * (1 : ℝ) * Real.log 2) / 2)
        congr 2
        ring
      · show (1 : ℝ) = 1 * 1
        norm_num
    · intro _
      refine ⟨rfl, fun j => ?_⟩
      obtain ⟨i, b⟩ := j
      cases b <;> rfl
    · intro j j' x hx hx'
      obtain ⟨i, b⟩ := j
      obtain ⟨i', b'⟩ := j'
      cases b <;> cases b'
      · cases i; cases i'; rfl
      · exfalso
        obtain ⟨hx1, hx2⟩ := hx
        obtain ⟨hx'1, hx'2⟩ := hx'
        have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
        have hx1' : (0 : ℝ) < x := hx1
        have hx'2' : x ≤ -(2 * Real.log 2) + Real.sqrt 2 / 20 := hx'2
        linarith [hx1', hx'2', hℓle, hlog2]
      · exfalso
        obtain ⟨hx1, hx2⟩ := hx
        obtain ⟨hx'1, hx'2⟩ := hx'
        have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
        have hx2' : x ≤ -(2 * Real.log 2) + Real.sqrt 2 / 20 := hx2
        have hx'1' : (0 : ℝ) < x := hx'1
        linarith [hx2', hx'1', hℓle, hlog2]
      · cases i; cases i'; rfl
    · intro i j
      show 0 + Real.sqrt 2 / 20 < 0 + Real.log 2
      have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      linarith [hℓle, hlog2]
    · intro a
      exact nomatch a
    · intro a
      exact nomatch a
    · intro a
      exact nomatch a
  · intro D' hD' ⟨u, hu⟩
    have hirr : Irrational (Real.sqrt 2 * ((1 / 20 : ℚ) : ℝ)) :=
      irrational_sqrt_two.mul_ratCast (by norm_num)
    apply hirr.ne_rational u (D' : ℤ)
    push_cast
    have heq : Real.sqrt 2 * (1 / 20 : ℝ) = Real.sqrt 2 / 20 := by ring
    rw [heq]
    exact hu
  · intro D' hD' ⟨u, hu⟩
    have hirr : Irrational (Real.sqrt 2 * (((M : ℚ) / 20 : ℚ) : ℝ)) :=
      irrational_sqrt_two.mul_ratCast
        (div_ne_zero (by exact_mod_cast hMpos.ne') (by norm_num))
    apply hirr.ne_rational u (D' : ℤ)
    push_cast
    have hbm_eq : (2000 : ℝ) * ((M : ℝ) * Real.sqrt 2 / 40000) =
        Real.sqrt 2 * ((M : ℝ) / 20) := by ring
    rw [← hbm_eq]
    exact hu
  · intro ⟨u, hu⟩
    have hu' : (2 * (D : ℝ) + 10)⁻¹ = (u : ℝ) / (D : ℝ) := hu
    have hupos : (0 : ℝ) < (u : ℝ) := by
      have hpos : (0 : ℝ) < (u : ℝ) / (D : ℝ) := by
        rw [← hu']; exact hηpos
      have hDpos : (0 : ℝ) < (D : ℝ) := by linarith
      exact (div_pos_iff_of_pos_right hDpos).mp hpos
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := by
      have hzi : (1 : ℤ) ≤ u := by exact_mod_cast hupos
      exact_mod_cast hzi
    have heq : (u : ℝ) * (2 * (D : ℝ) + 10) = (D : ℝ) := by
      have h2 := congrArg (· * ((2 * (D : ℝ) + 10) * (D : ℝ))) hu'
      have hDne : (D : ℝ) ≠ 0 := by positivity
      have hηne : (2 * (D : ℝ) + 10) ≠ 0 := by positivity
      field_simp at h2
      linarith [h2]
    have hge : (2 * (D : ℝ) + 10) ≤ (u : ℝ) * (2 * (D : ℝ) + 10) := by
      have h := mul_nonneg (sub_nonneg.mpr hu1)
        (show (0 : ℝ) ≤ 2 * (D : ℝ) + 10 by positivity)
      nlinarith [h]
    linarith [heq, hge, hD1]
  · show K0 < (2000 : ℝ) * ((M : ℝ) * Real.sqrt 2 / 40000)
    have hbm_eq : (2000 : ℝ) * ((M : ℝ) * Real.sqrt 2 / 40000) =
        (M : ℝ) * Real.sqrt 2 / 20 := by ring
    rw [hbm_eq]
    have habs : K0 ≤ |K0| := le_abs_self K0
    linarith [hbm_gt]
  · show K0 < Real.log (2 * (N : ℝ) /
      ((2 * (D : ℝ) + 10)⁻¹ * (Real.sqrt 2 / 20)))
    have habs : K0 ≤ |K0| := le_abs_self K0
    linarith [htax_gt]
  · exact hNK0

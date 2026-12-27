import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout

noncomputable section

open OAI.NumberTheory.RankCircuits.Assembly
open MeasureTheory

theorem Conjectures.Bsd.ClosureHwLegalLayoutMassRatioUnbounded : (∀ R : ℝ, ∃ L : OAI.NumberTheory.RankCircuits.Assembly.Layout Unit Empty, L.Legal Set.univ ∧ L.d.rank = true ∧ R * (L.cost + L.ret.error L.d (fun _ => Real.pi / 2) * L.cover) < L.mass) ∧ ¬ ∃ K : ℝ, ∀ L : OAI.NumberTheory.RankCircuits.Assembly.Layout Unit Empty, L.Legal Set.univ → L.mass ≤ K * (L.cost + L.ret.error L.d (fun _ => Real.pi / 2) * L.cover) := by
  have hmassformula : ∀ q : OAI.NumberTheory.RankCircuits.Assembly.Strip,
      q.mass = q.m * (1 - Real.exp (-q.ℓ)) := by
    intro q
    have hband : ∀ c : ℝ, (∫ t in q.band, c * Real.exp (-t)) =
        c * (Real.exp (-q.x) - Real.exp (-(q.x + q.ℓ))) := by
      intro c
      have hderiv : ∀ t ∈ Set.uIcc q.x (q.x + q.ℓ),
          HasDerivAt (fun t => -Real.exp (-t)) (Real.exp (-t)) t := by
        intro t _
        simpa only [Pi.neg_def, Function.comp_def, mul_neg, mul_one, neg_neg]
          using ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).neg
      have hint : IntervalIntegrable (fun t => Real.exp (-t)) volume q.x (q.x + q.ℓ) :=
        (by fun_prop : Continuous fun t : ℝ => Real.exp (-t)).intervalIntegrable _ _
      unfold Strip.band
      rw [← intervalIntegral.integral_of_le (by linarith only [q.pos]),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      ring
    have hfun : (∫ t in q.band, q.f t) =
        ∫ t in q.band, (q.m * Real.exp q.x) * Real.exp (-t) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t _
      unfold Strip.f
      rw [show q.x - t = q.x + (-t) by ring, Real.exp_add]
      ring
    unfold Strip.mass
    rw [hfun, hband]
    have h1 : Real.exp q.x * Real.exp (-q.x) = 1 := by
      rw [← Real.exp_add]; simp
    have h2 : Real.exp q.x * Real.exp (-(q.x + q.ℓ)) = Real.exp (-q.ℓ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc q.m * Real.exp q.x * (Real.exp (-q.x) - Real.exp (-(q.x + q.ℓ)))
        = q.m * (Real.exp q.x * Real.exp (-q.x) -
            Real.exp q.x * Real.exp (-(q.x + q.ℓ))) := by ring
      _ = q.m * (1 - Real.exp (-q.ℓ)) := by rw [h1, h2]
  have hmain : ∀ R : ℝ, ∃ L : OAI.NumberTheory.RankCircuits.Assembly.Layout Unit Empty,
      L.Legal Set.univ ∧ L.d.rank = true ∧
      R * (L.cost + L.ret.error L.d (fun _ => Real.pi / 2) * L.cover) < L.mass := by
    intro R
    obtain ⟨t, ht⟩ := exists_nat_gt (100 + 100000000000 * |R|)
    set U : ℝ := (t : ℝ) with hUdef
    have hU100 : (100 : ℝ) < U := by
      have h1 : (0 : ℝ) ≤ 100000000000 * |R| := by positivity
      linarith only [ht, h1]
    have hUpos : (0 : ℝ) < U := by linarith only [hU100]
    have ht100 : 100 < t := by
      have htmp := hU100
      rw [hUdef] at htmp
      exact_mod_cast htmp
    have hNpos : 1 ≤ t ^ 3 := by
      have h1 : 1 ≤ t := by omega
      exact Nat.one_le_pow 3 t h1
    set η : ℝ := (2 * U ^ 12)⁻¹ with hηdef
    set m : ℝ := (U ^ 21)⁻¹ with hmdef
    have hηpos : 0 < η := by
      rw [hηdef]
      positivity
    have hmpos : 0 < m := by
      rw [hmdef]
      positivity
    have hηle : η ≤ 1 / 10 := by
      rw [hηdef, show (1 : ℝ) / 10 = (10 : ℝ)⁻¹ by norm_num]
      gcongr
      have h1 : U ≤ U ^ 12 := le_self_pow₀ (by linarith only [hU100]) (by norm_num)
      linarith only [h1, hU100]
    have hηint : η = (2 * (t ^ 12 : ℕ) : ℝ)⁻¹ := by
      rw [hηdef, hUdef]
      congr 1
      push_cast
      ring
    have hℓpos : (0 : ℝ) < Real.sqrt 2 / 20 := by
      have h1 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      positivity
    have hℓle : Real.sqrt 2 / 20 ≤ 1 / 10 := by
      have hsqrt2 : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      linarith only [hsqrt2]
    have hℓge : (1 : ℝ) / 20 ≤ Real.sqrt 2 / 20 := by
      have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 :=
        Real.le_sqrt_of_sq_le (by norm_num)
      linarith only [hsqrt2]
    have hslot : ∀ (d : OAI.NumberTheory.RankCircuits.Assembly.Recipe)
        (q : OAI.NumberTheory.RankCircuits.Assembly.Strip), d.N = t ^ 3 → d.η = η →
        d.rank = true → q.ℓ = Real.sqrt 2 / 20 → 0 < q.m → q.m ≤ m →
        q.b = 1000 * (U + 1) → q.C = U →
        0 ≤ q.cost d ∧ q.cost d ≤ 500000000 * m / U := by
      intro d q hdN hdη hdrank hℓ hmposq hmlem hb hC
      have hble : q.b ≤ 2000 * U := by
        rw [hb]
        linarith only [hU100]
      have hbpos : (0 : ℝ) < q.b := by
        rw [hb]
        positivity
      have hcosteq : q.cost d =
          U ^ 3 * ((Real.sqrt 2 / 20) * (q.b * q.m) ^ 2 *
            Real.log (2 * U ^ 3 / (η * (Real.sqrt 2 / 20)))) +
          (Real.sqrt 2 / 20) * q.m * q.b *
            (q.b / U ^ 3 + ((1 + U) ^ 2)⁻¹ + Real.sqrt η) + η ^ 2 := by
        simp only [Strip.cost, Strip.diag, Strip.lin, Strip.taxLog, Strip.tail,
          Recipe.fee, hdN, hdη, hdrank, hℓ, hC]
        rw [hUdef]
        push_cast
        ring
      have hargeq : 2 * U ^ 3 / (η * (Real.sqrt 2 / 20)) =
          4 * U ^ 15 / (Real.sqrt 2 / 20) := by
        rw [hηdef]
        field_simp
        ring
      have hargpos : (0 : ℝ) < 2 * U ^ 3 / (η * (Real.sqrt 2 / 20)) := by positivity
      have hargle : 2 * U ^ 3 / (η * (Real.sqrt 2 / 20)) ≤ 80 * U ^ 15 := by
        rw [hargeq, div_le_iff₀ hℓpos]
        have h1 : (4 : ℝ) * U ^ 15 ≤ 80 * U ^ 15 * (Real.sqrt 2 / 20) := by
          have h2 : (0 : ℝ) ≤ 80 * U ^ 15 := by positivity
          have h3 := mul_le_mul_of_nonneg_left hℓge h2
          linarith only [h3]
        linarith only [h1]
      have harg1 : (1 : ℝ) ≤ 2 * U ^ 3 / (η * (Real.sqrt 2 / 20)) := by
        rw [hargeq, le_div_iff₀ hℓpos]
        have h1 : Real.sqrt 2 / 20 ≤ 1 := by linarith only [hℓle]
        have h2 : (1 : ℝ) ≤ U ^ 15 := one_le_pow₀ (by linarith only [hU100])
        nlinarith only [h1, h2, hℓpos]
      have hlognn : 0 ≤ Real.log (2 * U ^ 3 / (η * (Real.sqrt 2 / 20))) :=
        Real.log_nonneg harg1
      have hlogle : Real.log (2 * U ^ 3 / (η * (Real.sqrt 2 / 20))) ≤ 100 * U ^ 15 := by
        have h1 := Real.log_le_sub_one_of_pos hargpos
        have h2 : (0 : ℝ) ≤ 20 * U ^ 15 := by positivity
        linarith only [h1, hargle, h2]
      have hdiag : U ^ 3 * ((Real.sqrt 2 / 20) * (q.b * q.m) ^ 2 *
            Real.log (2 * U ^ 3 / (η * (Real.sqrt 2 / 20)))) ≤
          400000000 * m / U := by
        have hbm : q.b * q.m ≤ 2000 * U * m :=
          mul_le_mul hble hmlem hmposq.le (by positivity)
        have hstep : U ^ 3 * ((Real.sqrt 2 / 20) * (q.b * q.m) ^ 2 *
              Real.log (2 * U ^ 3 / (η * (Real.sqrt 2 / 20)))) ≤
            U ^ 3 * (1 * (2000 * U * m) ^ 2 * (100 * U ^ 15)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul _ hlogle hlognn (by positivity)
          apply mul_le_mul (by linarith only [hℓle]) _ (by positivity) (by norm_num)
          exact pow_le_pow_left₀ (by positivity) hbm 2
        refine le_trans hstep ?_
        have heq : U ^ 3 * (1 * (2000 * U * m) ^ 2 * (100 * U ^ 15)) =
            400000000 * m / U := by
          rw [hmdef]
          field_simp
          ring
        rw [heq]
      have hbracket : q.b / U ^ 3 + ((1 + U) ^ 2)⁻¹ + Real.sqrt η ≤ 4000 / U ^ 2 := by
        have h1 : q.b / U ^ 3 ≤ 2000 / U ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h2 : q.b * U ^ 2 ≤ 2000 * U * U ^ 2 :=
            mul_le_mul_of_nonneg_right hble (by positivity)
          nlinarith only [h2, hUpos]
        have h2 : ((1 + U) ^ 2)⁻¹ ≤ 1 / U ^ 2 := by
          rw [show (1 : ℝ) / U ^ 2 = (U ^ 2)⁻¹ by rw [one_div]]
          gcongr
          nlinarith only [hUpos]
        have h3 : Real.sqrt η ≤ 1 / U ^ 2 := by
          rw [Real.sqrt_le_left (by positivity)]
          rw [hηdef, div_pow, one_pow, one_div, inv_le_inv₀ (by positivity) (by positivity)]
          have h4 : U ^ 4 ≤ 2 * U ^ 12 := by
            have h5 : U ^ 4 ≤ U ^ 12 :=
              pow_le_pow_right₀ (by linarith only [hU100]) (by norm_num)
            have h6 : (0 : ℝ) ≤ U ^ 12 := by positivity
            linarith only [h5, h6]
          nlinarith only [h4]
        have h4 : (0 : ℝ) ≤ 1998 / U ^ 2 := by positivity
        have heq : (4000 : ℝ) / U ^ 2 =
            2000 / U ^ 2 + 1 / U ^ 2 + 1 / U ^ 2 + 1998 / U ^ 2 := by ring
        rw [heq]
        linarith only [h1, h2, h3, h4]
      have hlin : (Real.sqrt 2 / 20) * q.m * q.b *
            (q.b / U ^ 3 + ((1 + U) ^ 2)⁻¹ + Real.sqrt η) ≤
          10000000 * m / U := by
        have hfactor : (Real.sqrt 2 / 20) * q.m * q.b ≤ 2000 * U * m := by
          have h1 : (Real.sqrt 2 / 20) * q.m ≤ 1 * m :=
            mul_le_mul (by linarith only [hℓle]) hmlem hmposq.le (by norm_num)
          calc (Real.sqrt 2 / 20) * q.m * q.b ≤ (1 * m) * (2000 * U) :=
                mul_le_mul h1 hble hbpos.le (by positivity)
            _ = 2000 * U * m := by ring
        have hbracknn : (0 : ℝ) ≤ q.b / U ^ 3 + ((1 + U) ^ 2)⁻¹ + Real.sqrt η := by
          positivity
        have hstep : (Real.sqrt 2 / 20) * q.m * q.b *
              (q.b / U ^ 3 + ((1 + U) ^ 2)⁻¹ + Real.sqrt η) ≤
            (2000 * U * m) * (4000 / U ^ 2) :=
          mul_le_mul hfactor hbracket hbracknn (by positivity)
        refine le_trans hstep ?_
        rw [le_div_iff₀ hUpos]
        field_simp
        nlinarith only [hmpos, hUpos]
      have hfee : η ^ 2 ≤ 10000000 * m / U := by
        have hfee1 : η ^ 2 ≤ m / U := by
          rw [hηdef, hmdef, div_eq_mul_inv, ← mul_inv, ← pow_succ, ← inv_pow]
          rw [inv_pow, inv_pow]
          apply inv_anti₀ (by positivity)
          have h2 : U ^ (21 + 1) ≤ (U ^ 12) ^ 2 := by
            rw [← pow_mul]
            exact pow_le_pow_right₀ (by linarith only [hU100]) (by norm_num)
          have h3 : (U ^ 12) ^ 2 ≤ (2 * U ^ 12) ^ 2 := by
            apply pow_le_pow_left₀ (by positivity)
            have h4 : (0 : ℝ) ≤ U ^ 12 := by positivity
            linarith only [h4]
          linarith only [h2, h3]
        have hnn : (0 : ℝ) ≤ m / U := by positivity
        have heq : 10000000 * m / U = 9999999 * (m / U) + m / U := by ring
        rw [heq]
        have hnn2 : (0 : ℝ) ≤ 9999999 * (m / U) := by positivity
        linarith only [hfee1, hnn2]
      have hdiagnn : (0 : ℝ) ≤ U ^ 3 * ((Real.sqrt 2 / 20) * (q.b * q.m) ^ 2 *
          Real.log (2 * U ^ 3 / (η * (Real.sqrt 2 / 20)))) := by
        positivity
      have hlinnn : (0 : ℝ) ≤ (Real.sqrt 2 / 20) * q.m * q.b *
          (q.b / U ^ 3 + ((1 + U) ^ 2)⁻¹ + Real.sqrt η) := by
        have hbracknn : (0 : ℝ) ≤ q.b / U ^ 3 + ((1 + U) ^ 2)⁻¹ + Real.sqrt η := by
          positivity
        positivity
      constructor
      · rw [hcosteq]
        positivity
      · rw [hcosteq]
        have h1 : (0 : ℝ) ≤ 80000000 * m / U := by positivity
        have hsum := add_le_add (add_le_add hdiag hlin) hfee
        have heq : 400000000 * m / U + 10000000 * m / U + 10000000 * m / U +
            80000000 * m / U = 500000000 * m / U := by ring
        linarith only [hsum, heq, h1]
    refine ⟨(⟨(⟨true, t ^ 3, η, hNpos, (fun h => by simp at h), hηpos, hηle, ⟨t ^ 12, hηint⟩⟩ : OAI.NumberTheory.RankCircuits.Assembly.Recipe), ⟨⟨2, Nat.prime_two⟩, 1, 1, one_pos, Or.inl rfl⟩,
      fun j => if j.2 then (⟨-(2 * Real.log 2), Real.sqrt 2 / 20,
        m * Real.exp (-(2 * Real.log 2) / 2), U, 1000 * (U + 1), 1, hℓpos, hℓle,
        mul_pos hmpos (Real.exp_pos _), hUpos, (by linarith only [hUpos]),
        Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip) else (⟨0, Real.sqrt 2 / 20, m,
        U, 1000 * (U + 1), 1, hℓpos, hℓle, hmpos, hUpos, (by linarith only [hUpos]),
        Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip),
      fun x => nomatch x⟩ : OAI.NumberTheory.RankCircuits.Assembly.Layout Unit Empty), ?_, rfl, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact Set.mem_univ _
      · intro i
        refine ⟨?_, rfl, ?_, rfl, rfl, ?_⟩
        · show -(2 * Real.log 2) = 0 - 2 * (1 : ℝ) * Real.log 2
          ring
        · show m * Real.exp (-(2 * Real.log 2) / 2) =
            m * Real.exp (-(2 * (1 : ℝ) * Real.log 2) / 2)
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
          linarith only [hx1', hx'2', hℓle, hlog2]
        · exfalso
          obtain ⟨hx1, hx2⟩ := hx
          obtain ⟨hx'1, hx'2⟩ := hx'
          have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
          have hx2' : x ≤ -(2 * Real.log 2) + Real.sqrt 2 / 20 := hx2
          have hx'1' : (0 : ℝ) < x := hx'1
          linarith only [hx2', hx'1', hℓle, hlog2]
        · cases i; cases i'; rfl
      · intro i j
        show 0 + Real.sqrt 2 / 20 < 0 + Real.log 2
        have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
        linarith only [hℓle, hlog2]
      · intro a
        exact nomatch a
      · intro a
        exact nomatch a
      · intro a
        exact nomatch a
    · have herr : (⟨⟨2, Nat.prime_two⟩, 1, 1, one_pos, Or.inl rfl⟩ :
          OAI.NumberTheory.RankCircuits.Assembly.Return).error (⟨true, t ^ 3, η, hNpos, (fun h => by simp at h), hηpos, hηle, ⟨t ^ 12, hηint⟩⟩ : OAI.NumberTheory.RankCircuits.Assembly.Recipe)
          (fun _ => Real.pi / 2) = 0 := by
        simp only [Return.error, Nat.cast_one, mul_one, one_mul, sub_self,
          zero_div, zero_mul, add_zero]
        rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
        norm_num
      have htruele : m * Real.exp (-(2 * Real.log 2) / 2) ≤ m := by
        apply mul_le_of_le_one_right hmpos.le
        apply Real.exp_le_one_iff.mpr
        have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
        linarith only [hlog2]
      have hcostbound : ((⟨(⟨true, t ^ 3, η, hNpos, (fun h => by simp at h), hηpos, hηle, ⟨t ^ 12, hηint⟩⟩ : OAI.NumberTheory.RankCircuits.Assembly.Recipe), ⟨⟨2, Nat.prime_two⟩, 1, 1, one_pos, Or.inl rfl⟩,
      fun j => if j.2 then (⟨-(2 * Real.log 2), Real.sqrt 2 / 20,
        m * Real.exp (-(2 * Real.log 2) / 2), U, 1000 * (U + 1), 1, hℓpos, hℓle,
        mul_pos hmpos (Real.exp_pos _), hUpos, (by linarith only [hUpos]),
        Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip) else (⟨0, Real.sqrt 2 / 20, m,
        U, 1000 * (U + 1), 1, hℓpos, hℓle, hmpos, hUpos, (by linarith only [hUpos]),
        Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip),
      fun x => nomatch x⟩ : OAI.NumberTheory.RankCircuits.Assembly.Layout Unit Empty)).cost ≤ 1000000000 * m / U ∧
          (0 : ℝ) ≤ ((⟨(⟨true, t ^ 3, η, hNpos, (fun h => by simp at h), hηpos, hηle, ⟨t ^ 12, hηint⟩⟩ : OAI.NumberTheory.RankCircuits.Assembly.Recipe), ⟨⟨2, Nat.prime_two⟩, 1, 1, one_pos, Or.inl rfl⟩,
      fun j => if j.2 then (⟨-(2 * Real.log 2), Real.sqrt 2 / 20,
        m * Real.exp (-(2 * Real.log 2) / 2), U, 1000 * (U + 1), 1, hℓpos, hℓle,
        mul_pos hmpos (Real.exp_pos _), hUpos, (by linarith only [hUpos]),
        Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip) else (⟨0, Real.sqrt 2 / 20, m,
        U, 1000 * (U + 1), 1, hℓpos, hℓle, hmpos, hUpos, (by linarith only [hUpos]),
        Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip),
      fun x => nomatch x⟩ : OAI.NumberTheory.RankCircuits.Assembly.Layout Unit Empty)).cost := by
        unfold Layout.cost
        rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
        simp only [Fintype.sum_unique]
        show (⟨-(2 * Real.log 2), Real.sqrt 2 / 20, m * Real.exp (-(2 * Real.log 2) / 2), U, 1000 * (U + 1), 1, hℓpos, hℓle, mul_pos hmpos (Real.exp_pos _), hUpos, (by linarith only [hUpos]), Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip).cost (⟨true, t ^ 3, η, hNpos, (fun h => by simp at h), hηpos, hηle, ⟨t ^ 12, hηint⟩⟩ : OAI.NumberTheory.RankCircuits.Assembly.Recipe) + (⟨0, Real.sqrt 2 / 20, m, U, 1000 * (U + 1), 1, hℓpos, hℓle, hmpos, hUpos, (by linarith only [hUpos]), Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip).cost (⟨true, t ^ 3, η, hNpos, (fun h => by simp at h), hηpos, hηle, ⟨t ^ 12, hηint⟩⟩ : OAI.NumberTheory.RankCircuits.Assembly.Recipe) ≤
            1000000000 * m / U ∧
          (0 : ℝ) ≤ (⟨-(2 * Real.log 2), Real.sqrt 2 / 20, m * Real.exp (-(2 * Real.log 2) / 2), U, 1000 * (U + 1), 1, hℓpos, hℓle, mul_pos hmpos (Real.exp_pos _), hUpos, (by linarith only [hUpos]), Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip).cost (⟨true, t ^ 3, η, hNpos, (fun h => by simp at h), hηpos, hηle, ⟨t ^ 12, hηint⟩⟩ : OAI.NumberTheory.RankCircuits.Assembly.Recipe) + (⟨0, Real.sqrt 2 / 20, m, U, 1000 * (U + 1), 1, hℓpos, hℓle, hmpos, hUpos, (by linarith only [hUpos]), Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip).cost (⟨true, t ^ 3, η, hNpos, (fun h => by simp at h), hηpos, hηle, ⟨t ^ 12, hηint⟩⟩ : OAI.NumberTheory.RankCircuits.Assembly.Recipe)
        have htr := hslot (⟨true, t ^ 3, η, hNpos, (fun h => by simp at h), hηpos, hηle, ⟨t ^ 12, hηint⟩⟩ : OAI.NumberTheory.RankCircuits.Assembly.Recipe) (⟨-(2 * Real.log 2), Real.sqrt 2 / 20, m * Real.exp (-(2 * Real.log 2) / 2), U, 1000 * (U + 1), 1, hℓpos, hℓle, mul_pos hmpos (Real.exp_pos _), hUpos, (by linarith only [hUpos]), Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip) rfl rfl rfl rfl
          (mul_pos hmpos (Real.exp_pos _)) htruele rfl rfl
        have hf := hslot (⟨true, t ^ 3, η, hNpos, (fun h => by simp at h), hηpos, hηle, ⟨t ^ 12, hηint⟩⟩ : OAI.NumberTheory.RankCircuits.Assembly.Recipe) (⟨0, Real.sqrt 2 / 20, m, U, 1000 * (U + 1), 1, hℓpos, hℓle, hmpos, hUpos, (by linarith only [hUpos]), Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip) rfl rfl rfl rfl hmpos (le_refl m) rfl rfl
        constructor
        · have hsum := add_le_add htr.2 hf.2
          have heq : 500000000 * m / U + 500000000 * m / U =
              1000000000 * m / U := by ring
          linarith only [hsum, heq]
        · linarith only [hf.1, htr.1]
      have hmassbound : m / 40 ≤ ((⟨(⟨true, t ^ 3, η, hNpos, (fun h => by simp at h), hηpos, hηle, ⟨t ^ 12, hηint⟩⟩ : OAI.NumberTheory.RankCircuits.Assembly.Recipe), ⟨⟨2, Nat.prime_two⟩, 1, 1, one_pos, Or.inl rfl⟩,
      fun j => if j.2 then (⟨-(2 * Real.log 2), Real.sqrt 2 / 20,
        m * Real.exp (-(2 * Real.log 2) / 2), U, 1000 * (U + 1), 1, hℓpos, hℓle,
        mul_pos hmpos (Real.exp_pos _), hUpos, (by linarith only [hUpos]),
        Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip) else (⟨0, Real.sqrt 2 / 20, m,
        U, 1000 * (U + 1), 1, hℓpos, hℓle, hmpos, hUpos, (by linarith only [hUpos]),
        Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip),
      fun x => nomatch x⟩ : OAI.NumberTheory.RankCircuits.Assembly.Layout Unit Empty)).mass := by
        unfold Layout.mass
        rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
        simp only [Fintype.sum_unique]
        show m / 40 ≤ (⟨-(2 * Real.log 2), Real.sqrt 2 / 20, m * Real.exp (-(2 * Real.log 2) / 2), U, 1000 * (U + 1), 1, hℓpos, hℓle, mul_pos hmpos (Real.exp_pos _), hUpos, (by linarith only [hUpos]), Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip).mass + (⟨0, Real.sqrt 2 / 20, m, U, 1000 * (U + 1), 1, hℓpos, hℓle, hmpos, hUpos, (by linarith only [hUpos]), Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip).mass
        rw [hmassformula, hmassformula]
        have hexple : Real.exp (-(Real.sqrt 2 / 20)) ≤ 39 / 40 := by
          have h1 : Real.exp (-(Real.sqrt 2 / 20)) ≤ Real.exp (-(1 / 20 : ℝ)) := by
            apply Real.exp_le_exp.mpr
            linarith only [hℓge]
          have h2 : Real.exp (-(1 / 20 : ℝ)) = (Real.exp (1 / 20 : ℝ))⁻¹ := by
            rw [Real.exp_neg]
          have h3 : (21 : ℝ) / 20 ≤ Real.exp (1 / 20 : ℝ) := by
            have h4 := Real.add_one_le_exp (1 / 20 : ℝ)
            linarith only [h4]
          have h5 : (Real.exp (1 / 20 : ℝ))⁻¹ ≤ ((21 : ℝ) / 20)⁻¹ := by
            gcongr
          have h6 : ((21 : ℝ) / 20)⁻¹ ≤ 39 / 40 := by norm_num
          linarith only [h1, h2, h3, h5, h6]
        have hfalse : m / 40 ≤ m * (1 - Real.exp (-(Real.sqrt 2 / 20))) := by
          have h1 : (1 : ℝ) / 40 ≤ 1 - Real.exp (-(Real.sqrt 2 / 20)) := by
            linarith only [hexple]
          calc m / 40 = m * (1 / 40) := by ring
            _ ≤ m * (1 - Real.exp (-(Real.sqrt 2 / 20))) :=
              mul_le_mul_of_nonneg_left h1 hmpos.le
        have htrue : (0 : ℝ) ≤ m * Real.exp (-(2 * Real.log 2) / 2) *
            (1 - Real.exp (-(Real.sqrt 2 / 20))) := by
          have h1 : (0 : ℝ) ≤ 1 - Real.exp (-(Real.sqrt 2 / 20)) := by
            have h2 : Real.exp (-(Real.sqrt 2 / 20)) ≤ 1 := by
              apply Real.exp_le_one_iff.mpr
              linarith only [hℓpos]
            linarith only [h2]
          positivity
        linarith only [hfalse, htrue]
      have hRlt : |R| * (1000000000 * m / U) < m / 40 := by
        have h1 : |R| * 1000000000 / U < 1 / 40 := by
          rw [div_lt_iff₀ hUpos]
          have h2 : (0 : ℝ) ≤ |R| := abs_nonneg R
          nlinarith only [ht, h2]
        have h2 : |R| * (1000000000 * m / U) = m * (|R| * 1000000000 / U) := by
          field_simp
        rw [h2]
        calc m * (|R| * 1000000000 / U) < m * (1 / 40) :=
              mul_lt_mul_of_pos_left h1 hmpos
          _ = m / 40 := by ring
      show R * (((⟨(⟨true, t ^ 3, η, hNpos, (fun h => by simp at h), hηpos, hηle, ⟨t ^ 12, hηint⟩⟩ : OAI.NumberTheory.RankCircuits.Assembly.Recipe), ⟨⟨2, Nat.prime_two⟩, 1, 1, one_pos, Or.inl rfl⟩,
      fun j => if j.2 then (⟨-(2 * Real.log 2), Real.sqrt 2 / 20,
        m * Real.exp (-(2 * Real.log 2) / 2), U, 1000 * (U + 1), 1, hℓpos, hℓle,
        mul_pos hmpos (Real.exp_pos _), hUpos, (by linarith only [hUpos]),
        Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip) else (⟨0, Real.sqrt 2 / 20, m,
        U, 1000 * (U + 1), 1, hℓpos, hℓle, hmpos, hUpos, (by linarith only [hUpos]),
        Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip),
      fun x => nomatch x⟩ : OAI.NumberTheory.RankCircuits.Assembly.Layout Unit Empty)).cost +
        (⟨⟨2, Nat.prime_two⟩, 1, 1, one_pos, Or.inl rfl⟩ :
          OAI.NumberTheory.RankCircuits.Assembly.Return).error (⟨true, t ^ 3, η, hNpos, (fun h => by simp at h), hηpos, hηle, ⟨t ^ 12, hηint⟩⟩ : OAI.NumberTheory.RankCircuits.Assembly.Recipe)
          (fun _ => Real.pi / 2) * ((⟨(⟨true, t ^ 3, η, hNpos, (fun h => by simp at h), hηpos, hηle, ⟨t ^ 12, hηint⟩⟩ : OAI.NumberTheory.RankCircuits.Assembly.Recipe), ⟨⟨2, Nat.prime_two⟩, 1, 1, one_pos, Or.inl rfl⟩,
      fun j => if j.2 then (⟨-(2 * Real.log 2), Real.sqrt 2 / 20,
        m * Real.exp (-(2 * Real.log 2) / 2), U, 1000 * (U + 1), 1, hℓpos, hℓle,
        mul_pos hmpos (Real.exp_pos _), hUpos, (by linarith only [hUpos]),
        Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip) else (⟨0, Real.sqrt 2 / 20, m,
        U, 1000 * (U + 1), 1, hℓpos, hℓle, hmpos, hUpos, (by linarith only [hUpos]),
        Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip),
      fun x => nomatch x⟩ : OAI.NumberTheory.RankCircuits.Assembly.Layout Unit Empty)).cover) < ((⟨(⟨true, t ^ 3, η, hNpos, (fun h => by simp at h), hηpos, hηle, ⟨t ^ 12, hηint⟩⟩ : OAI.NumberTheory.RankCircuits.Assembly.Recipe), ⟨⟨2, Nat.prime_two⟩, 1, 1, one_pos, Or.inl rfl⟩,
      fun j => if j.2 then (⟨-(2 * Real.log 2), Real.sqrt 2 / 20,
        m * Real.exp (-(2 * Real.log 2) / 2), U, 1000 * (U + 1), 1, hℓpos, hℓle,
        mul_pos hmpos (Real.exp_pos _), hUpos, (by linarith only [hUpos]),
        Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip) else (⟨0, Real.sqrt 2 / 20, m,
        U, 1000 * (U + 1), 1, hℓpos, hℓle, hmpos, hUpos, (by linarith only [hUpos]),
        Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip),
      fun x => nomatch x⟩ : OAI.NumberTheory.RankCircuits.Assembly.Layout Unit Empty)).mass
      rw [herr, zero_mul, add_zero]
      calc R * ((⟨(⟨true, t ^ 3, η, hNpos, (fun h => by simp at h), hηpos, hηle, ⟨t ^ 12, hηint⟩⟩ : OAI.NumberTheory.RankCircuits.Assembly.Recipe), ⟨⟨2, Nat.prime_two⟩, 1, 1, one_pos, Or.inl rfl⟩,
      fun j => if j.2 then (⟨-(2 * Real.log 2), Real.sqrt 2 / 20,
        m * Real.exp (-(2 * Real.log 2) / 2), U, 1000 * (U + 1), 1, hℓpos, hℓle,
        mul_pos hmpos (Real.exp_pos _), hUpos, (by linarith only [hUpos]),
        Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip) else (⟨0, Real.sqrt 2 / 20, m,
        U, 1000 * (U + 1), 1, hℓpos, hℓle, hmpos, hUpos, (by linarith only [hUpos]),
        Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip),
      fun x => nomatch x⟩ : OAI.NumberTheory.RankCircuits.Assembly.Layout Unit Empty)).cost ≤ |R| * ((⟨(⟨true, t ^ 3, η, hNpos, (fun h => by simp at h), hηpos, hηle, ⟨t ^ 12, hηint⟩⟩ : OAI.NumberTheory.RankCircuits.Assembly.Recipe), ⟨⟨2, Nat.prime_two⟩, 1, 1, one_pos, Or.inl rfl⟩,
      fun j => if j.2 then (⟨-(2 * Real.log 2), Real.sqrt 2 / 20,
        m * Real.exp (-(2 * Real.log 2) / 2), U, 1000 * (U + 1), 1, hℓpos, hℓle,
        mul_pos hmpos (Real.exp_pos _), hUpos, (by linarith only [hUpos]),
        Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip) else (⟨0, Real.sqrt 2 / 20, m,
        U, 1000 * (U + 1), 1, hℓpos, hℓle, hmpos, hUpos, (by linarith only [hUpos]),
        Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip),
      fun x => nomatch x⟩ : OAI.NumberTheory.RankCircuits.Assembly.Layout Unit Empty)).cost :=
            mul_le_mul_of_nonneg_right (le_abs_self R) hcostbound.2
        _ ≤ |R| * (1000000000 * m / U) :=
            mul_le_mul_of_nonneg_left hcostbound.1 (abs_nonneg R)
        _ < m / 40 := hRlt
        _ ≤ ((⟨(⟨true, t ^ 3, η, hNpos, (fun h => by simp at h), hηpos, hηle, ⟨t ^ 12, hηint⟩⟩ : OAI.NumberTheory.RankCircuits.Assembly.Recipe), ⟨⟨2, Nat.prime_two⟩, 1, 1, one_pos, Or.inl rfl⟩,
      fun j => if j.2 then (⟨-(2 * Real.log 2), Real.sqrt 2 / 20,
        m * Real.exp (-(2 * Real.log 2) / 2), U, 1000 * (U + 1), 1, hℓpos, hℓle,
        mul_pos hmpos (Real.exp_pos _), hUpos, (by linarith only [hUpos]),
        Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip) else (⟨0, Real.sqrt 2 / 20, m,
        U, 1000 * (U + 1), 1, hℓpos, hℓle, hmpos, hUpos, (by linarith only [hUpos]),
        Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip),
      fun x => nomatch x⟩ : OAI.NumberTheory.RankCircuits.Assembly.Layout Unit Empty)).mass := hmassbound
  refine ⟨hmain, ?_⟩
  rintro ⟨K, hK⟩
  obtain ⟨L, hlegal, -, hlt⟩ := hmain K
  have hle := hK L hlegal
  linarith only [hlt, hle]

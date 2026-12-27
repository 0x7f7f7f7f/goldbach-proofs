import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout

noncomputable section

open OAI.NumberTheory.RankCircuits.Assembly

theorem Conjectures.Bsd.ClosureHwLegalNoUniformDenominator : (∀ ε : ℝ, 0 < ε → ∃ L : OAI.NumberTheory.RankCircuits.Assembly.Layout Unit Empty, L.Legal Set.univ ∧ L.d.rank = true ∧ L.cost + L.ret.error L.d (fun _ => Real.pi / 2) * L.cover < ε) ∧ ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ L : OAI.NumberTheory.RankCircuits.Assembly.Layout Unit Empty, L.Legal Set.univ → δ ≤ L.cost + L.ret.error L.d (fun _ => Real.pi / 2) * L.cover := by
  have hmain : ∀ ε : ℝ, 0 < ε → ∃ L : OAI.NumberTheory.RankCircuits.Assembly.Layout Unit Empty, L.Legal Set.univ ∧
      L.d.rank = true ∧
      L.cost + L.ret.error L.d (fun _ => Real.pi / 2) * L.cover < ε := by
    intro ε hε
    obtain ⟨D, hD⟩ := exists_nat_gt (9000000 / ε + 1)
    set η : ℝ := (2 * (D : ℝ) + 10)⁻¹ with hηdef
    have hDnn : (0 : ℝ) ≤ (D : ℝ) := by positivity
    have hηpos : 0 < η := by
      rw [hηdef]
      positivity
    have hηle : η ≤ 1 / 10 := by
      rw [hηdef, show (1 : ℝ) / 10 = (10 : ℝ)⁻¹ by norm_num]
      gcongr
      linarith only [hDnn]
    have hℓpos : (0 : ℝ) < Real.sqrt 2 / 20 := by
      have h1 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      positivity
    have hℓle : Real.sqrt 2 / 20 ≤ 1 / 10 := by
      have hsqrt2 : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      linarith only [hsqrt2]
    have hslot : ∀ (d : OAI.NumberTheory.RankCircuits.Assembly.Recipe) (q : OAI.NumberTheory.RankCircuits.Assembly.Strip), d.N = 1 → d.η = η →
        d.rank = true → q.ℓ = Real.sqrt 2 / 20 → 0 < q.m → q.m ≤ η →
        q.b = 2000 → q.C = 1 → q.cost d ≤ 9000000 * η := by
      intro d q hdN hdη hdrank hℓ hmpos hmη hb hC
      have hcosteq : q.cost d =
          (Real.sqrt 2 / 20) * (2000 * q.m) ^ 2 *
            Real.log (2 / (η * (Real.sqrt 2 / 20))) +
          (Real.sqrt 2 / 20) * q.m * 2000 *
            (2000 + ((1 + 1 : ℝ) ^ 2)⁻¹ + Real.sqrt η) + η ^ 2 := by
        simp only [Strip.cost, Strip.diag, Strip.lin, Strip.taxLog, Strip.tail,
          Recipe.fee, hdN, hdη, hdrank, hℓ, hb, hC]
        norm_num
      have hargpos : (0 : ℝ) < 2 / (η * (Real.sqrt 2 / 20)) := by positivity
      have harg1 : (1 : ℝ) ≤ 2 / (η * (Real.sqrt 2 / 20)) := by
        rw [le_div_iff₀ (mul_pos hηpos hℓpos)]
        have hprod : η * (Real.sqrt 2 / 20) ≤ (1 / 10) * (1 / 10) :=
          mul_le_mul hηle hℓle hℓpos.le (by norm_num)
        linarith only [hprod]
      have hlognn : 0 ≤ Real.log (2 / (η * (Real.sqrt 2 / 20))) :=
        Real.log_nonneg harg1
      have hlogle : Real.log (2 / (η * (Real.sqrt 2 / 20))) ≤
          2 / (η * (Real.sqrt 2 / 20)) :=
        le_trans (Real.log_le_sub_one_of_pos hargpos) (by linarith only [hargpos])
      have hdiag : (Real.sqrt 2 / 20) * (2000 * q.m) ^ 2 *
            Real.log (2 / (η * (Real.sqrt 2 / 20))) ≤ 8000000 * η := by
        calc (Real.sqrt 2 / 20) * (2000 * q.m) ^ 2 *
              Real.log (2 / (η * (Real.sqrt 2 / 20)))
            ≤ (Real.sqrt 2 / 20) * (2000 * η) ^ 2 *
              (2 / (η * (Real.sqrt 2 / 20))) := by
              apply mul_le_mul _ hlogle hlognn (by positivity)
              apply mul_le_mul_of_nonneg_left _ hℓpos.le
              apply pow_le_pow_left₀ (by positivity) _ 2
              linarith only [hmη]
          _ = 8000000 * η := by
              field_simp
              ring
      have hsqrtη : Real.sqrt η ≤ 1 :=
        Real.sqrt_le_one.mpr (by linarith only [hηle])
      have hlin : (Real.sqrt 2 / 20) * q.m * 2000 *
            (2000 + ((1 + 1 : ℝ) ^ 2)⁻¹ + Real.sqrt η) ≤ 500000 * η := by
        have hbracket : 2000 + ((1 + 1 : ℝ) ^ 2)⁻¹ + Real.sqrt η ≤ 2002 := by
          norm_num
          linarith only [hsqrtη]
        have hfactor : (Real.sqrt 2 / 20) * q.m * 2000 ≤ 200 * η := by
          have h1 : (Real.sqrt 2 / 20) * q.m ≤ (1 / 10) * η :=
            mul_le_mul hℓle hmη hmpos.le (by norm_num)
          linarith only [h1]
        calc (Real.sqrt 2 / 20) * q.m * 2000 *
              (2000 + ((1 + 1 : ℝ) ^ 2)⁻¹ + Real.sqrt η)
            ≤ (200 * η) * 2002 :=
              mul_le_mul hfactor hbracket (by positivity)
                (by positivity)
          _ ≤ 500000 * η := by linarith only [hηpos]
      have hfee : η ^ 2 ≤ η / 10 := by
        nlinarith only [hηpos, hηle]
      rw [hcosteq]
      linarith only [hdiag, hlin, hfee, hηpos]
    have hDε : 18000000 < ε * (2 * (D : ℝ) + 10) := by
      have hmul := mul_lt_mul_of_pos_left hD hε
      rw [mul_add, mul_div_cancel₀ _ hε.ne'] at hmul
      linarith only [hmul, hε]
    have hηbound : 18000000 * η < ε := by
      rw [hηdef, mul_inv_lt_iff₀ (by linarith only [hDnn] : (0 : ℝ) < 2 * (D : ℝ) + 10)]
      linarith only [hDε]
    refine ⟨⟨(⟨true, 1, η, le_refl 1, (fun h => by simp at h), hηpos, hηle,
        ⟨D + 5, (by rw [hηdef]; congr 1; push_cast; ring)⟩⟩ :
        OAI.NumberTheory.RankCircuits.Assembly.Recipe), ⟨⟨2, Nat.prime_two⟩, 1, 1, one_pos, Or.inl rfl⟩,
      fun j => if j.2 then (⟨-(2 * Real.log 2), Real.sqrt 2 / 20,
        η * Real.exp (-(2 * Real.log 2) / 2), 1, 2000, 1, hℓpos, hℓle,
        mul_pos hηpos (Real.exp_pos _), one_pos, (by norm_num),
        Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip) else (⟨0, Real.sqrt 2 / 20, η,
        1, 2000, 1, hℓpos, hℓle, hηpos, one_pos, (by norm_num),
        Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip),
      fun x => nomatch x⟩, ?_, rfl, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact Set.mem_univ _
      · intro i
        refine ⟨?_, rfl, ?_, rfl, rfl, ?_⟩
        · show -(2 * Real.log 2) = 0 - 2 * (1 : ℝ) * Real.log 2
          ring
        · show η * Real.exp (-(2 * Real.log 2) / 2) =
            η * Real.exp (-(2 * (1 : ℝ) * Real.log 2) / 2)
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
          OAI.NumberTheory.RankCircuits.Assembly.Return).error
          (⟨true, 1, η, le_refl 1, (fun h => by simp at h), hηpos, hηle,
            ⟨D + 5, (by rw [hηdef]; congr 1; push_cast; ring)⟩⟩ : OAI.NumberTheory.RankCircuits.Assembly.Recipe)
          (fun _ => Real.pi / 2) = 0 := by
        simp only [Return.error, Nat.cast_one, mul_one, one_mul, sub_self,
          zero_div, zero_mul, add_zero]
        rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
        norm_num
      have hcostle : (⟨(⟨true, 1, η, le_refl 1, (fun h => by simp at h), hηpos, hηle,
            ⟨D + 5, (by rw [hηdef]; congr 1; push_cast; ring)⟩⟩ :
            OAI.NumberTheory.RankCircuits.Assembly.Recipe), ⟨⟨2, Nat.prime_two⟩, 1, 1, one_pos, Or.inl rfl⟩,
          fun j => if j.2 then (⟨-(2 * Real.log 2), Real.sqrt 2 / 20,
            η * Real.exp (-(2 * Real.log 2) / 2), 1, 2000, 1, hℓpos, hℓle,
            mul_pos hηpos (Real.exp_pos _), one_pos, (by norm_num),
            Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip) else (⟨0, Real.sqrt 2 / 20, η,
            1, 2000, 1, hℓpos, hℓle, hηpos, one_pos, (by norm_num),
            Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip),
          fun x => nomatch x⟩ : OAI.NumberTheory.RankCircuits.Assembly.Layout Unit Empty).cost ≤
          18000000 * η := by
        unfold Layout.cost
        rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
        have htrue : η * Real.exp (-(2 * Real.log 2) / 2) ≤ η := by
          apply mul_le_of_le_one_right hηpos.le
          apply Real.exp_le_one_iff.mpr
          have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
          linarith only [hlog2]
        simp only [Fintype.sum_unique]
        refine le_trans (add_le_add (b := 9000000 * η) (d := 9000000 * η) ?_ ?_)
          (by linarith only [hηpos])
        · exact hslot _ _ rfl rfl rfl rfl (mul_pos hηpos (Real.exp_pos _)) htrue
            rfl rfl
        · exact hslot _ _ rfl rfl rfl rfl hηpos (le_refl η) rfl rfl
      show (⟨(⟨true, 1, η, le_refl 1, (fun h => by simp at h), hηpos, hηle,
            ⟨D + 5, (by rw [hηdef]; congr 1; push_cast; ring)⟩⟩ :
            OAI.NumberTheory.RankCircuits.Assembly.Recipe), ⟨⟨2, Nat.prime_two⟩, 1, 1, one_pos, Or.inl rfl⟩,
          fun j => if j.2 then (⟨-(2 * Real.log 2), Real.sqrt 2 / 20,
            η * Real.exp (-(2 * Real.log 2) / 2), 1, 2000, 1, hℓpos, hℓle,
            mul_pos hηpos (Real.exp_pos _), one_pos, (by norm_num),
            Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip) else (⟨0, Real.sqrt 2 / 20, η,
            1, 2000, 1, hℓpos, hℓle, hηpos, one_pos, (by norm_num),
            Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip),
          fun x => nomatch x⟩ : OAI.NumberTheory.RankCircuits.Assembly.Layout Unit Empty).cost +
        (⟨⟨2, Nat.prime_two⟩, 1, 1, one_pos, Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Return).error
          (⟨true, 1, η, le_refl 1, (fun h => by simp at h), hηpos, hηle,
            ⟨D + 5, (by rw [hηdef]; congr 1; push_cast; ring)⟩⟩ : OAI.NumberTheory.RankCircuits.Assembly.Recipe)
          (fun _ => Real.pi / 2) *
        (⟨(⟨true, 1, η, le_refl 1, (fun h => by simp at h), hηpos, hηle,
            ⟨D + 5, (by rw [hηdef]; congr 1; push_cast; ring)⟩⟩ :
            OAI.NumberTheory.RankCircuits.Assembly.Recipe), ⟨⟨2, Nat.prime_two⟩, 1, 1, one_pos, Or.inl rfl⟩,
          fun j => if j.2 then (⟨-(2 * Real.log 2), Real.sqrt 2 / 20,
            η * Real.exp (-(2 * Real.log 2) / 2), 1, 2000, 1, hℓpos, hℓle,
            mul_pos hηpos (Real.exp_pos _), one_pos, (by norm_num),
            Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip) else (⟨0, Real.sqrt 2 / 20, η,
            1, 2000, 1, hℓpos, hℓle, hηpos, one_pos, (by norm_num),
            Or.inl rfl⟩ : OAI.NumberTheory.RankCircuits.Assembly.Strip),
          fun x => nomatch x⟩ : OAI.NumberTheory.RankCircuits.Assembly.Layout Unit Empty).cover < ε
      rw [herr, zero_mul, add_zero]
      linarith only [hcostle, hηbound]
  refine ⟨hmain, ?_⟩
  rintro ⟨δ, hδpos, hδ⟩
  obtain ⟨L, hlegal, -, hlt⟩ := hmain δ hδpos
  exact absurd (hδ L hlegal) (not_le.mpr hlt)

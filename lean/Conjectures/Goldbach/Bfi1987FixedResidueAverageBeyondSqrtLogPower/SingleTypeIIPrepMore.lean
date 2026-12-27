import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleSeparation
-- SPDX-License-Identifier: Apache-2.0

/- Single-modulus specialization of the following Apache-2.0 modules
by Goldbach Proofs contributors
Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TypeIIPrep
-/

namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
variable [band : Band]

theorem sg_vaughan_two_var_separated_le
    (B₀ : ℕ) (a : ℤ) (A c₂ : ℝ) (hA : 0 < A) (hc2 : 0 < c₂) :
    let C_K : ℕ := ⌈2 * A + (2 : ℝ) ^ (4 * B₀ + 6) + 300⌉₊
    ∃ C_err : ℝ, 0 < C_err ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ U_sc L_sc M_sc C_box : ℝ) (L' U' : ℕ) (f_U f_L β : ℕ → ℂ),
        x₀ ≤ x → 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) →
        1 ≤ U_sc → x ^ ((1 : ℝ) / 10) ≤ L_sc → 1 ≤ M_sc →
        U_sc * L_sc * M_sc ≤ c₂ * x →
        1 ≤ L' → 0 ≤ C_box →
        (∀ u ∈ dyadicIoc U_sc, ∀ ℓ ∈ dyadicIoc L_sc, ∀ m ∈ dyadicIoc M_sc,
          ‖f_U u * f_L ℓ * β m‖ ≤ ((u * ℓ * m).divisors.card : ℝ) ^ B₀) →
        (∀ (U₁ U₂ L₁ L₂ M₁ M₂ : ℕ),
          ⌊U_sc⌋₊ < U₁ → U₂ ≤ ⌊2 * U_sc⌋₊ →
          ⌊L_sc⌋₊ < L₁ → L₂ ≤ ⌊2 * L_sc⌋₊ →
          ⌊M_sc⌋₊ < M₁ → M₂ ≤ ⌊2 * M_sc⌋₊ →
          ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖∑ u ∈ Finset.Icc U₁ U₂, ∑ ℓ ∈ Finset.Icc L₁ L₂, ∑ m ∈ Finset.Icc M₁ M₂,
                f_U u * f_L ℓ * β m * apWeightC a (q₁ * q₂) (u * ℓ * m)‖ ≤
            C_box * x / (Real.log x) ^ (A + (3 * C_K : ℝ))) →
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ u ∈ dyadicIoc U_sc, ∑ ℓ ∈ dyadicIoc L_sc, ∑ m ∈ dyadicIoc M_sc,
              if u * ℓ ∈ Finset.Icc L' U' then f_U u * f_L ℓ * β m * apWeightC a (q₁ * q₂) (u * ℓ * m) else 0‖ ≤
          (C_err + C_box) * x / (Real.log x) ^ A := by
  intro C_K
  obtain ⟨C_err, hCerrPos, x₁, hx1_16, hSep⟩ := sg_separation_monomial_apC (r := 3) B₀ 60 a A c₂ hA hc2
  have hEv : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ C_K ≤ x ^ ((1 : ℝ) / 10) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (C_K : ℝ) (by norm_num : (0 : ℝ) < 1 / 10)).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [ho, eventually_ge_atTop (16 : ℝ)] with x hx hx16
    have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
    simpa only [Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg (pow_nonneg hlogPos.le C_K),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _), one_mul] using hx
  obtain ⟨x₂, hx₂⟩ := eventually_atTop.mp hEv
  refine ⟨C_err, hCerrPos, max x₁ x₂, hx1_16.trans (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ U_sc L_sc M_sc C_box L' U' f_U f_L β hx hQ1 hQ2 hQ34 hU1 hL10 hM1 hProd hL'1 hCboxNn hBd hBox
  have hx1 : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx16 : 16 ≤ x := hx1_16.trans hx1
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hL1 : 1 ≤ L_sc := (Real.one_le_rpow (by linarith) (by norm_num)).trans hL10
  let N : Fin 3 → ℝ := ![U_sc, L_sc, M_sc]
  let cUp : MonomialConstraint 3 := ⟨![1, 1, 0], (U' : ℝ), false, 1, by norm_num⟩
  let cLo : MonomialConstraint 3 := ⟨![-1, -1, 0], ((L' : ℝ))⁻¹, false, 1, by norm_num⟩
  let constraints : List (MonomialConstraint 3) := [cUp, cLo]
  let α : (Fin 3 → ℕ) → ℂ := fun n => f_U (n 0) * f_L (n 1) * β (n 2)
  have hN1 : ∀ i : Fin 3, 1 ≤ N i := fun i => by fin_cases i <;> assumption
  have hNprod : (∏ i : Fin 3, N i) ≤ c₂ * x := by
    simpa [N, Fin.prod_univ_three] using hProd
  have hWsum : (constraints.map MonomialConstraint.sepWidth).sum ≤ 60 := by
    have h1 : cUp.sepWidth ≤ 30 := by
      dsimp [MonomialConstraint.sepWidth, cUp]
      simp [Fin.sum_univ_three]
      norm_num
    have h2 : cLo.sepWidth ≤ 30 := by
      dsimp [MonomialConstraint.sepWidth, cLo]
      simp [Fin.sum_univ_three]
      norm_num
    dsimp [constraints]; simp; omega
  have hPivot : ∀ c ∈ constraints, (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ N c.pivot := by
    intro c hc
    have hKle : (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ L_sc :=
      (Nat.floor_le (by positivity)).trans ((hx₂ x ((le_max_right _ _).trans hx)).trans hL10)
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hKle
    · rcases List.mem_singleton.mp hc' with rfl; exact hKle
  have hαBd : ∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin 3, n i).divisors.card : ℝ) ^ B₀ := fun n hn => by
    have h0 : n 0 ∈ dyadicIoc U_sc := Fintype.mem_piFinset.mp hn 0
    have h1 : n 1 ∈ dyadicIoc L_sc := Fintype.mem_piFinset.mp hn 1
    have h2 : n 2 ∈ dyadicIoc M_sc := Fintype.mem_piFinset.mp hn 2
    simpa [α, Fin.prod_univ_three] using hBd (n 0) h0 (n 1) h1 (n 2) h2

  have hHoldsIff : ∀ n ∈ dyadicBox N, (∀ c ∈ constraints, c.holds n) ↔ n 0 * n 1 ∈ Finset.Icc L' U' := by
    intro n hn
    have hn0pos : (0 : ℝ) < (n 0 : ℝ) := by
      have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 0)).1; exact_mod_cast (show 0 < n 0 by omega)
    have hn1pos : (0 : ℝ) < (n 1 : ℝ) := by
      have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 1)).1; exact_mod_cast (show 0 < n 1 by omega)
    have hUp : cUp.holds n ↔ n 0 * n 1 ≤ U' := by
      dsimp [MonomialConstraint.holds, cUp]
      simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Real.rpow_one, Real.rpow_zero, mul_one]
      exact_mod_cast Iff.rfl
    have hLo : cLo.holds n ↔ L' ≤ n 0 * n 1 := by
      dsimp [MonomialConstraint.holds, cLo]
      simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Real.rpow_neg_one, Real.rpow_zero, mul_one, ← mul_inv]
      rw [inv_le_inv₀ (mul_pos hn0pos hn1pos) (by exact_mod_cast hL'1)]
      exact_mod_cast Iff.rfl
    simp only [constraints, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Finset.mem_Icc, hUp, hLo]
    exact and_comm
  have hSumBox : ∀ q : ℕ,
      (∑ u ∈ dyadicIoc U_sc, ∑ ℓ ∈ dyadicIoc L_sc, ∑ m ∈ dyadicIoc M_sc,
        if u * ℓ ∈ Finset.Icc L' U' then f_U u * f_L ℓ * β m * apWeightC a q (u * ℓ * m) else 0) =
      ∑ n ∈ (dyadicBox N).filter (fun n => ∀ c ∈ constraints, c.holds n),
        α n * apWeightC a q (∏ i : Fin 3, n i) := fun q => by
    rw [Finset.sum_filter]
    let e : (ℕ × ℕ) × ℕ ≃ (Fin 3 → ℕ) :=
      { toFun := fun t => ![t.1.1, t.1.2, t.2]
        invFun := fun n => ((n 0, n 1), n 2)
        left_inv := fun ⟨⟨u, ℓ⟩, m⟩ => rfl
        right_inv := fun n => by ext i; fin_cases i <;> rfl }
    have hEqProd : (∑ u ∈ dyadicIoc U_sc, ∑ ℓ ∈ dyadicIoc L_sc, ∑ m ∈ dyadicIoc M_sc,
        if u * ℓ ∈ Finset.Icc L' U' then f_U u * f_L ℓ * β m * apWeightC a q (u * ℓ * m) else 0) =
        ∑ t ∈ (dyadicIoc U_sc ×ˢ dyadicIoc L_sc) ×ˢ dyadicIoc M_sc,
          if t.1.1 * t.1.2 ∈ Finset.Icc L' U' then f_U t.1.1 * f_L t.1.2 * β t.2 * apWeightC a q (t.1.1 * t.1.2 * t.2) else 0 := by
      rw [Finset.sum_product, Finset.sum_product]
    rw [hEqProd]
    refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
    · intro t ht
      obtain ⟨h12, hm⟩ := Finset.mem_product.mp ht
      obtain ⟨hu, hℓ⟩ := Finset.mem_product.mp h12
      exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
    · intro n hn
      refine ⟨e.symm n, Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mp hn 0, Fintype.mem_piFinset.mp hn 1⟩, Fintype.mem_piFinset.mp hn 2⟩, e.apply_symm_apply n⟩
    · intro t ht
      have hmem : e.toFun t ∈ dyadicBox N := by
        obtain ⟨h12, hm⟩ := Finset.mem_product.mp ht
        obtain ⟨hu, hℓ⟩ := Finset.mem_product.mp h12
        exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
      have hiff := hHoldsIff (e.toFun t) hmem
      simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.prod_univ_three, α] at hiff ⊢
      simp only [hiff]
  have hSepRes := hSep x Q₁ Q₂ N constraints α hx1 hQ1 hQ2 hQ34 hN1 hNprod hWsum hPivot hαBd
  simp_rw [hSumBox]
  refine hSepRes.trans ?_
  let K : ℕ := ⌊(Real.log x) ^ C_K⌋₊
  have hK1 : 1 ≤ K := Nat.le_floor (one_le_pow₀ (by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]))
  have hEachJ : ∀ j ∈ (Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
      (∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i)‖) ≤
      C_box * x / (Real.log x) ^ (A + (3 * C_K : ℝ)) := by
    intro j hj
    have hjG := (Finset.mem_filter.mp hj).1
    have hj0 : j 0 < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp hjG 0)
    have hj1 : j 1 < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp hjG 1)
    have hj2 : j 2 < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp hjG 2)
    let lo : Fin 3 → ℕ := fun i => ⌊N i⌋₊ + j i * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K + 1
    let hi : Fin 3 → ℕ := fun i => ⌊N i⌋₊ + (j i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K
    have hIocEq : ∀ i : Fin 3, subIoc ⌊N i⌋₊ ⌊2 * N i⌋₊ K (j i) = Finset.Icc (lo i) (hi i) := fun i => by
      ext u; simp only [subIoc, lo, hi, Finset.mem_Ioc, Finset.mem_Icc]; omega
    have hHiLe : ∀ i : Fin 3, hi i ≤ ⌊2 * N i⌋₊ := fun i => by
      have hji : j i < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp hjG i)
      have h1 : (j i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K ≤ ⌊2 * N i⌋₊ - ⌊N i⌋₊ :=
        (Nat.div_le_div_right (Nat.mul_le_mul_right _ hji)).trans_eq (Nat.mul_div_cancel_left _ (by omega))
      have h2 : ⌊N i⌋₊ ≤ ⌊2 * N i⌋₊ := Nat.floor_mono (by linarith [hN1 i])
      dsimp [hi]; omega
    have hSubEq : ∀ q : ℕ,
        (∑ n ∈ subBox N K j, α n * apWeightC a q (∏ i : Fin 3, n i)) =
        ∑ u ∈ Finset.Icc (lo 0) (hi 0), ∑ ℓ ∈ Finset.Icc (lo 1) (hi 1), ∑ m ∈ Finset.Icc (lo 2) (hi 2),
          f_U u * f_L ℓ * β m * apWeightC a q (u * ℓ * m) := fun q => by
      let e : (ℕ × ℕ) × ℕ ≃ (Fin 3 → ℕ) :=
        { toFun := fun t => ![t.1.1, t.1.2, t.2]
          invFun := fun n => ((n 0, n 1), n 2)
          left_inv := fun ⟨⟨u, ℓ⟩, m⟩ => rfl
          right_inv := fun n => by ext i; fin_cases i <;> rfl }
      have hEqProd :
          (∑ u ∈ Finset.Icc (lo 0) (hi 0), ∑ ℓ ∈ Finset.Icc (lo 1) (hi 1), ∑ m ∈ Finset.Icc (lo 2) (hi 2),
            f_U u * f_L ℓ * β m * apWeightC a q (u * ℓ * m)) =
          ∑ t ∈ (Finset.Icc (lo 0) (hi 0) ×ˢ Finset.Icc (lo 1) (hi 1)) ×ˢ Finset.Icc (lo 2) (hi 2),
            f_U t.1.1 * f_L t.1.2 * β t.2 * apWeightC a q (t.1.1 * t.1.2 * t.2) := by
        rw [Finset.sum_product, Finset.sum_product]
      symm
      rw [hEqProd]
      refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
      · intro t ht
        obtain ⟨h12, hm⟩ := Finset.mem_product.mp ht
        obtain ⟨hu, hℓ⟩ := Finset.mem_product.mp h12
        exact Fintype.mem_piFinset.mpr fun i => by rw [hIocEq i]; fin_cases i <;> assumption
      · intro n hn
        refine ⟨e.symm n, Finset.mem_product.mpr ⟨Finset.mem_product.mpr ?_, ?_⟩, e.apply_symm_apply n⟩
        · exact ⟨by simpa [e, hIocEq 0] using Fintype.mem_piFinset.mp hn 0,
                 by simpa [e, hIocEq 1] using Fintype.mem_piFinset.mp hn 1⟩
        · simpa [e, hIocEq 2] using Fintype.mem_piFinset.mp hn 2
      · intro t _
        simp [e, α, Fin.prod_univ_three]
    simp_rw [hSubEq]
    exact hBox (lo 0) (hi 0) (lo 1) (hi 1) (lo 2) (hi 2)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 0)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 1)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 2)
  have hCardG : (((Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) ≤ (Real.log x) ^ (3 * C_K) := by
    have hc : ((Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card ≤ K ^ 3 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Fintype.card_piFinset])
    calc
      _ ≤ (K : ℝ) ^ 3 := by exact_mod_cast hc
      _ ≤ ((Real.log x) ^ C_K) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg K) (Nat.floor_le (by positivity)) 3
      _ = (Real.log x) ^ (3 * C_K) := by rw [← pow_mul, mul_comm]
  have hSumGood :
      (∑ j ∈ (Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
          (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i)‖) ≤
      C_box * x / (Real.log x) ^ A := by
    calc
      _ ≤ ∑ _j ∈ (Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
            (C_box * x / (Real.log x) ^ (A + (3 * C_K : ℝ))) := Finset.sum_le_sum hEachJ
      _ = (((Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) *
          (C_box * x / (Real.log x) ^ (A + (3 * C_K : ℝ))) := by simp
      _ ≤ (Real.log x) ^ (3 * C_K) * (C_box * x / (Real.log x) ^ (A + (3 * C_K : ℝ))) :=
        mul_le_mul_of_nonneg_right hCardG (by positivity)
      _ = C_box * x / (Real.log x) ^ A := by
        rw [Real.rpow_add hlogPos, show (3 : ℝ) * (C_K : ℝ) = ((3 * C_K : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos (3 * C_K)).ne']
  linarith only [hSumGood, show
    C_err * x / (Real.log x) ^ A + C_box * x / (Real.log x) ^ A =
    (C_err + C_box) * x / (Real.log x) ^ A by ring]

theorem sg_vaughan_three_var_separated_le
    (B₀ : ℕ) (a : ℤ) (A c₂ : ℝ) (hA : 0 < A) (hc2 : 0 < c₂) :
    let C_K : ℕ := ⌈2 * A + (2 : ℝ) ^ (4 * B₀ + 8) + 300⌉₊
    ∃ C_err : ℝ, 0 < C_err ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ D_sc K_sc L_sc M_sc C_box : ℝ) (L' U' : ℕ) (f_D f_K f_L β : ℕ → ℂ),
        x₀ ≤ x → 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) →
        1 ≤ D_sc → x ^ ((1 : ℝ) / 10) ≤ K_sc → 1 ≤ L_sc → 1 ≤ M_sc →
        D_sc * K_sc * L_sc * M_sc ≤ c₂ * x →
        1 ≤ L' → 0 ≤ C_box →
        (∀ d ∈ dyadicIoc D_sc, ∀ k ∈ dyadicIoc K_sc, ∀ ℓ ∈ dyadicIoc L_sc, ∀ m ∈ dyadicIoc M_sc,
          ‖f_D d * f_K k * f_L ℓ * β m‖ ≤ ((d * k * ℓ * m).divisors.card : ℝ) ^ B₀) →
        (∀ (D₁ D₂ K₁ K₂ L₁ L₂ M₁ M₂ : ℕ),
          ⌊D_sc⌋₊ < D₁ → D₂ ≤ ⌊2 * D_sc⌋₊ →
          ⌊K_sc⌋₊ < K₁ → K₂ ≤ ⌊2 * K_sc⌋₊ →
          ⌊L_sc⌋₊ < L₁ → L₂ ≤ ⌊2 * L_sc⌋₊ →
          ⌊M_sc⌋₊ < M₁ → M₂ ≤ ⌊2 * M_sc⌋₊ →
          ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖∑ d ∈ Finset.Icc D₁ D₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ ℓ ∈ Finset.Icc L₁ L₂, ∑ m ∈ Finset.Icc M₁ M₂,
                f_D d * f_K k * f_L ℓ * β m * apWeightC a (q₁ * q₂) (d * k * ℓ * m)‖ ≤
            C_box * x / (Real.log x) ^ (A + (4 * C_K : ℝ))) →
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d ∈ dyadicIoc D_sc, ∑ k ∈ dyadicIoc K_sc, ∑ ℓ ∈ dyadicIoc L_sc, ∑ m ∈ dyadicIoc M_sc,
              if d * k * ℓ ∈ Finset.Icc L' U' then f_D d * f_K k * f_L ℓ * β m * apWeightC a (q₁ * q₂) (d * k * ℓ * m) else 0‖ ≤
          (C_err + C_box) * x / (Real.log x) ^ A := by
  intro C_K
  obtain ⟨C_err, hCerrPos, x₁, hx1_16, hSep⟩ := sg_separation_monomial_apC (r := 4) B₀ 84 a A c₂ hA hc2
  have hEv : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ C_K ≤ x ^ ((1 : ℝ) / 10) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (C_K : ℝ) (by norm_num : (0 : ℝ) < 1 / 10)).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [ho, eventually_ge_atTop (16 : ℝ)] with x hx hx16
    have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
    simpa only [Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg (pow_nonneg hlogPos.le C_K),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _), one_mul] using hx
  obtain ⟨x₂, hx₂⟩ := eventually_atTop.mp hEv
  refine ⟨C_err, hCerrPos, max x₁ x₂, hx1_16.trans (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ D_sc K_sc L_sc M_sc C_box L' U' f_D f_K f_L β hx hQ1 hQ2 hQ34 hD1 hK10 hL1 hM1 hProd hL'1 hCboxNn hBd hBox
  have hx1 : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx16 : 16 ≤ x := hx1_16.trans hx1
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hK1 : 1 ≤ K_sc := (Real.one_le_rpow (by linarith) (by norm_num)).trans hK10
  let N : Fin 4 → ℝ := ![D_sc, K_sc, L_sc, M_sc]
  let cUp : MonomialConstraint 4 := ⟨![1, 1, 1, 0], (U' : ℝ), false, 1, by norm_num⟩
  let cLo : MonomialConstraint 4 := ⟨![-1, -1, -1, 0], ((L' : ℝ))⁻¹, false, 1, by norm_num⟩
  let constraints : List (MonomialConstraint 4) := [cUp, cLo]
  let α : (Fin 4 → ℕ) → ℂ := fun n => f_D (n 0) * f_K (n 1) * f_L (n 2) * β (n 3)
  have hN1 : ∀ i : Fin 4, 1 ≤ N i := fun i => by fin_cases i <;> assumption
  have hNprod : (∏ i : Fin 4, N i) ≤ c₂ * x := by
    simpa [N, Fin.prod_univ_four] using hProd
  have hWsum : (constraints.map MonomialConstraint.sepWidth).sum ≤ 84 := by
    have h1 : cUp.sepWidth ≤ 42 := by
      dsimp [MonomialConstraint.sepWidth, cUp]; simp [Fin.sum_univ_four]; norm_num
    have h2 : cLo.sepWidth ≤ 42 := by
      dsimp [MonomialConstraint.sepWidth, cLo]; simp [Fin.sum_univ_four]; norm_num
    dsimp [constraints]; simp; omega
  have hPivot : ∀ c ∈ constraints, (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ N c.pivot := by
    intro c hc
    have hKle : (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ K_sc :=
      (Nat.floor_le (by positivity)).trans ((hx₂ x ((le_max_right _ _).trans hx)).trans hK10)
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hKle
    · rcases List.mem_singleton.mp hc' with rfl; exact hKle
  have hαBd : ∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin 4, n i).divisors.card : ℝ) ^ B₀ := fun n hn => by
    simpa [α, Fin.prod_univ_four] using hBd (n 0) (Fintype.mem_piFinset.mp hn 0)
      (n 1) (Fintype.mem_piFinset.mp hn 1) (n 2) (Fintype.mem_piFinset.mp hn 2) (n 3) (Fintype.mem_piFinset.mp hn 3)
  have hHoldsIff : ∀ n ∈ dyadicBox N, (∀ c ∈ constraints, c.holds n) ↔ n 0 * n 1 * n 2 ∈ Finset.Icc L' U' := by
    intro n hn
    have h0pos : (0 : ℝ) < (n 0 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 0)).1; exact_mod_cast (show 0 < n 0 by omega)
    have h1pos : (0 : ℝ) < (n 1 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 1)).1; exact_mod_cast (show 0 < n 1 by omega)
    have h2pos : (0 : ℝ) < (n 2 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 2)).1; exact_mod_cast (show 0 < n 2 by omega)
    have hUp : cUp.holds n ↔ n 0 * n 1 * n 2 ≤ U' := by
      dsimp [MonomialConstraint.holds, cUp]
      simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Real.rpow_one, Real.rpow_zero, mul_one]
      exact_mod_cast Iff.rfl
    have hLo : cLo.holds n ↔ L' ≤ n 0 * n 1 * n 2 := by
      dsimp [MonomialConstraint.holds, cLo]
      simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Real.rpow_neg_one, Real.rpow_zero, mul_one, ← mul_inv]
      rw [inv_le_inv₀ (mul_pos (mul_pos h0pos h1pos) h2pos) (by exact_mod_cast hL'1)]
      exact_mod_cast Iff.rfl
    simp only [constraints, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Finset.mem_Icc, hUp, hLo]
    exact and_comm
  have hSumBox : ∀ q : ℕ,
      (∑ d ∈ dyadicIoc D_sc, ∑ k ∈ dyadicIoc K_sc, ∑ ℓ ∈ dyadicIoc L_sc, ∑ m ∈ dyadicIoc M_sc,
        if d * k * ℓ ∈ Finset.Icc L' U' then f_D d * f_K k * f_L ℓ * β m * apWeightC a q (d * k * ℓ * m) else 0) =
      ∑ n ∈ (dyadicBox N).filter (fun n => ∀ c ∈ constraints, c.holds n),
        α n * apWeightC a q (∏ i : Fin 4, n i) := fun q => by
    rw [Finset.sum_filter]
    let e : ((ℕ × ℕ) × ℕ) × ℕ ≃ (Fin 4 → ℕ) :=
      { toFun := fun t => ![t.1.1.1, t.1.1.2, t.1.2, t.2]
        invFun := fun n => (((n 0, n 1), n 2), n 3)
        left_inv := fun ⟨⟨⟨d, k⟩, ℓ⟩, m⟩ => rfl
        right_inv := fun n => by ext i; fin_cases i <;> rfl }
    have hEqProd : (∑ d ∈ dyadicIoc D_sc, ∑ k ∈ dyadicIoc K_sc, ∑ ℓ ∈ dyadicIoc L_sc, ∑ m ∈ dyadicIoc M_sc,
        if d * k * ℓ ∈ Finset.Icc L' U' then f_D d * f_K k * f_L ℓ * β m * apWeightC a q (d * k * ℓ * m) else 0) =
        ∑ t ∈ ((dyadicIoc D_sc ×ˢ dyadicIoc K_sc) ×ˢ dyadicIoc L_sc) ×ˢ dyadicIoc M_sc,
          if t.1.1.1 * t.1.1.2 * t.1.2 ∈ Finset.Icc L' U'
          then f_D t.1.1.1 * f_K t.1.1.2 * f_L t.1.2 * β t.2 * apWeightC a q (t.1.1.1 * t.1.1.2 * t.1.2 * t.2) else 0 := by
      rw [Finset.sum_product, Finset.sum_product, Finset.sum_product]
    rw [hEqProd]
    refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
    · intro t ht
      obtain ⟨h123, hm⟩ := Finset.mem_product.mp ht
      obtain ⟨h12, hℓ⟩ := Finset.mem_product.mp h123
      obtain ⟨hd, hk⟩ := Finset.mem_product.mp h12
      exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
    · intro n hn
      refine ⟨e.symm n, Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mp hn 0, Fintype.mem_piFinset.mp hn 1⟩, Fintype.mem_piFinset.mp hn 2⟩,
        Fintype.mem_piFinset.mp hn 3⟩, e.apply_symm_apply n⟩
    · intro t ht
      have hmem : e.toFun t ∈ dyadicBox N := by
        obtain ⟨h123, hm⟩ := Finset.mem_product.mp ht
        obtain ⟨h12, hℓ⟩ := Finset.mem_product.mp h123
        obtain ⟨hd, hk⟩ := Finset.mem_product.mp h12
        exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
      have hiff := hHoldsIff (e.toFun t) hmem
      simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.prod_univ_four, α] at hiff ⊢
      simp only [hiff]
  have hSepRes := hSep x Q₁ Q₂ N constraints α hx1 hQ1 hQ2 hQ34 hN1 hNprod hWsum hPivot hαBd
  simp_rw [hSumBox]
  refine hSepRes.trans ?_
  let K : ℕ := ⌊(Real.log x) ^ C_K⌋₊
  have hK1' : 1 ≤ K := Nat.le_floor (one_le_pow₀ (by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]))
  have hEachJ : ∀ j ∈ (Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
      (∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i)‖) ≤
      C_box * x / (Real.log x) ^ (A + (4 * C_K : ℝ)) := by
    intro j hj
    have hjG := (Finset.mem_filter.mp hj).1
    let lo : Fin 4 → ℕ := fun i => ⌊N i⌋₊ + j i * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K + 1
    let hi : Fin 4 → ℕ := fun i => ⌊N i⌋₊ + (j i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K
    have hIocEq : ∀ i : Fin 4, subIoc ⌊N i⌋₊ ⌊2 * N i⌋₊ K (j i) = Finset.Icc (lo i) (hi i) := fun i => by
      ext u; simp only [subIoc, lo, hi, Finset.mem_Ioc, Finset.mem_Icc]; omega
    have hHiLe : ∀ i : Fin 4, hi i ≤ ⌊2 * N i⌋₊ := fun i => by
      have hji : j i < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp hjG i)
      have h1 : (j i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K ≤ ⌊2 * N i⌋₊ - ⌊N i⌋₊ :=
        (Nat.div_le_div_right (Nat.mul_le_mul_right _ hji)).trans_eq (Nat.mul_div_cancel_left _ (by omega))
      have h2 : ⌊N i⌋₊ ≤ ⌊2 * N i⌋₊ := Nat.floor_mono (by linarith [hN1 i])
      dsimp [hi]; omega
    have hSubEq : ∀ q : ℕ,
        (∑ n ∈ subBox N K j, α n * apWeightC a q (∏ i : Fin 4, n i)) =
        ∑ d ∈ Finset.Icc (lo 0) (hi 0), ∑ k ∈ Finset.Icc (lo 1) (hi 1),
          ∑ ℓ ∈ Finset.Icc (lo 2) (hi 2), ∑ m ∈ Finset.Icc (lo 3) (hi 3),
            f_D d * f_K k * f_L ℓ * β m * apWeightC a q (d * k * ℓ * m) := fun q => by
      let e : ((ℕ × ℕ) × ℕ) × ℕ ≃ (Fin 4 → ℕ) :=
        { toFun := fun t => ![t.1.1.1, t.1.1.2, t.1.2, t.2]
          invFun := fun n => (((n 0, n 1), n 2), n 3)
          left_inv := fun ⟨⟨⟨d, k⟩, ℓ⟩, m⟩ => rfl
          right_inv := fun n => by ext i; fin_cases i <;> rfl }
      have hEqProd :
          (∑ d ∈ Finset.Icc (lo 0) (hi 0), ∑ k ∈ Finset.Icc (lo 1) (hi 1),
            ∑ ℓ ∈ Finset.Icc (lo 2) (hi 2), ∑ m ∈ Finset.Icc (lo 3) (hi 3),
              f_D d * f_K k * f_L ℓ * β m * apWeightC a q (d * k * ℓ * m)) =
          ∑ t ∈ ((Finset.Icc (lo 0) (hi 0) ×ˢ Finset.Icc (lo 1) (hi 1)) ×ˢ Finset.Icc (lo 2) (hi 2)) ×ˢ Finset.Icc (lo 3) (hi 3),
            f_D t.1.1.1 * f_K t.1.1.2 * f_L t.1.2 * β t.2 * apWeightC a q (t.1.1.1 * t.1.1.2 * t.1.2 * t.2) := by
        rw [Finset.sum_product, Finset.sum_product, Finset.sum_product]
      symm
      rw [hEqProd]
      refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
      · intro t ht
        obtain ⟨h123, hm⟩ := Finset.mem_product.mp ht
        obtain ⟨h12, hℓ⟩ := Finset.mem_product.mp h123
        obtain ⟨hd, hk⟩ := Finset.mem_product.mp h12
        exact Fintype.mem_piFinset.mpr fun i => by rw [hIocEq i]; fin_cases i <;> assumption
      · intro n hn
        refine ⟨e.symm n, Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ?_, ?_⟩, ?_⟩, e.apply_symm_apply n⟩
        · exact ⟨by simpa [e, hIocEq 0] using Fintype.mem_piFinset.mp hn 0,
                 by simpa [e, hIocEq 1] using Fintype.mem_piFinset.mp hn 1⟩
        · simpa [e, hIocEq 2] using Fintype.mem_piFinset.mp hn 2
        · simpa [e, hIocEq 3] using Fintype.mem_piFinset.mp hn 3
      · intro t _; simp [e, α, Fin.prod_univ_four]
    simp_rw [hSubEq]
    exact hBox (lo 0) (hi 0) (lo 1) (hi 1) (lo 2) (hi 2) (lo 3) (hi 3)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 0)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 1)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 2)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 3)
  have hCardG : (((Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) ≤ (Real.log x) ^ (4 * C_K) := by
    have hc : ((Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card ≤ K ^ 4 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Fintype.card_piFinset])
    calc
      _ ≤ (K : ℝ) ^ 4 := by exact_mod_cast hc
      _ ≤ ((Real.log x) ^ C_K) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg K) (Nat.floor_le (by positivity)) 4
      _ = (Real.log x) ^ (4 * C_K) := by rw [← pow_mul, mul_comm]
  have hSumGood :
      (∑ j ∈ (Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
          (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i)‖) ≤
      C_box * x / (Real.log x) ^ A := by
    calc
      _ ≤ ∑ _j ∈ (Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
            (C_box * x / (Real.log x) ^ (A + (4 * C_K : ℝ))) := Finset.sum_le_sum hEachJ
      _ = (((Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) *
          (C_box * x / (Real.log x) ^ (A + (4 * C_K : ℝ))) := by simp
      _ ≤ (Real.log x) ^ (4 * C_K) * (C_box * x / (Real.log x) ^ (A + (4 * C_K : ℝ))) :=
        mul_le_mul_of_nonneg_right hCardG (by positivity)
      _ = C_box * x / (Real.log x) ^ A := by
        rw [Real.rpow_add hlogPos, show (4 : ℝ) * (C_K : ℝ) = ((4 * C_K : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos (4 * C_K)).ne']
  linarith only [hSumGood, show
    C_err * x / (Real.log x) ^ A + C_box * x / (Real.log x) ^ A =
    (C_err + C_box) * x / (Real.log x) ^ A by ring]

end
end Conjectures.Goldbach.Maynard11over21.Single

import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleSieveAsymptotic
import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleThreePrimes
-- SPDX-License-Identifier: Apache-2.0

/- Single-modulus specialization of the following Apache-2.0 modules
by Goldbach Proofs contributors
Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DecompositionPart1
-/

namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
variable [band : Band]

lemma sg26_isRoughGe_floor_succ_iff_isRoughGt {z : ℝ} (hz : 0 ≤ z) (m : ℕ) :
    IsRoughGe (((⌊z⌋₊ + 1 : ℕ) : ℝ)) m ↔ IsRoughGt z m := by
  constructor
  · intro h p hp hpm
    have h1 : ⌊z⌋₊ + 1 ≤ p := by exact_mod_cast h p hp hpm
    exact (Nat.lt_floor_add_one z).trans_le (by exact_mod_cast h1)
  · intro h p hp hpm
    have h1 : ⌊z⌋₊ < p := (Nat.floor_lt hz).mpr (h p hp hpm)
    exact_mod_cast h1

lemma sg26_dec_prod_rpow_ite_one {r : ℕ} (a : Fin r) (c : ℝ) (n : Fin r → ℕ) :
    (∏ i : Fin r, (n i : ℝ) ^ (if i = a then c else (0 : ℝ))) = (n a : ℝ) ^ c := by
  rw [Finset.prod_eq_single a]
  · simp
  · intro i _ hia; simp [hia]
  · intro ha; exact absurd (Finset.mem_univ a) ha

def sg26_dcVarGt {r : ℕ} (a : Fin r) (B : ℝ) : MonomialConstraint r :=
  ⟨fun i => if i = a then -1 else 0, B⁻¹, true, a, by simp⟩

lemma sg26_dcVarGt_holds {r : ℕ} (a : Fin r) {B : ℝ} (hB : 0 < B) {n : Fin r → ℕ} (hna : 0 < n a) :
    (sg26_dcVarGt a B).holds n ↔ B < (n a : ℝ) := by
  dsimp [MonomialConstraint.holds, sg26_dcVarGt]
  rw [sg26_dec_prod_rpow_ite_one, Real.rpow_neg_one, inv_lt_inv₀ (by exact_mod_cast hna) hB]

lemma sg26_dc_sum_abs_one {r : ℕ} (a : Fin r) (c : ℝ) :
    (∑ i : Fin r, |if i = a then c else (0 : ℝ)|) = |c| := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro i _ hia; simp [hia]
  · intro ha; exact absurd (Finset.mem_univ a) ha

lemma sg26_dcVarGt_sepWidth {r : ℕ} (a : Fin r) (B : ℝ) : (sg26_dcVarGt a B).sepWidth ≤ 20 := by
  dsimp [MonomialConstraint.sepWidth, sg26_dcVarGt]; rw [sg26_dc_sum_abs_one]; norm_num

lemma sg26_dec_nat_log2_add_one_le {x : ℝ} (hx16 : 16 ≤ x) :
    ((Nat.log 2 ⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ 4 * Real.log x := by
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hPow : ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) ≤ x :=
    (Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by have : 16 ≤ ⌊x⌋₊ := Nat.le_floor hx16; omega))).trans (Nat.floor_le hxPos.le)
  have hLog : (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log 2 ≤ Real.log x := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ)) hPow
    simpa [Real.log_pow] using h1
  have hLog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  push_cast; nlinarith only [hLog, hLog2, hlogGe2]

lemma sg26_dec_Icc_subset_biUnion_dyadicIoc {z : ℝ} (hz : 1 ≤ z) (M : ℕ) :
    Finset.Icc (⌊z⌋₊ + 1) M ⊆ (Finset.range (Nat.log 2 M + 1)).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * z)) := by
  rw [← Ioc_pow2_eq_biUnion_dyadicIoc (by linarith only [hz])]
  intro n hn
  obtain ⟨hnLo, hnHi⟩ := Finset.mem_Icc.mp hn
  have hMlt : (M : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 M + 1) * z := by
    have h1 : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) M
    have h2 : (M : ℝ) ≤ ((2 ^ (Nat.log 2 M + 1) : ℕ) : ℝ) := by exact_mod_cast h1.le
    push_cast at h2
    exact h2.trans (le_mul_of_one_le_right (by positivity) hz)
  exact Finset.mem_Ioc.mpr ⟨by omega, hnHi.trans (Nat.le_floor hMlt)⟩

lemma sg_h5Decomposition_dec_prime_tuple_dyadic_le
    {J : ℕ} {a : ℤ} {A C_box x Q₁ Q₂ : ℝ} {z : Fin J → ℝ}
    {constraints : List (MonomialConstraint J)}
    (hx16 : 16 ≤ x) (hCboxNn : 0 ≤ C_box) (hz1 : ∀ i : Fin J, 1 ≤ z i)
    (hBox : ∀ (k : Fin J → ℕ),
      let P : Fin J → ℝ := fun i => (2 : ℝ) ^ (k i) * z i
      (∃ n₀ ∈ dyadicBox P, (∀ i, (n₀ i).Prime) ∧ (∀ i, n₀ i ≤ ⌊x⌋₊) ∧ ∀ c ∈ constraints, c.holds n₀) →
      ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ (dyadicBox P).filter (fun n => (∀ i, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
            apWeightC a (q₁ * q₂) (∏ i : Fin J, n i)‖ ≤
        C_box * x / (Real.log x) ^ (A + (J : ℝ)))
    (hSubX : ∀ n : Fin J → ℕ, (∀ i, (n i).Prime) → (∀ c ∈ constraints, c.holds n) → ∀ i, n i ≤ ⌊x⌋₊) :
    ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ n ∈ (Fintype.piFinset fun i : Fin J => (Finset.Icc (⌊z i⌋₊ + 1) ⌊x⌋₊).filter Nat.Prime).filter
              (fun n => ∀ c ∈ constraints, c.holds n),
            apWeightC a (q₁ * q₂) (∏ i : Fin J, n i)‖ ≤
      ((4 : ℝ) ^ J * C_box) * x / (Real.log x) ^ A := by
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  let Kx : ℕ := Nat.log 2 ⌊x⌋₊ + 1
  let Kgrid : Finset (Fin J → ℕ) := Fintype.piFinset fun _ : Fin J => Finset.range Kx
  have hSplit : ∀ q : ℕ,
      (∑ n ∈ (Fintype.piFinset fun i : Fin J => (Finset.Icc (⌊z i⌋₊ + 1) ⌊x⌋₊).filter Nat.Prime).filter
          (fun n => ∀ c ∈ constraints, c.holds n),
        apWeightC a q (∏ i : Fin J, n i)) =
      ∑ k ∈ Kgrid,
        ∑ n ∈ (dyadicBox (fun i => (2 : ℝ) ^ (k i) * z i)).filter
            (fun n => (∀ i, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
          apWeightC a q (∏ i : Fin J, n i) := fun q => by
    have hDisj : Set.PairwiseDisjoint (Kgrid : Set (Fin J → ℕ))
        (fun k => (dyadicBox (fun i => (2 : ℝ) ^ (k i) * z i)).filter
          (fun n => (∀ i, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n)) := by
      intro k₁ hk₁ k₂ hk₂ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro n h1 h2
      have hEx : ∃ i : Fin J, k₁ i ≠ k₂ i := by by_contra hAll; push Not at hAll; exact hne (funext hAll)
      obtain ⟨i, hi⟩ := hEx
      have hD := pairwiseDisjoint_dyadicIoc_pow2 (R := z i) (by linarith only [hz1 i]) Kx
        (Fintype.mem_piFinset.mp hk₁ i) (Fintype.mem_piFinset.mp hk₂ i) hi
      exact Finset.disjoint_left.mp hD
        (Fintype.mem_piFinset.mp (Finset.mem_filter.mp h1).1 i)
        (Fintype.mem_piFinset.mp (Finset.mem_filter.mp h2).1 i)
    rw [← Finset.sum_biUnion hDisj]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_biUnion, Kgrid, dyadicBox]
    constructor
    · rintro ⟨hIcc, hC⟩
      have hAllPr : ∀ i : Fin J, (n i).Prime := fun i => (hIcc i).2
      have hExK : ∀ i : Fin J, ∃ ki ∈ Finset.range Kx, n i ∈ dyadicIoc ((2 : ℝ) ^ ki * z i) := fun i =>
        Finset.mem_biUnion.mp (sg26_dec_Icc_subset_biUnion_dyadicIoc (hz1 i) ⌊x⌋₊ (hIcc i).1)
      refine ⟨fun i => (hExK i).choose, fun i => (hExK i).choose_spec.1,
        fun i => (hExK i).choose_spec.2, hAllPr, hC⟩
    · rintro ⟨k, _, hBoxN, hAllPr, hC⟩
      refine ⟨fun i => ⟨Finset.mem_Icc.mpr ⟨?_, hSubX n hAllPr hC i⟩, hAllPr i⟩, hC⟩
      have hZle : ⌊z i⌋₊ ≤ ⌊(2 : ℝ) ^ (k i) * z i⌋₊ :=
        Nat.floor_mono (le_mul_of_one_le_left (by linarith only [hz1 i]) (one_le_pow₀ (by norm_num)))
      have hLt := (Finset.mem_Ioc.mp (hBoxN i)).1
      omega
  simp_rw [hSplit]
  have hEachK : ∀ k ∈ Kgrid,
      (∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ (dyadicBox (fun i => (2 : ℝ) ^ (k i) * z i)).filter
              (fun n => (∀ i, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
            apWeightC a (q₁ * q₂) (∏ i : Fin J, n i)‖) ≤
      C_box * x / (Real.log x) ^ (A + (J : ℝ)) := fun k _ => by
    let S_k := (dyadicBox (fun i => (2 : ℝ) ^ (k i) * z i)).filter
      (fun n => (∀ i, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n)
    by_cases hNon : S_k.Nonempty
    · obtain ⟨n₀, hn0⟩ := hNon
      obtain ⟨hn0B, hn0P, hn0C⟩ := Finset.mem_filter.mp hn0
      exact hBox k ⟨n₀, hn0B, hn0P, hSubX n₀ hn0P hn0C, hn0C⟩
    · have hEmp : S_k = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNon
      simp only [S_k] at hEmp; simp only [hEmp, Finset.sum_empty, norm_zero, Finset.sum_const_zero]
      exact div_nonneg (mul_nonneg hCboxNn hxPos.le) (Real.rpow_nonneg hlogPos.le _)
  have hTri := Finset.sum_le_sum (s := (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) fun q₁ _ =>
    Finset.sum_le_sum (s := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)) fun q₂ _ =>
      norm_sum_le Kgrid (fun k =>
        ∑ n ∈ (dyadicBox (fun i => (2 : ℝ) ^ (k i) * z i)).filter
            (fun n => (∀ i, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
          apWeightC a (q₁ * q₂) (∏ i : Fin J, n i))
  have hSw :
      (∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ∑ k ∈ Kgrid,
            ‖∑ n ∈ (dyadicBox (fun i => (2 : ℝ) ^ (k i) * z i)).filter
                (fun n => (∀ i, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
              apWeightC a (q₁ * q₂) (∏ i : Fin J, n i)‖) =
      ∑ k ∈ Kgrid,
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ (dyadicBox (fun i => (2 : ℝ) ^ (k i) * z i)).filter
                (fun n => (∀ i, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
              apWeightC a (q₁ * q₂) (∏ i : Fin J, n i)‖ := by
    calc _ = ∑ q₁ ∈ _, ∑ k ∈ Kgrid, ∑ q₂ ∈ _, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hCard : (Kgrid.card : ℝ) ≤ (4 : ℝ) ^ J * (Real.log x) ^ J := by
    have hc : Kgrid.card = Kx ^ J := by simp [Kgrid, Fintype.card_piFinset]
    rw [hc, Nat.cast_pow, ← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg Kx) (sg26_dec_nat_log2_add_one_le hx16) J
  calc _ ≤ ∑ k ∈ Kgrid, (C_box * x / (Real.log x) ^ (A + (J : ℝ))) :=
        (hTri.trans_eq hSw).trans (Finset.sum_le_sum hEachK)
    _ = (Kgrid.card : ℝ) * (C_box * x / (Real.log x) ^ (A + (J : ℝ))) := by simp
    _ ≤ ((4 : ℝ) ^ J * (Real.log x) ^ J) * (C_box * x / (Real.log x) ^ (A + (J : ℝ))) :=
        mul_le_mul_of_nonneg_right hCard (div_nonneg (mul_nonneg hCboxNn hxPos.le) (Real.rpow_nonneg hlogPos.le _))
    _ = ((4 : ℝ) ^ J * C_box) * x / (Real.log x) ^ A := by
        rw [Real.rpow_add hlogPos, Real.rpow_natCast]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos J).ne']

lemma sg_h5Decomposition_dec_sieveAsymp_dyadic_le
    {r : ℕ} {a : ℤ} {ε A C_box x Q₁ Q₂ : ℝ} {L U : ℕ}
    {constraints : List (MonomialConstraint r)}
    (hx16 : 16 ≤ x) (hε : 0 < ε) (hCboxNn : 0 ≤ C_box) (hUleX : U ≤ ⌊x⌋₊)
    (hBox : ∀ (k : Fin r → ℕ),
      let P : Fin r → ℝ := fun i => (2 : ℝ) ^ (k i) * z1Param x ε
      (∃ p₀ ∈ dyadicBox P, (∀ i, (p₀ i).Prime) ∧ (∀ i, p₀ i ≤ ⌊x⌋₊) ∧ ∀ c ∈ constraints, c.holds p₀) →
      ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ p ∈ (dyadicBox P).filter (fun p => (∀ i, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p),
            ∑ m ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L U ∧ IsRoughGt (z1Param x ε) m),
              apWeightC a (q₁ * q₂) ((∏ i : Fin r, p i) * m)‖ ≤
        C_box * x / (Real.log x) ^ (A + (r : ℝ)))
    (hSubX : ∀ p : Fin r → ℕ, (∀ i, (p i).Prime) → (∀ c ∈ constraints, c.holds p) → ∀ i, p i ≤ ⌊x⌋₊) :
    ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ p ∈ (Fintype.piFinset fun _ : Fin r => (Finset.Icc (⌊z1Param x ε⌋₊ + 1) ⌊x⌋₊).filter Nat.Prime).filter
              (fun p => ∀ c ∈ constraints, c.holds p),
            sieveSGe L U (∏ i : Fin r, p i) (⌊z1Param x ε⌋₊ + 1) (apWeightC a (q₁ * q₂))‖ ≤
      ((4 : ℝ) ^ r * C_box) * x / (Real.log x) ^ A := by
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hZ1ge1 : 1 ≤ z1Param x ε := Real.one_le_rpow (by linarith only [hx16]) (by have := (internalEps_props hε).1; positivity)
  have hSieveEq : ∀ (q : ℕ) (p : Fin r → ℕ), (∀ i, (p i).Prime) →
      sieveSGe L U (∏ i : Fin r, p i) (⌊z1Param x ε⌋₊ + 1) (apWeightC a q) =
      ∑ m ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L U ∧ IsRoughGt (z1Param x ε) m),
        apWeightC a q ((∏ i : Fin r, p i) * m) := fun q p hpPr => by
    dsimp [sieveSGe]
    have hd1 : 1 ≤ ∏ i : Fin r, p i := Finset.one_le_prod fun i _ => (hpPr i).one_le
    have hUle2x : U ≤ ⌊2 * x⌋₊ := hUleX.trans (Nat.floor_mono (by linarith only [hxPos]))
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc, sg26_isRoughGe_floor_succ_iff_isRoughGt (by linarith only [hZ1ge1])]
    constructor
    · rintro ⟨⟨hm1, hmU⟩, hLU, hR⟩; exact ⟨⟨hm1, hmU.trans hUle2x⟩, hLU, hR⟩
    · rintro ⟨⟨hm1, _⟩, ⟨hL, hU⟩, hR⟩
      exact ⟨⟨hm1, (Nat.le_mul_of_pos_left m hd1).trans hU⟩, ⟨hL, hU⟩, hR⟩
  let Kx : ℕ := Nat.log 2 ⌊x⌋₊ + 1
  let Kgrid : Finset (Fin r → ℕ) := Fintype.piFinset fun _ : Fin r => Finset.range Kx
  have hSplit : ∀ q : ℕ,
      (∑ p ∈ (Fintype.piFinset fun _ : Fin r => (Finset.Icc (⌊z1Param x ε⌋₊ + 1) ⌊x⌋₊).filter Nat.Prime).filter
          (fun p => ∀ c ∈ constraints, c.holds p),
        sieveSGe L U (∏ i : Fin r, p i) (⌊z1Param x ε⌋₊ + 1) (apWeightC a q)) =
      ∑ k ∈ Kgrid,
        ∑ p ∈ (dyadicBox (fun i => (2 : ℝ) ^ (k i) * z1Param x ε)).filter
            (fun p => (∀ i, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p),
          ∑ m ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L U ∧ IsRoughGt (z1Param x ε) m),
            apWeightC a q ((∏ i : Fin r, p i) * m) := fun q => by
    have hDisj : Set.PairwiseDisjoint (Kgrid : Set (Fin r → ℕ))
        (fun k => (dyadicBox (fun i => (2 : ℝ) ^ (k i) * z1Param x ε)).filter
          (fun p => (∀ i, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p)) := by
      intro k₁ hk₁ k₂ hk₂ hne
      dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
      have hEx : ∃ i : Fin r, k₁ i ≠ k₂ i := by by_contra hAll; push Not at hAll; exact hne (funext hAll)
      obtain ⟨i, hi⟩ := hEx
      have hD := pairwiseDisjoint_dyadicIoc_pow2 (R := z1Param x ε) (by linarith only [hZ1ge1]) Kx
        (Fintype.mem_piFinset.mp hk₁ i) (Fintype.mem_piFinset.mp hk₂ i) hi
      exact Finset.disjoint_left.mp hD
        (Fintype.mem_piFinset.mp (Finset.mem_filter.mp h1).1 i)
        (Fintype.mem_piFinset.mp (Finset.mem_filter.mp h2).1 i)
    rw [← Finset.sum_biUnion hDisj]
    have hSetEq :
        (Fintype.piFinset fun _ : Fin r => (Finset.Icc (⌊z1Param x ε⌋₊ + 1) ⌊x⌋₊).filter Nat.Prime).filter
            (fun p => ∀ c ∈ constraints, c.holds p) =
        Kgrid.biUnion (fun k => (dyadicBox (fun i => (2 : ℝ) ^ (k i) * z1Param x ε)).filter
          (fun p => (∀ i, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p)) := by
      ext p
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_biUnion, Kgrid, dyadicBox]
      constructor
      · rintro ⟨hIcc, hC⟩
        have hAllPr : ∀ i : Fin r, (p i).Prime := fun i => (hIcc i).2
        have hExK : ∀ i : Fin r, ∃ ki ∈ Finset.range Kx, p i ∈ dyadicIoc ((2 : ℝ) ^ ki * z1Param x ε) := fun i =>
          Finset.mem_biUnion.mp (sg26_dec_Icc_subset_biUnion_dyadicIoc hZ1ge1 ⌊x⌋₊ (hIcc i).1)
        refine ⟨fun i => (hExK i).choose, fun i => (hExK i).choose_spec.1,
          fun i => (hExK i).choose_spec.2, hAllPr, hC⟩
      · rintro ⟨k, _, hBoxP, hAllPr, hC⟩
        refine ⟨fun i => ⟨Finset.mem_Icc.mpr ⟨?_, hSubX p hAllPr hC i⟩, hAllPr i⟩, hC⟩
        have hZle : ⌊z1Param x ε⌋₊ ≤ ⌊(2 : ℝ) ^ (k i) * z1Param x ε⌋₊ :=
          Nat.floor_mono (le_mul_of_one_le_left (by linarith only [hZ1ge1]) (one_le_pow₀ (by norm_num)))
        have hLt := (Finset.mem_Ioc.mp (hBoxP i)).1
        omega
    exact Finset.sum_congr hSetEq fun p hp =>
      hSieveEq q p (by obtain ⟨_, _, hk⟩ := Finset.mem_biUnion.mp hp; exact (Finset.mem_filter.mp hk).2.1)
  simp_rw [hSplit]
  have hEachK : ∀ k ∈ Kgrid,
      (∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ p ∈ (dyadicBox (fun i => (2 : ℝ) ^ (k i) * z1Param x ε)).filter
              (fun p => (∀ i, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p),
            ∑ m ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L U ∧ IsRoughGt (z1Param x ε) m),
              apWeightC a (q₁ * q₂) ((∏ i : Fin r, p i) * m)‖) ≤
      C_box * x / (Real.log x) ^ (A + (r : ℝ)) := fun k _ => by
    let S_k := (dyadicBox (fun i => (2 : ℝ) ^ (k i) * z1Param x ε)).filter
      (fun p => (∀ i, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p)
    by_cases hNon : S_k.Nonempty
    · obtain ⟨p₀, hp0⟩ := hNon
      obtain ⟨hp0B, hp0P, hp0C⟩ := Finset.mem_filter.mp hp0
      exact hBox k ⟨p₀, hp0B, hp0P, hSubX p₀ hp0P hp0C, hp0C⟩
    · have hEmp : S_k = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNon
      simp only [S_k] at hEmp; simp only [hEmp, Finset.sum_empty, norm_zero, Finset.sum_const_zero]
      exact div_nonneg (mul_nonneg hCboxNn hxPos.le) (Real.rpow_nonneg hlogPos.le _)
  have hTri := Finset.sum_le_sum (s := (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) fun q₁ _ =>
    Finset.sum_le_sum (s := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)) fun q₂ _ =>
      norm_sum_le Kgrid (fun k =>
        ∑ p ∈ (dyadicBox (fun i => (2 : ℝ) ^ (k i) * z1Param x ε)).filter
            (fun p => (∀ i, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p),
          ∑ m ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L U ∧ IsRoughGt (z1Param x ε) m),
            apWeightC a (q₁ * q₂) ((∏ i : Fin r, p i) * m))
  have hSw :
      (∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ∑ k ∈ Kgrid,
            ‖∑ p ∈ (dyadicBox (fun i => (2 : ℝ) ^ (k i) * z1Param x ε)).filter
                (fun p => (∀ i, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p),
              ∑ m ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L U ∧ IsRoughGt (z1Param x ε) m),
                apWeightC a (q₁ * q₂) ((∏ i : Fin r, p i) * m)‖) =
      ∑ k ∈ Kgrid,
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ p ∈ (dyadicBox (fun i => (2 : ℝ) ^ (k i) * z1Param x ε)).filter
                (fun p => (∀ i, (p i).Prime) ∧ ∀ c ∈ constraints, c.holds p),
              ∑ m ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun m => (∏ i : Fin r, p i) * m ∈ Finset.Icc L U ∧ IsRoughGt (z1Param x ε) m),
                apWeightC a (q₁ * q₂) ((∏ i : Fin r, p i) * m)‖ := by
    calc _ = ∑ q₁ ∈ _, ∑ k ∈ Kgrid, ∑ q₂ ∈ _, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hCard : (Kgrid.card : ℝ) ≤ (4 : ℝ) ^ r * (Real.log x) ^ r := by
    have hc : Kgrid.card = Kx ^ r := by simp [Kgrid, Fintype.card_piFinset]
    rw [hc, Nat.cast_pow, ← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg Kx) (sg26_dec_nat_log2_add_one_le hx16) r
  calc _ ≤ ∑ k ∈ Kgrid, (C_box * x / (Real.log x) ^ (A + (r : ℝ))) :=
        (hTri.trans_eq hSw).trans (Finset.sum_le_sum hEachK)
    _ = (Kgrid.card : ℝ) * (C_box * x / (Real.log x) ^ (A + (r : ℝ))) := by simp
    _ ≤ ((4 : ℝ) ^ r * (Real.log x) ^ r) * (C_box * x / (Real.log x) ^ (A + (r : ℝ))) :=
        mul_le_mul_of_nonneg_right hCard (div_nonneg (mul_nonneg hCboxNn hxPos.le) (Real.rpow_nonneg hlogPos.le _))
    _ = ((4 : ℝ) ^ r * C_box) * x / (Real.log x) ^ A := by
        rw [Real.rpow_add hlogPos, Real.rpow_natCast]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos r).ne']

lemma sg_h5Decomposition_dec_leaf_L1_sieve0
    (hGRH : ExploreCentralWindowType2.GrhHyp) (hFouvry : PropFouvryHyp) (hSmallDiv : PropSmallDivisorHyp)
    {a : ℤ} (ha : a ≠ 0) {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ : ℝ) (L U : ℕ), h5Decomposition_DecCutoffProps x ε →
        Wide x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 20) ≤ Q₁ * Q₂ →
        ⌊x / 2⌋₊ ≤ L → U ≤ ⌊x⌋₊ →
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖sieveSGe L U 1 (⌊z1Param x ε⌋₊ + 1) (apWeightC a (q₁ * q₂))‖ ≤
          C * x / (Real.log x) ^ A := by
  obtain ⟨hε1Pos, _, _⟩ := internalEps_props hε
  obtain ⟨C, hCpos, hS0⟩ := sg_sieveAsymptotic_one_of_engines hGRH hFouvry hSmallDiv ha hε hA
  refine ⟨C, hCpos, fun x Q₁ Q₂ L U hP hReg hQlo hL hU => ?_⟩
  have hx16 : 16 ≤ x := by linarith only [hP.hx20]
  have hQlo2 : x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])).trans hQlo
  have hL1 : 1 ≤ L := by
    have : 1 ≤ ⌊x / 2⌋₊ := Nat.le_floor (by linarith only [hP.hx20])
    omega
  have hEq : ∀ q : ℕ, sieveSGe L U 1 (⌊z1Param x ε⌋₊ + 1) (apWeightC a q) =
      ∑ m ∈ (Finset.Icc L U).filter (IsRoughGt (z1Param x ε)), apWeightC a q m := fun q => by
    dsimp only [sieveSGe]
    refine Finset.sum_congr ?_ fun m _ => by rw [one_mul]
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc, one_mul,
      sg26_isRoughGe_floor_succ_iff_isRoughGt (by linarith only [hP.hz1_ge1])]
    exact ⟨fun ⟨_, hLU, hR⟩ => ⟨hLU, hR⟩, fun ⟨⟨hLm, hmU⟩, hR⟩ => ⟨⟨hL1.trans hLm, hmU⟩, ⟨hLm, hmU⟩, hR⟩⟩
  simp_rw [hEq]
  exact hS0 x Q₁ Q₂ L U hx16 hReg hQlo2 hL (hU.trans (Nat.floor_mono (by linarith only [hP.hx20])))

lemma sg_h5Decomposition_dec_leaf_L2_typeII2
    (hGRH : ExploreCentralWindowType2.GrhHyp) (hZhang : Central)
    (hSmooth : LemmaTripleSmoothHyp) (hComb : LemmaTripleCombinedHyp)
    {a : ℤ} (ha : a ≠ 0) {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ : ℝ) (L U : ℕ), h5Decomposition_DecCutoffProps x ε →
        Wide x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 20) ≤ Q₁ * Q₂ →
        ⌊x / 2⌋₊ ≤ L → U ≤ ⌊x⌋₊ →
        let Z₂ : ℕ := ⌊x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * internalEps ε)⌋₊ + 1
        let Z_top : ℕ := ⌊2 * Real.sqrt x⌋₊ + 1
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ p ∈ (Finset.Ico Z₂ Z_top).filter Nat.Prime, sieveSGe L U p p (apWeightC a (q₁ * q₂))‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  let ε_lo : ℝ := 10 * ε₁
  obtain ⟨hε1Pos, _, hε1LeEps⟩ := internalEps_props hε
  have hεLoPos : 0 < ε_lo := by dsimp [ε_lo]; positivity
  have hεLoLe : ε_lo ≤ ε := by dsimp [ε_lo, ε₁]; linarith only [hε1Pos, hε1LeEps]
  obtain ⟨C_box, hCboxPos, hT2⟩ := sg_typeII_prime_box_of_engines hGRH hZhang hSmooth hComb ha 2 500
    (ε := ε_lo) (A := A + ((2 : ℕ) : ℝ)) (c₁ := (1 : ℝ) / 256) (c₂ := 1) hεLoPos (by positivity) (by norm_num) (by norm_num)
  refine ⟨(4 : ℝ) ^ 2 * C_box, by positivity, fun x Q₁ Q₂ L U hP hReg hQlo hL hU => ?_⟩
  intro Z₂ Z_top
  let z₂ : ℝ := x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * ε₁)
  have hx16 : 16 ≤ x := by linarith only [hP.hx20]
  have hxPos : 0 < x := by linarith only [hP.hx20]
  have hLgtQtr : x / 4 ≤ (L : ℝ) := by
    have h1 : x / 2 - 1 < (⌊x / 2⌋₊ : ℝ) := by linarith only [Nat.lt_floor_add_one (x / 2)]
    linarith only [h1, (Nat.cast_le.mpr hL : (⌊x / 2⌋₊ : ℝ) ≤ (L : ℝ)), hP.hx20]
  have hLpos : 0 < L := by
    have : 1 ≤ ⌊x / 2⌋₊ := Nat.le_floor (by linarith only [hP.hx20]); omega
  have hUleX : (U : ℝ) ≤ x := (Nat.cast_le.mpr hU).trans (Nat.floor_le hxPos.le)
  have hRegLo : Wide x ε_lo Q₁ Q₂ := sg_h5Decomposition_maynardModuliRegion_mono_eps (by linarith only [hx16]) hεLoLe hReg
  have hQloLo : x ^ ((1 : ℝ) / 2 - internalEps ε_lo / 2) ≤ Q₁ * Q₂ := by
    dsimp [ε_lo, ε₁]; rw [h5Decomposition_internalEps_ten_mul hε, div_div]; norm_num; exact hQlo
  let z : Fin 2 → ℝ := fun _ => z₂
  let constraints : List (MonomialConstraint 2) :=
    [h5Decomposition_dcVarLt (0 : Fin 2) (Z_top : ℝ), h5Decomposition_dcLe (by decide : (0 : Fin 2) ≠ 1),
     h5Decomposition_dcProdAllGe (by decide : 0 < 2) L, h5Decomposition_dcProdAllLe (by decide : 0 < 2) U]
  have hWsum : (constraints.map MonomialConstraint.sepWidth).sum ≤ 500 := by
    simp only [constraints, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h1 := h5Decomposition_dcVarLt_sepWidth (0 : Fin 2) (Z_top : ℝ)
    have h2 := h5Decomposition_dcLe_sepWidth (by decide : (0 : Fin 2) ≠ 1)
    have h3 := h5Decomposition_dcProdAllGe_sepWidth (by decide : 0 < 2) L
    have h4 := h5Decomposition_dcProdAllLe_sepWidth (by decide : 0 < 2) U
    omega
  have hRewrite : ∀ q : ℕ,
      (∑ p ∈ (Finset.Ico Z₂ Z_top).filter Nat.Prime, sieveSGe L U p p (apWeightC a q)) =
      ∑ n ∈ (Fintype.piFinset fun i : Fin 2 => (Finset.Icc (⌊z i⌋₊ + 1) ⌊x⌋₊).filter Nat.Prime).filter
          (fun n => ∀ c ∈ constraints, c.holds n),
        apWeightC a q (∏ i : Fin 2, n i) := fun q => by
    have hEach : ∀ p ∈ (Finset.Ico Z₂ Z_top).filter Nat.Prime,
        sieveSGe L U p p (apWeightC a q) =
        ∑ u ∈ (Finset.Icc p U).filter Nat.Prime, if p * u ∈ Finset.Icc L U then apWeightC a q (p * u) else 0 := fun p hp => by
      obtain ⟨hpIco, hpPr⟩ := Finset.mem_filter.mp hp
      have hpLe2s : (p : ℝ) ≤ 2 * Real.sqrt x := by
        have h1 : p ≤ ⌊2 * Real.sqrt x⌋₊ := by have := (Finset.mem_Ico.mp hpIco).2; dsimp [Z_top] at this; omega
        exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
      have hpLtL : p < L := by exact_mod_cast (hpLe2s.trans_lt hP.htwo_sqrt_lt_qtr).trans_le hLgtQtr
      have hz2LtP : z₂ < (p : ℝ) := by
        have h1 : (⌊z₂⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hpIco).1
        linarith only [h1, Nat.lt_floor_add_one z₂]
      have hULtP3 : U < p * p ^ 2 := by
        have h1 : (U : ℝ) < (p : ℝ) ^ 3 := hUleX.trans_lt (hP.hx_lt_z2_cube.trans (pow_lt_pow_left₀ hz2LtP (by linarith only [hP.hz2_ge1]) (by norm_num)))
        have h2 : (U : ℝ) < ((p * p ^ 2 : ℕ) : ℝ) := by
          push_cast; linarith only [h1, show (p : ℝ) * (p : ℝ) ^ 2 = (p : ℝ) ^ 3 by ring]
        exact_mod_cast h2
      exact h5Decomposition_sieveSGe_eq_one_prime hpPr.pos hpPr.two_le hpLtL hULtP3 (apWeightC a q)
    rw [Finset.sum_congr rfl hEach]
    have hFlat : (∑ p ∈ (Finset.Ico Z₂ Z_top).filter Nat.Prime,
          ∑ u ∈ (Finset.Icc p U).filter Nat.Prime, if p * u ∈ Finset.Icc L U then apWeightC a q (p * u) else 0) =
        ∑ t ∈ (((Finset.Ico Z₂ Z_top).filter Nat.Prime ×ˢ (Finset.Icc Z₂ ⌊x⌋₊).filter Nat.Prime).filter
          (fun t => t.1 ≤ t.2 ∧ t.1 * t.2 ∈ Finset.Icc L U)), apWeightC a q (t.1 * t.2) := by
      symm; rw [Finset.sum_filter, Finset.sum_product]; symm
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpZ2 : Z₂ ≤ p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u; simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨hpu, huU⟩, huPr⟩, hLU⟩
        exact ⟨⟨⟨hpZ2.trans hpu, huU.trans hU⟩, huPr⟩, hpu, hLU⟩
      · rintro ⟨⟨⟨_, _⟩, huPr⟩, hpu, hLpu, hpuU⟩
        have hp1 : 1 ≤ p := (Finset.mem_filter.mp hp).2.pos
        exact ⟨⟨⟨hpu, (Nat.le_mul_of_pos_left u hp1).trans hpuU⟩, huPr⟩, hLpu, hpuU⟩
    rw [hFlat]
    refine Finset.sum_nbij (fun t => ![t.1, t.2]) ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨htP, h12, hLU⟩ := Finset.mem_filter.mp ht
      obtain ⟨ht1, ht2⟩ := Finset.mem_product.mp htP
      obtain ⟨h1Ico, h1Pr⟩ := Finset.mem_filter.mp ht1
      obtain ⟨h2Icc, h2Pr⟩ := Finset.mem_filter.mp ht2
      have h1LeX : t.1 ≤ ⌊x⌋₊ := by
        have h1 := (Finset.mem_Ico.mp h1Ico).2
        have hTopLe : Z_top ≤ ⌊x⌋₊ + 1 :=
          Nat.succ_le_succ (Nat.floor_mono (by linarith only [hP.htwo_sqrt_lt_qtr, hxPos]))
        omega
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => by
          fin_cases i
          · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp h1Ico).1, h1LeX⟩, h1Pr⟩
          · exact Finset.mem_filter.mpr ⟨h2Icc, h2Pr⟩, ?_⟩
      intro c hc; simp only [constraints, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · rw [h5Decomposition_dcVarLt_holds]; exact_mod_cast (Finset.mem_Ico.mp h1Ico).2
      · rw [h5Decomposition_dcLe_holds (by decide : (0 : Fin 2) ≠ 1) h2Pr.pos]; exact h12
      · rw [h5Decomposition_dcProdAllGe_holds (by decide : 0 < 2) hLpos (fun i => by fin_cases i; exact h1Pr.pos; exact h2Pr.pos), Fin.prod_univ_two]
        exact (Finset.mem_Icc.mp hLU).1
      · rw [h5Decomposition_dcProdAllLe_holds (by decide : 0 < 2) U, Fin.prod_univ_two]; exact (Finset.mem_Icc.mp hLU).2
    · intro t₁ _ t₂ _ heq
      have h1 : t₁.1 = t₂.1 := congrFun heq 0
      have h2 : t₁.2 = t₂.2 := congrFun heq 1
      exact Prod.ext h1 h2
    · intro n hn
      obtain ⟨hnPi, hnC⟩ := Finset.mem_filter.mp hn
      have h0 := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hnPi 0)
      have h1 := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hnPi 1)
      have hLtTop : n 0 < Z_top := by exact_mod_cast (h5Decomposition_dcVarLt_holds (0 : Fin 2) (Z_top : ℝ) n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or]))
      have h01 : n 0 ≤ n 1 := (h5Decomposition_dcLe_holds (by decide : (0 : Fin 2) ≠ 1) h1.2.pos).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have hGeL : L ≤ n 0 * n 1 := by
        have := (h5Decomposition_dcProdAllGe_holds (by decide : 0 < 2) hLpos (fun i => by fin_cases i; exact h0.2.pos; exact h1.2.pos)).mp
          (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
        rwa [Fin.prod_univ_two] at this
      have hLeU : n 0 * n 1 ≤ U := by
        have := (h5Decomposition_dcProdAllLe_holds (by decide : 0 < 2) U n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
        rwa [Fin.prod_univ_two] at this
      refine ⟨(n 0, n 1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp h0.1).1, hLtTop⟩, h0.2⟩,
         Finset.mem_filter.mpr ⟨h1.1, h1.2⟩⟩, h01, Finset.mem_Icc.mpr ⟨hGeL, hLeU⟩⟩, ?_⟩
      ext i; fin_cases i <;> rfl
    · intro t _; simp [Fin.prod_univ_two]
  simp_rw [hRewrite]
  refine sg_h5Decomposition_dec_prime_tuple_dyadic_le hx16 hCboxPos.le (fun _ => hP.hz2_ge1) ?_ ?_
  · intro k P ⟨n₀, hn0Box, hn0Pr, _, hn0C⟩
    have hP1 : ∀ i : Fin 2, 1 ≤ P i := fun i => hP.hz2_ge1.trans (le_mul_of_one_le_left (by linarith only [hP.hz2_ge1]) (one_le_pow₀ (by norm_num)))
    have hPz1Lo : ∀ i : Fin 2, z1Param x ε_lo ≤ P i := fun i => by
      have h1 : z1Param x ε_lo ≤ z₂ := by
        dsimp [z1Param, z₂, ε_lo, ε₁]; rw [h5Decomposition_internalEps_ten_mul hε]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by have := (internalEps_props hε).2.1; linarith)
      exact h1.trans (le_mul_of_one_le_left (by linarith only [hP.hz2_ge1]) (one_le_pow₀ (by norm_num)))
    have hProdL : L ≤ ∏ i : Fin 2, n₀ i :=
      (h5Decomposition_dcProdAllGe_holds (by decide : 0 < 2) hLpos (fun i => (hn0Pr i).pos)).mp (hn0C _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
    have hProdU : (∏ i : Fin 2, n₀ i) ≤ U :=
      (h5Decomposition_dcProdAllLe_holds (by decide : 0 < 2) U n₀).mp (hn0C _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
    obtain ⟨hCoord, hProdLo', hProdHi'⟩ := h5Decomposition_dec_prime_box_prod_bounds hP.hx20 hL hU hP1 hn0Box hProdL hProdU
    have hProdLo : ((1 : ℝ) / 256) * x ≤ ∏ i : Fin 2, P i :=
      (mul_le_mul_of_nonneg_right (by norm_num : ((1 : ℝ) / 256) ≤ 1 / (4 * (2 : ℝ) ^ 2)) hxPos.le).trans hProdLo'
    have hSlo : z2Param x ε_lo ≤ ∏ i ∈ ({0} : Finset (Fin 2)), P i := by
      rw [Finset.prod_singleton]
      have hZ2leP0 : z₂ ≤ P 0 := le_mul_of_one_le_left (by linarith only [hP.hz2_ge1]) (one_le_pow₀ (by norm_num))
      linarith only [hP.hfour_z2lo_le_z2, hZ2leP0, show (0 : ℝ) ≤ z2Param x ε_lo by dsimp [z2Param]; positivity]
    have hShi : (∏ i ∈ ({0} : Finset (Fin 2)), P i) ≤ z3Param x ε_lo := by
      rw [Finset.prod_singleton]
      have hn0LtTop : n₀ 0 < Z_top := by exact_mod_cast (h5Decomposition_dcVarLt_holds (0 : Fin 2) (Z_top : ℝ) n₀).mp (hn0C _ (by simp only [constraints, List.mem_cons, true_or]))
      have hn0Le2s : (n₀ 0 : ℝ) ≤ 2 * Real.sqrt x := (Nat.cast_le.mpr (by dsimp [Z_top] at hn0LtTop; omega)).trans (Nat.floor_le (by positivity))
      exact (hCoord 0).1.le.trans (hn0Le2s.trans hP.htwo_sqrt_le_z3lo)
    exact hT2 x Q₁ Q₂ P constraints {0} hx16 hRegLo hQloLo hPz1Lo hProdLo (by simpa only [one_mul] using hProdHi') hSlo hShi hWsum
  · intro n hnPr hnC i
    have hProdU : (∏ j : Fin 2, n j) ≤ U :=
      (h5Decomposition_dcProdAllLe_holds (by decide : 0 < 2) U n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
    have hDvd : n i ∣ ∏ j : Fin 2, n j := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    exact (Nat.le_of_dvd (Finset.prod_pos fun j _ => (hnPr j).pos) hDvd).trans (hProdU.trans hU)

lemma sg_h5Decomposition_dec_leaf_L3_sieve1
    (hGRH : ExploreCentralWindowType2.GrhHyp) (hFouvry : PropFouvryHyp) (hSmallDiv : PropSmallDivisorHyp)
    {a : ℤ} (ha : a ≠ 0) {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ : ℝ) (L U : ℕ), h5Decomposition_DecCutoffProps x ε →
        Wide x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 20) ≤ Q₁ * Q₂ →
        ⌊x / 2⌋₊ ≤ L → U ≤ ⌊x⌋₊ →
        let Z₁ : ℕ := ⌊z1Param x ε⌋₊ + 1
        let Z₂ : ℕ := ⌊x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * internalEps ε)⌋₊ + 1
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ p ∈ (Finset.Ico Z₁ Z₂).filter Nat.Prime, sieveSGe L U p Z₁ (apWeightC a (q₁ * q₂))‖ ≤
          C * x / (Real.log x) ^ A := by
  obtain ⟨hε1Pos, _, _⟩ := internalEps_props hε
  obtain ⟨C_box, hCboxPos, hS1⟩ := sg_sieveAsymptotic_r1_of_engines hGRH hFouvry hSmallDiv ha 500 hε (A := A + ((1 : ℕ) : ℝ)) (by positivity)
  refine ⟨(4 : ℝ) ^ 1 * C_box, by positivity, fun x Q₁ Q₂ L U hP hReg hQlo hL hU => ?_⟩
  intro Z₁ Z₂
  have hx16 : 16 ≤ x := by linarith only [hP.hx20]
  have hxPos : 0 < x := by linarith only [hP.hx20]
  have hQlo2 : x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])).trans hQlo
  let constraints : List (MonomialConstraint 1) := [h5Decomposition_dcVarLt (0 : Fin 1) (Z₂ : ℝ)]
  have hWsum : (constraints.map MonomialConstraint.sepWidth).sum ≤ 500 := by
    simp only [constraints, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact (h5Decomposition_dcVarLt_sepWidth (0 : Fin 1) (Z₂ : ℝ)).trans (by norm_num)
  have hRewrite : ∀ q : ℕ,
      (∑ p ∈ (Finset.Ico Z₁ Z₂).filter Nat.Prime, sieveSGe L U p Z₁ (apWeightC a q)) =
      ∑ p ∈ (Fintype.piFinset fun _ : Fin 1 => (Finset.Icc (⌊z1Param x ε⌋₊ + 1) ⌊x⌋₊).filter Nat.Prime).filter
          (fun p => ∀ c ∈ constraints, c.holds p),
        sieveSGe L U (∏ i : Fin 1, p i) (⌊z1Param x ε⌋₊ + 1) (apWeightC a q) := fun q => by
    refine Finset.sum_nbij (fun p => ![p]) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpIco, hpPr⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => by
          fin_cases i; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hpIco).1, (Finset.mem_Ico.mp hpIco).2.le.trans hP.hZ2_le_x⟩, hpPr⟩, ?_⟩
      intro c hc; simp only [constraints, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl; rw [h5Decomposition_dcVarLt_holds]; exact_mod_cast (Finset.mem_Ico.mp hpIco).2
    · intro p₁ _ p₂ _ heq; exact congrFun heq 0
    · intro p hp
      obtain ⟨hpPi, hpC⟩ := Finset.mem_filter.mp hp
      have h0 := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hpPi 0)
      have hLtZ2 : p 0 < Z₂ := by exact_mod_cast (h5Decomposition_dcVarLt_holds (0 : Fin 1) (Z₂ : ℝ) p).mp (hpC _ (by simp only [constraints, List.mem_cons, true_or]))
      refine ⟨p 0, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp h0.1).1, hLtZ2⟩, h0.2⟩, by ext i; fin_cases i; rfl⟩
    · intro p _
      dsimp only [Z₁]
      simp
  simp_rw [hRewrite]
  refine sg_h5Decomposition_dec_sieveAsymp_dyadic_le hx16 hε hCboxPos.le hU ?_ ?_
  · intro k P ⟨p₀, hp0Box, _, _, hp0C⟩
    have hP0Lo : z1Param x ε ≤ P 0 := le_mul_of_one_le_left (by linarith only [hP.hz1_ge1]) (one_le_pow₀ (by norm_num))
    have hP0Lt : P 0 < (p₀ 0 : ℝ) := by
      have h1 : (⌊P 0⌋₊ : ℝ) + 1 ≤ (p₀ 0 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hp0Box 0)).1
      linarith only [h1, Nat.lt_floor_add_one (P 0)]
    have hp0LtZ2 : p₀ 0 < Z₂ := by exact_mod_cast (h5Decomposition_dcVarLt_holds (0 : Fin 1) (Z₂ : ℝ) p₀).mp (hp0C _ (by simp only [constraints, List.mem_cons, true_or]))
    have hp0LeZ2 : (p₀ 0 : ℝ) ≤ x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * internalEps ε) :=
      (Nat.cast_le.mpr (by dsimp [Z₂] at hp0LtZ2; omega)).trans (Nat.floor_le (by linarith only [hP.hz2_ge1]))
    have hP0Hi : P 0 ≤ z2Param x ε :=
      hP0Lt.le.trans (hp0LeZ2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])))
    exact hS1 x Q₁ Q₂ L U P constraints hx16 hReg hQlo2 hL (hU.trans (Nat.floor_mono (by linarith only [hxPos]))) hP0Lo hP0Hi hWsum
  · intro p _ hpC i; fin_cases i
    have hLtZ2 : p 0 < Z₂ := by exact_mod_cast (h5Decomposition_dcVarLt_holds (0 : Fin 1) (Z₂ : ℝ) p).mp (hpC _ (by simp only [constraints, List.mem_cons, true_or]))
    exact hLtZ2.le.trans hP.hZ2_le_x

lemma sg_h5Decomposition_dec_leaf_Case4_threePrimes
    (hGRH : ExploreCentralWindowType2.GrhHyp) (hFouvry : PropFouvryHyp) (hSmallDiv : PropSmallDivisorHyp)
    (hZhang : Central) (hSmooth : LemmaTripleSmoothHyp) (hComb : LemmaTripleCombinedHyp) (hTD : PropTripleDivisorHyp)
    {a : ℤ} (ha : a ≠ 0) {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ : ℝ) (L U : ℕ), h5Decomposition_DecCutoffProps x ε →
        Wide x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 20) ≤ Q₁ * Q₂ →
        ⌊x / 2⌋₊ ≤ L → U ≤ ⌊x⌋₊ →
        let z₂ : ℝ := x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * internalEps ε)
        let z₃ : ℝ := x ^ ((4 : ℝ) / 7 - (2 : ℝ) / 5 * internalEps ε)
        let Z₁ : ℕ := ⌊z1Param x ε⌋₊ + 1
        let Z₂ : ℕ := ⌊z₂⌋₊ + 1
        let P_mid := (Finset.Ico Z₁ Z₂).filter Nat.Prime
        let PR := (P_mid ×ˢ P_mid).filter (fun pr => pr.2 < pr.1 ∧ (pr.1 : ℝ) * (pr.2 : ℝ) ^ 2 ≤ x)
        let PR₄ := PR.filter (fun pr => z₃ < (pr.1 : ℝ) * (pr.2 : ℝ) ∧ x ^ ((1 : ℝ) / 4) < (pr.2 : ℝ))
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ pr ∈ PR₄, sieveSGe L U (pr.1 * pr.2) pr.2 (apWeightC a (q₁ * q₂))‖ ≤
          C * x / (Real.log x) ^ A := by
  obtain ⟨hε1Pos, _, _⟩ := internalEps_props hε
  obtain ⟨C_box, hCboxPos, h3p⟩ := sg_threePrimes_prime_box_of_engines hGRH hFouvry hSmallDiv hZhang hSmooth hComb hTD
    ha 500 hε (A := A + ((3 : ℕ) : ℝ)) (c₁ := (1 : ℝ) / 256) (c₂ := 1) (by positivity) (by norm_num) (by norm_num)
  refine ⟨(4 : ℝ) ^ 3 * C_box, by positivity, fun x Q₁ Q₂ L U hP hReg hQlo hL hU => ?_⟩
  intro z₂ z₃ Z₁ Z₂ P_mid PR PR₄
  have hx16 : 16 ≤ x := by linarith only [hP.hx20]
  have hxPos : 0 < x := by linarith only [hP.hx20]
  have hQlo2 : x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])).trans hQlo
  have hLgtQtr : x / 4 ≤ (L : ℝ) := by
    have h1 : x / 2 - 1 < (⌊x / 2⌋₊ : ℝ) := by linarith only [Nat.lt_floor_add_one (x / 2)]
    linarith only [h1, (Nat.cast_le.mpr hL : (⌊x / 2⌋₊ : ℝ) ≤ (L : ℝ)), hP.hx20]
  have hLpos : 0 < L := by have : 1 ≤ ⌊x / 2⌋₊ := Nat.le_floor (by linarith only [hP.hx20]); omega
  have hUleX : (U : ℝ) ≤ x := (Nat.cast_le.mpr hU).trans (Nat.floor_le hxPos.le)
  have hz3Pos : 0 < z₃ := Real.rpow_pos_of_pos hxPos _
  have hx14Pos : 0 < x ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hxPos _
  let z : Fin 3 → ℝ := fun _ => z1Param x ε
  let constraints : List (MonomialConstraint 3) :=
    [h5Decomposition_dcVarLt (0 : Fin 3) (Z₂ : ℝ), h5Decomposition_dcLt (by decide : (1 : Fin 3) ≠ 0),
     h5Decomposition_dcPR2Le (by decide : (0 : Fin 3) ≠ 1) x, h5Decomposition_dcProd2Gt (by decide : (0 : Fin 3) ≠ 1) z₃,
     sg26_dcVarGt (1 : Fin 3) (x ^ ((1 : ℝ) / 4)), h5Decomposition_dcLe (by decide : (1 : Fin 3) ≠ 2),
     h5Decomposition_dcProdAllGe (by decide : 0 < 3) L, h5Decomposition_dcProdAllLe (by decide : 0 < 3) U]
  have hWsum : (constraints.map MonomialConstraint.sepWidth).sum ≤ 500 := by
    simp only [constraints, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h1 := h5Decomposition_dcVarLt_sepWidth (0 : Fin 3) (Z₂ : ℝ)
    have h2 := h5Decomposition_dcLt_sepWidth (by decide : (1 : Fin 3) ≠ 0)
    have h3 := h5Decomposition_dcPR2Le_sepWidth (by decide : (0 : Fin 3) ≠ 1) x
    have h4 := h5Decomposition_dcProd2Gt_sepWidth (by decide : (0 : Fin 3) ≠ 1) z₃
    have h5 := sg26_dcVarGt_sepWidth (1 : Fin 3) (x ^ ((1 : ℝ) / 4))
    have h6 := h5Decomposition_dcLe_sepWidth (by decide : (1 : Fin 3) ≠ 2)
    have h7 := h5Decomposition_dcProdAllGe_sepWidth (by decide : 0 < 3) L
    have h8 := h5Decomposition_dcProdAllLe_sepWidth (by decide : 0 < 3) U
    omega
  have hRewrite : ∀ q : ℕ,
      (∑ pr ∈ PR₄, sieveSGe L U (pr.1 * pr.2) pr.2 (apWeightC a q)) =
      ∑ n ∈ (Fintype.piFinset fun i : Fin 3 => (Finset.Icc (⌊z i⌋₊ + 1) ⌊x⌋₊).filter Nat.Prime).filter
          (fun n => ∀ c ∈ constraints, c.holds n),
        apWeightC a q (∏ i : Fin 3, n i) := fun q => by
    have hEach : ∀ pr ∈ PR₄,
        sieveSGe L U (pr.1 * pr.2) pr.2 (apWeightC a q) =
        ∑ u ∈ (Finset.Icc pr.2 U).filter Nat.Prime, if pr.1 * pr.2 * u ∈ Finset.Icc L U then apWeightC a q (pr.1 * pr.2 * u) else 0 := fun pr hpr => by
      obtain ⟨hPR, hGtZ3, hR14⟩ := Finset.mem_filter.mp hpr
      obtain ⟨hMidP, hrLtP, _⟩ := Finset.mem_filter.mp hPR
      obtain ⟨hpM, hrM⟩ := Finset.mem_product.mp hMidP
      obtain ⟨hpIco, hpPr⟩ := Finset.mem_filter.mp hpM
      obtain ⟨_, hrPr⟩ := Finset.mem_filter.mp hrM
      have hpLeZ2 : (pr.1 : ℝ) ≤ z₂ := (Nat.cast_le.mpr (by have := (Finset.mem_Ico.mp hpIco).2; dsimp [Z₂] at this; omega)).trans (Nat.floor_le (by linarith only [hP.hz2_ge1]))
      have hPRLtL : pr.1 * pr.2 < L := by
        have h1 : ((pr.1 * pr.2 : ℕ) : ℝ) < (L : ℝ) := by
          push_cast
          have hsq : (pr.1 : ℝ) * (pr.2 : ℝ) ≤ z₂ ^ 2 := by
            rw [sq]; exact mul_le_mul hpLeZ2 ((Nat.cast_le.mpr hrLtP.le).trans hpLeZ2) (Nat.cast_nonneg _) (by linarith only [hP.hz2_ge1])
          exact (hsq.trans_lt hP.hz2_sq_lt_qtr).trans_le hLgtQtr
        exact_mod_cast h1
      have hULt : U < pr.1 * pr.2 * pr.2 ^ 2 := by
        have hR2 : x ^ ((1 : ℝ) / 2) < (pr.2 : ℝ) ^ 2 := by
          have h1 := pow_lt_pow_left₀ hR14 hx14Pos.le (by norm_num : 2 ≠ 0)
          rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hxPos.le] at h1
          simpa only [Nat.cast_ofNat, show (1 : ℝ) / 4 * 2 = 1 / 2 by norm_num] using h1
        have h1 : (U : ℝ) < ((pr.1 * pr.2 * pr.2 ^ 2 : ℕ) : ℝ) := by
          push_cast
          exact hUleX.trans_lt (hP.hx_lt_z3_sqrt.trans (mul_lt_mul'' hGtZ3 hR2 hz3Pos.le (by positivity)))
        exact_mod_cast h1
      exact h5Decomposition_sieveSGe_eq_one_prime (Nat.mul_pos hpPr.pos hrPr.pos) hrPr.two_le hPRLtL hULt (apWeightC a q)
    rw [Finset.sum_congr rfl hEach]
    have hFlat : (∑ pr ∈ PR₄, ∑ u ∈ (Finset.Icc pr.2 U).filter Nat.Prime,
            if pr.1 * pr.2 * u ∈ Finset.Icc L U then apWeightC a q (pr.1 * pr.2 * u) else 0) =
        ∑ t ∈ (PR₄ ×ˢ (Finset.Icc Z₁ ⌊x⌋₊).filter Nat.Prime).filter
          (fun t => t.1.2 ≤ t.2 ∧ t.1.1 * t.1.2 * t.2 ∈ Finset.Icc L U), apWeightC a q (t.1.1 * t.1.2 * t.2) := by
      symm; rw [Finset.sum_filter, Finset.sum_product]; symm
      refine Finset.sum_congr rfl fun pr hpr => ?_
      have hMidP := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hpr).1).1
      have hrZ1 : Z₁ ≤ pr.2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hMidP.2).1).1
      have hpr1 : 1 ≤ pr.1 * pr.2 := Nat.mul_pos (Finset.mem_filter.mp hMidP.1).2.pos (Finset.mem_filter.mp hMidP.2).2.pos
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u; simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨hru, huU⟩, huPr⟩, hLU⟩; exact ⟨⟨⟨hrZ1.trans hru, huU.trans hU⟩, huPr⟩, hru, hLU⟩
      · rintro ⟨⟨_, huPr⟩, hru, hL1, hU1⟩; exact ⟨⟨⟨hru, (Nat.le_mul_of_pos_left u hpr1).trans hU1⟩, huPr⟩, hL1, hU1⟩
    rw [hFlat]
    refine Finset.sum_nbij (fun t => ![t.1.1, t.1.2, t.2]) ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨htP, hru, hLU⟩ := Finset.mem_filter.mp ht
      obtain ⟨htPR4, htU⟩ := Finset.mem_product.mp htP
      obtain ⟨htPR, hGtZ3, hR14⟩ := Finset.mem_filter.mp htPR4
      obtain ⟨hMidP, hrLtP, hPR2⟩ := Finset.mem_filter.mp htPR
      obtain ⟨hpM, hrM⟩ := Finset.mem_product.mp hMidP
      obtain ⟨hpIco, hpPr⟩ := Finset.mem_filter.mp hpM
      obtain ⟨hrIco, hrPr⟩ := Finset.mem_filter.mp hrM
      obtain ⟨huIcc, huPr⟩ := Finset.mem_filter.mp htU
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => by
          fin_cases i
          · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hpIco).1, (Finset.mem_Ico.mp hpIco).2.le.trans hP.hZ2_le_x⟩, hpPr⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hrIco).1, (Finset.mem_Ico.mp hrIco).2.le.trans hP.hZ2_le_x⟩, hrPr⟩
          · exact Finset.mem_filter.mpr ⟨huIcc, huPr⟩, ?_⟩
      intro c hc; simp only [constraints, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [h5Decomposition_dcVarLt_holds]; exact_mod_cast (Finset.mem_Ico.mp hpIco).2
      · rw [h5Decomposition_dcLt_holds (by decide : (1 : Fin 3) ≠ 0) hpPr.pos]; exact hrLtP
      · rw [h5Decomposition_dcPR2Le_holds (by decide : (0 : Fin 3) ≠ 1) x]; exact hPR2
      · rw [h5Decomposition_dcProd2Gt_holds (by decide : (0 : Fin 3) ≠ 1) hz3Pos hpPr.pos hrPr.pos]; exact hGtZ3
      · rw [sg26_dcVarGt_holds (1 : Fin 3) hx14Pos hrPr.pos]; exact hR14
      · rw [h5Decomposition_dcLe_holds (by decide : (1 : Fin 3) ≠ 2) huPr.pos]; exact hru
      · rw [h5Decomposition_dcProdAllGe_holds (by decide : 0 < 3) hLpos (fun i => by fin_cases i; exact hpPr.pos; exact hrPr.pos; exact huPr.pos), Fin.prod_univ_three]
        exact (Finset.mem_Icc.mp hLU).1
      · rw [h5Decomposition_dcProdAllLe_holds (by decide : 0 < 3) U, Fin.prod_univ_three]; exact (Finset.mem_Icc.mp hLU).2
    · intro t₁ _ t₂ _ heq
      exact Prod.ext (Prod.ext (congrFun heq 0) (congrFun heq 1)) (congrFun heq 2)
    · intro n hn
      obtain ⟨hnPi, hnC⟩ := Finset.mem_filter.mp hn
      have h0 := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hnPi 0)
      have h1 := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hnPi 1)
      have h2 := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hnPi 2)
      have h0LtZ2 : n 0 < Z₂ := by exact_mod_cast (h5Decomposition_dcVarLt_holds (0 : Fin 3) (Z₂ : ℝ) n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or]))
      have h10 : n 1 < n 0 := (h5Decomposition_dcLt_holds (by decide : (1 : Fin 3) ≠ 0) h0.2.pos).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have hPR2 : (n 0 : ℝ) * (n 1 : ℝ) ^ 2 ≤ x := (h5Decomposition_dcPR2Le_holds (by decide : (0 : Fin 3) ≠ 1) x n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have hGtZ3 : z₃ < (n 0 : ℝ) * (n 1 : ℝ) := (h5Decomposition_dcProd2Gt_holds (by decide : (0 : Fin 3) ≠ 1) hz3Pos h0.2.pos h1.2.pos).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have hR14 : x ^ ((1 : ℝ) / 4) < (n 1 : ℝ) := (sg26_dcVarGt_holds (1 : Fin 3) hx14Pos h1.2.pos).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have h12 : n 1 ≤ n 2 := (h5Decomposition_dcLe_holds (by decide : (1 : Fin 3) ≠ 2) h2.2.pos).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
      have hGeL : L ≤ n 0 * n 1 * n 2 := by
        have := (h5Decomposition_dcProdAllGe_holds (by decide : 0 < 3) hLpos (fun i => by fin_cases i; exact h0.2.pos; exact h1.2.pos; exact h2.2.pos)).mp
          (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
        rwa [Fin.prod_univ_three] at this
      have hLeU : n 0 * n 1 * n 2 ≤ U := by
        have := (h5Decomposition_dcProdAllLe_holds (by decide : 0 < 3) U n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
        rwa [Fin.prod_univ_three] at this
      refine ⟨((n 0, n 1), n 2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp h0.1).1, h0LtZ2⟩, h0.2⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp h1.1).1, h10.trans h0LtZ2⟩, h1.2⟩⟩, h10, hPR2⟩, hGtZ3, hR14⟩,
         Finset.mem_filter.mpr ⟨h2.1, h2.2⟩⟩, h12, Finset.mem_Icc.mpr ⟨hGeL, hLeU⟩⟩, ?_⟩
      ext i; fin_cases i <;> rfl
    · intro t _; simp [Fin.prod_univ_three]
  simp_rw [hRewrite]
  refine sg_h5Decomposition_dec_prime_tuple_dyadic_le hx16 hCboxPos.le (fun _ => hP.hz1_ge1) ?_ ?_
  · intro k P ⟨n₀, hn0Box, hn0Pr, _, hn0C⟩
    have hPz1 : ∀ i : Fin 3, z1Param x ε ≤ P i := fun i => le_mul_of_one_le_left (by linarith only [hP.hz1_ge1]) (one_le_pow₀ (by norm_num))
    have hP1 : ∀ i : Fin 3, 1 ≤ P i := fun i => hP.hz1_ge1.trans (hPz1 i)
    have hProdL : L ≤ ∏ i : Fin 3, n₀ i :=
      (h5Decomposition_dcProdAllGe_holds (by decide : 0 < 3) hLpos (fun i => (hn0Pr i).pos)).mp (hn0C _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
    have hProdU : (∏ i : Fin 3, n₀ i) ≤ U :=
      (h5Decomposition_dcProdAllLe_holds (by decide : 0 < 3) U n₀).mp (hn0C _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
    obtain ⟨hCoord, hProdLo', hProdHi'⟩ := h5Decomposition_dec_prime_box_prod_bounds hP.hx20 hL hU hP1 hn0Box hProdL hProdU
    have hProdLo : ((1 : ℝ) / 256) * x ≤ ∏ i : Fin 3, P i :=
      (mul_le_mul_of_nonneg_right (by norm_num : ((1 : ℝ) / 256) ≤ 1 / (4 * (2 : ℝ) ^ 3)) hxPos.le).trans hProdLo'
    have h0LtZ2 : n₀ 0 < Z₂ := by exact_mod_cast (h5Decomposition_dcVarLt_holds (0 : Fin 3) (Z₂ : ℝ) n₀).mp (hn0C _ (by simp only [constraints, List.mem_cons, true_or]))
    have h0LeZ2 : (n₀ 0 : ℝ) ≤ z₂ := (Nat.cast_le.mpr (by dsimp [Z₂] at h0LtZ2; omega)).trans (Nat.floor_le (by linarith only [hP.hz2_ge1]))
    have h10 : n₀ 1 < n₀ 0 := (h5Decomposition_dcLt_holds (by decide : (1 : Fin 3) ≠ 0) (hn0Pr 0).pos).mp (hn0C _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
    have hGtZ3 : z₃ < (n₀ 0 : ℝ) * (n₀ 1 : ℝ) := (h5Decomposition_dcProd2Gt_holds (by decide : (0 : Fin 3) ≠ 1) hz3Pos (hn0Pr 0).pos (hn0Pr 1).pos).mp (hn0C _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
    have h2LeZ2 : (n₀ 2 : ℝ) ≤ z₂ := by
      have hProdR : (n₀ 0 : ℝ) * (n₀ 1 : ℝ) * (n₀ 2 : ℝ) ≤ x := by
        rw [Fin.prod_univ_three] at hProdU; exact (by exact_mod_cast hProdU : (n₀ 0 : ℝ) * (n₀ 1 : ℝ) * (n₀ 2 : ℝ) ≤ (U : ℝ)).trans hUleX
      have hMul : z₃ * (n₀ 2 : ℝ) ≤ z₃ * z₂ := by
        have hEq : z₃ * z₂ = x := by dsimp [z₃, z₂]; rw [← Real.rpow_add hxPos, show (4 : ℝ) / 7 - 2 / 5 * internalEps ε + (3 / 7 + 2 / 5 * internalEps ε) = 1 by ring, Real.rpow_one]
        calc z₃ * (n₀ 2 : ℝ) ≤ ((n₀ 0 : ℝ) * (n₀ 1 : ℝ)) * (n₀ 2 : ℝ) := mul_le_mul_of_nonneg_right hGtZ3.le (Nat.cast_nonneg _)
          _ ≤ x := hProdR
          _ = z₃ * z₂ := hEq.symm
      exact le_of_mul_le_mul_left hMul hz3Pos
    have hz2LeHi : z₂ ≤ x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * internalEps ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])
    have hPbounds : ∀ i : Fin 3, z1Param x ε ≤ P i ∧ P i ≤ x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * internalEps ε) := fun i => by
      refine ⟨hPz1 i, ?_⟩
      fin_cases i
      · exact (hCoord 0).1.le.trans (h0LeZ2.trans hz2LeHi)
      · exact (hCoord 1).1.le.trans ((Nat.cast_le.mpr h10.le).trans (h0LeZ2.trans hz2LeHi))
      · exact (hCoord 2).1.le.trans (h2LeZ2.trans hz2LeHi)
    exact h3p x Q₁ Q₂ P constraints hx16 hReg hQlo2 hPbounds hProdLo (by simpa only [one_mul] using hProdHi') hWsum
  · intro n hnPr hnC i
    have hProdU : (∏ j : Fin 3, n j) ≤ U :=
      (h5Decomposition_dcProdAllLe_holds (by decide : 0 < 3) U n).mp (hnC _ (by simp only [constraints, List.mem_cons, true_or, or_true]))
    have hDvd : n i ∣ ∏ j : Fin 3, n j := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    exact (Nat.le_of_dvd (Finset.prod_pos fun j _ => (hnPr j).pos) hDvd).trans (hProdU.trans hU)

end
end Conjectures.Goldbach.Maynard11over21.Single

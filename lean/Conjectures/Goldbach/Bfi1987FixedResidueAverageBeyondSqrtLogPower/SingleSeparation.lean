import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleTools
-- SPDX-License-Identifier: Apache-2.0

/- Single-modulus specialization of the following Apache-2.0 modules
by Goldbach Proofs contributors
Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Separation
-/

namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
variable [band : Band]

lemma sg0_prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    exact mul_le_mul (hfg a (Finset.mem_insert_self _ _))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self _ _)).trans (hfg a (Finset.mem_insert_self _ _)))

lemma sg_separation_monomial_split_apC {r : ℕ} (a : ℤ) (Q₁ Q₂ : ℝ)
    {N : Fin r → ℝ} (hN : ∀ i, 1 ≤ N i)
    (constraints : List (MonomialConstraint r))
    {K : ℕ} (hK1 : 1 ≤ K)
    (hKc : ∀ c ∈ constraints, 2 * c.sepWidth ≤ K ∧ (K : ℝ) ≤ N c.pivot)
    (α : (Fin r → ℕ) → ℂ) :
    ∃ Bad : Finset (Fin r → ℕ),
      Bad ⊆ dyadicBox N ∧
      (Bad.card : ℝ) ≤
        3 * (2 : ℝ) ^ r * ((constraints.map MonomialConstraint.sepWidth).sum : ℝ) *
          (∏ i : Fin r, N i) / (K : ℝ) ∧
      (∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ (dyadicBox N).filter (fun n => ∀ c ∈ constraints, c.holds n),
              α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖) ≤
      (∑ j ∈ (Fintype.piFinset fun _ : Fin r => Finset.range K).filter
          (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖) +
      (∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ Bad, α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖) := by
  let Grid := Fintype.piFinset fun _ : Fin r => Finset.range K
  let GoodJ := Grid.filter (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)
  let BadJ := Grid.filter (fun j => ∃ c ∈ constraints, isBoundaryBox N K c j)
  let Bad := (BadJ.biUnion (subBox N K)).filter (fun n => ∀ c ∈ constraints, c.holds n)
  have hBadSub : Bad ⊆ dyadicBox N := by
    intro n hn
    have h1 := (Finset.mem_filter.mp hn).1
    obtain ⟨j, hjB, hnj⟩ := Finset.mem_biUnion.mp h1
    rw [← biUnion_subBox hN hK1]
    exact Finset.mem_biUnion.mpr ⟨j, (Finset.mem_filter.mp hjB).1, hnj⟩
  have hBadCard : (Bad.card : ℝ) ≤
      3 * (2 : ℝ) ^ r * ((constraints.map MonomialConstraint.sepWidth).sum : ℝ) *
        (∏ i : Fin r, N i) / (K : ℝ) := by
    have hSubUnion : Bad ⊆ constraints.toFinset.biUnion
        (fun c => (Grid.filter (isBoundaryBox N K c)).biUnion (subBox N K)) := by
      intro n hn
      obtain ⟨j, hjB, hnj⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hn).1
      obtain ⟨hjG, c, hcMem, hbd⟩ := Finset.mem_filter.mp hjB
      exact Finset.mem_biUnion.mpr ⟨c, List.mem_toFinset.mpr hcMem,
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨hjG, hbd⟩, hnj⟩⟩
    have hSumList : ∀ L : List (MonomialConstraint r),
        (∀ c ∈ L, 2 * c.sepWidth ≤ K ∧ (K : ℝ) ≤ N c.pivot) →
        ((L.toFinset.biUnion (fun c => (Grid.filter (isBoundaryBox N K c)).biUnion (subBox N K))).card : ℝ) ≤
        3 * (2 : ℝ) ^ r * ((L.map MonomialConstraint.sepWidth).sum : ℝ) *
          (∏ i : Fin r, N i) / (K : ℝ) := by
      intro L hL
      induction L with
      | nil => simp
      | cons c tail ih =>
        have hc := hL c (by simp)
        have htail : ∀ c' ∈ tail, 2 * c'.sepWidth ≤ K ∧ (K : ℝ) ≤ N c'.pivot :=
          fun c' hc' => hL c' (by simp [hc'])
        have hSubCons : (c :: tail).toFinset.biUnion
              (fun c' => (Grid.filter (isBoundaryBox N K c')).biUnion (subBox N K)) ⊆
            ((Grid.filter (isBoundaryBox N K c)).biUnion (subBox N K)) ∪
            (tail.toFinset.biUnion (fun c' => (Grid.filter (isBoundaryBox N K c')).biUnion (subBox N K))) := by
          intro n hn
          obtain ⟨c', hc', hnc'⟩ := Finset.mem_biUnion.mp hn
          rcases List.mem_cons.mp (List.mem_toFinset.mp hc') with rfl | hmem
          · exact Finset.mem_union_left _ hnc'
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c', List.mem_toFinset.mpr hmem, hnc'⟩)
        have h1 : (((c :: tail).toFinset.biUnion
              (fun c' => (Grid.filter (isBoundaryBox N K c')).biUnion (subBox N K))).card : ℝ) ≤
            (((Grid.filter (isBoundaryBox N K c)).biUnion (subBox N K)).card : ℝ) +
            ((tail.toFinset.biUnion
              (fun c' => (Grid.filter (isBoundaryBox N K c')).biUnion (subBox N K))).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hSubCons).trans (Finset.card_union_le _ _)
        have h2 := card_biUnion_boundary_boxes_single c hN hc.1 hc.2
        have h3 := ih htail
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        linarith [show 3 * (2 : ℝ) ^ r * ((c.sepWidth : ℝ) + ((tail.map MonomialConstraint.sepWidth).sum : ℝ)) *
            (∏ i : Fin r, N i) / (K : ℝ) =
            3 * (2 : ℝ) ^ r * (c.sepWidth : ℝ) * (∏ i : Fin r, N i) / (K : ℝ) +
            3 * (2 : ℝ) ^ r * ((tail.map MonomialConstraint.sepWidth).sum : ℝ) * (∏ i : Fin r, N i) / (K : ℝ) by ring]
    exact (Nat.cast_le.mpr (Finset.card_le_card hSubUnion)).trans (hSumList constraints hKc)
  refine ⟨Bad, hBadSub, hBadCard, ?_⟩

  have hPointwise : ∀ q : ℕ,
      (∑ n ∈ (dyadicBox N).filter (fun n => ∀ c ∈ constraints, c.holds n),
          α n * apWeightC a q (∏ i : Fin r, n i)) =
      (∑ j ∈ GoodJ, ∑ n ∈ subBox N K j, α n * apWeightC a q (∏ i : Fin r, n i)) +
      (∑ n ∈ Bad, α n * apWeightC a q (∏ i : Fin r, n i)) := by
    intro q
    have hSetEq : (dyadicBox N).filter (fun n => ∀ c ∈ constraints, c.holds n) =
        (GoodJ.biUnion (subBox N K)) ∪ Bad := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion, Bad]
      constructor
      · rintro ⟨hnBox, hAll⟩
        rw [← biUnion_subBox hN hK1] at hnBox
        obtain ⟨j, hjG, hnj⟩ := Finset.mem_biUnion.mp hnBox
        by_cases hjGood : ∀ m ∈ subBox N K j, ∀ c ∈ constraints, c.holds m
        · left; exact ⟨j, Finset.mem_filter.mpr ⟨hjG, hjGood⟩, hnj⟩
        · right
          push Not at hjGood
          obtain ⟨m, hmj, c, hcMem, hFails⟩ := hjGood
          refine ⟨⟨j, Finset.mem_filter.mpr ⟨hjG, ⟨c, hcMem, ⟨n, hnj, hAll c hcMem⟩, ⟨m, hmj, hFails⟩⟩⟩, hnj⟩, hAll⟩
      · rintro (⟨j, hjGood, hnj⟩ | ⟨⟨j, hjB, hnj⟩, hAll⟩)
        · obtain ⟨hjG, hGood⟩ := Finset.mem_filter.mp hjGood
          refine ⟨?_, hGood n hnj⟩
          rw [← biUnion_subBox hN hK1]; exact Finset.mem_biUnion.mpr ⟨j, hjG, hnj⟩
        · refine ⟨?_, hAll⟩
          rw [← biUnion_subBox hN hK1]
          exact Finset.mem_biUnion.mpr ⟨j, (Finset.mem_filter.mp hjB).1, hnj⟩
    have hDisjGB : Disjoint (GoodJ.biUnion (subBox N K)) Bad := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      obtain ⟨j₁, hj1, hnj1⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨j₂, hj2, hnj2⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h2).1
      have hEqJ : j₁ = j₂ := by
        by_contra hne
        have hdisj := pairwiseDisjoint_subBox N K (Finset.mem_filter.mp hj1).1 (Finset.mem_filter.mp hj2).1 hne
        exact Finset.disjoint_left.mp hdisj hnj1 hnj2
      subst hEqJ
      obtain ⟨c, hcMem, _, ⟨m, hmj, hFails⟩⟩ := (Finset.mem_filter.mp hj2).2
      exact hFails ((Finset.mem_filter.mp hj1).2 m hmj c hcMem)
    have hDisjGood : Set.PairwiseDisjoint (GoodJ : Set (Fin r → ℕ)) (subBox N K) :=
      (pairwiseDisjoint_subBox N K).subset (Finset.filter_subset _ _)
    rw [hSetEq, Finset.sum_union hDisjGB, Finset.sum_biUnion hDisjGood]
  have hTri : ∀ q₁ q₂ : ℕ,
      ‖∑ n ∈ (dyadicBox N).filter (fun n => ∀ c ∈ constraints, c.holds n),
          α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖ ≤
      (∑ j ∈ GoodJ, ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖) +
      ‖∑ n ∈ Bad, α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖ := by
    intro q₁ q₂
    rw [hPointwise (q₁ * q₂)]
    exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (le_refl _))
  calc
    _ ≤ ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ((∑ j ∈ GoodJ, ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖) +
             ‖∑ n ∈ Bad, α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖) :=
      Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => hTri q₁ q₂
    _ = (∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ∑ j ∈ GoodJ, ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖) +
        (∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ Bad, α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖) := by
      simp_rw [Finset.sum_add_distrib]
    _ = (∑ j ∈ GoodJ,
          ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖) +
        (∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ Bad, α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖) := by
      congr 1
      calc
        _ = ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
              ∑ j ∈ GoodJ, ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
                ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm

set_option maxHeartbeats 750000 in
lemma sg0_separation_bad_half_le {r : ℕ} (B₀ C_K : ℕ) (a : ℤ)
    (A x Q C_phi M_scale B_bad : ℝ) (N : Fin r → ℝ) (Bad : Finset (Fin r → ℕ))
    (α : (Fin r → ℕ) → ℂ) (X : ℕ)
    (hx16 : 16 ≤ x)
    (hLog14 : (Real.log x) ^ (A + 3) ≤ x ^ ((1 : ℝ) / 4))
    (hLog2M : Real.log (2 * M_scale * x + (a.natAbs : ℝ) + 4) ≤ 2 * Real.log x)
    (haLe : (a.natAbs : ℝ) ≤ x)
    (hMscalePos : 0 < M_scale) (hBbadNn : 0 ≤ B_bad) (hCphiPos : 0 < C_phi)
    (hPhiBd : ∀ Q' : ℝ, 1 ≤ Q' →
      (∑ q ∈ dyadicIoc Q', ((q.divisors.card : ℝ) ^ 1) / (Nat.totient q : ℝ)) ≤
        C_phi * (Real.log (max Q' 3)) ^ (2 ^ 1 + 1))
    (hCKge : 2 * A + (2 : ℝ) ^ (4 * B₀ + 2 * r) + 300 ≤ (C_K : ℝ))
    (hQge1 : 1 ≤ Q) (hQle : Q ≤ 2 * x ^ ((3 : ℝ) / 4))
    (hX3 : 3 ≤ X) (hXle : (X : ℝ) ≤ M_scale * x)
    (hBadSub : Bad ⊆ dyadicBox N)
    (hProdBd : ∀ n ∈ dyadicBox N, 1 ≤ (∏ i : Fin r, n i) ∧ (∏ i : Fin r, n i) ≤ X)
    (hα : ∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin r, n i).divisors.card : ℝ) ^ B₀)
    (hBadCard2 : (Bad.card : ℝ) ≤ B_bad * x / (Real.log x) ^ C_K) :
    let d1 : ℕ := 4 * B₀ + 2 * r
    let d2 : ℕ := 8
    let d3 : ℕ := 2 * B₀ + r
    let C_na : ℝ := 2 * (((a.natAbs.divisors.card : ℝ) ^ (B₀ + r) + 1) * 36)
    let C_t2 : ℝ := 2 * Real.sqrt B_bad *
      Real.sqrt (Real.sqrt (M_scale * (3 : ℝ) ^ (2 ^ d1))) *
      Real.sqrt (Real.sqrt (2 * (2 * M_scale + 1) * (3 : ℝ) ^ (2 ^ d2)))
    let C_t3 : ℝ := 2 * (C_phi * (2 : ℝ) ^ 3) * Real.sqrt B_bad *
      Real.sqrt (M_scale * (3 : ℝ) ^ (2 ^ d3))
    (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
      ((q.divisors.card : ℝ) ^ 1) * ‖∑ n ∈ Bad, α n * apWeightC a q (∏ i : Fin r, n i)‖) ≤
    ((C_na + C_t2 + C_t3 + 1) / 2) * x / (Real.log x) ^ A := by
  intro d1 d2 d3 C_na C_t2 C_t3
  have hxPos : 0 < x := by linarith
  have hlogXpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogXge2 : 2 ≤ Real.log x := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h2 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hSS := smallSets_tuple_apC_le 1 B₀ r a X hX3 Q (dyadicBox N) Bad hBadSub
    (fun n => ∏ i : Fin r, n i) hProdBd α hα
    (fun m hm => card_fiber_prod_le_tau_pow N (Finset.mem_Icc.mp hm).1)

  have hTerm1 :
      (if 1 ≤ a ∧ a.natAbs ≤ X then
        ((a.natAbs.divisors.card : ℝ) ^ (B₀ + r)) * (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ 1))
      else 0) ≤ (C_na / 2) * x / (Real.log x) ^ A := by
    have hSumTauQ : (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ 1)) ≤
        (2 * Q) * (3 * Real.log x) ^ 2 := by
      have hsub : dyadicIoc Q ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := by
        intro q hq
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hq
        exact Finset.mem_Icc.mpr ⟨by omega, hhi⟩
      have hfl1 : 1 ≤ ⌊2 * Q⌋₊ := Nat.le_floor (by norm_num; linarith)
      have hFlLe : (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith)
      have hbd := sum_divisors_pow_le_log 1 hfl1
      have hlogQ : Real.log (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Real.log x := by
        have hleX2 : (⌊2 * Q⌋₊ : ℝ) ≤ x ^ 2 := by
          have hx34 : x ^ ((3 : ℝ) / 4) ≤ x := by
            simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (show (3 : ℝ) / 4 ≤ 1 by norm_num)
          nlinarith [hFlLe, hQle, hx34, hx16]
        calc
          Real.log (⌊2 * Q⌋₊ : ℝ) ≤ Real.log (x ^ 2) :=
            Real.log_le_log (by exact_mod_cast (show 0 < ⌊2 * Q⌋₊ by omega)) hleX2
          _ = 2 * Real.log x := by rw [Real.log_pow]; ring
      have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans hbd
      have hlogNn : 0 ≤ Real.log (⌊2 * Q⌋₊ : ℝ) + 1 := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) by exact_mod_cast hfl1)
        linarith
      have hlogAdd : Real.log (⌊2 * Q⌋₊ : ℝ) + 1 ≤ 3 * Real.log x := by linarith
      have hpow : (Real.log (⌊2 * Q⌋₊ : ℝ) + 1) ^ 2 ≤ (3 * Real.log x) ^ 2 :=
        pow_le_pow_left₀ hlogNn hlogAdd 2
      calc
        (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ 1))
            ≤ (⌊2 * Q⌋₊ : ℝ) * (Real.log (⌊2 * Q⌋₊ : ℝ) + 1) ^ 2 := by simpa using h1
        _ ≤ (2 * Q) * (3 * Real.log x) ^ 2 :=
          mul_le_mul hFlLe hpow (sq_nonneg _) (by positivity)
    have hT1base : ((a.natAbs.divisors.card : ℝ) ^ (B₀ + r)) * (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ 1)) ≤
        (C_na / 2) * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 2 := by
      have h1 : ((a.natAbs.divisors.card : ℝ) ^ (B₀ + r)) * (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ 1)) ≤
          ((a.natAbs.divisors.card : ℝ) ^ (B₀ + r) + 1) * ((4 * x ^ ((3 : ℝ) / 4)) * (3 * Real.log x) ^ 2) := by
        refine mul_le_mul (by linarith) (hSumTauQ.trans ?_) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have hEq : ((a.natAbs.divisors.card : ℝ) ^ (B₀ + r) + 1) * ((4 * x ^ ((3 : ℝ) / 4)) * (3 * Real.log x) ^ 2) =
          (C_na / 2) * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 2 := by dsimp [C_na]; ring
      linarith
    have hPowFin : x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 2 ≤ x / (Real.log x) ^ A := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogXpos A)]
      have hL : (Real.log x) ^ 2 * (Real.log x) ^ A ≤ (Real.log x) ^ (A + 3) := by
        have hEq : (Real.log x) ^ 2 * (Real.log x) ^ A = (Real.log x) ^ (A + 2) := by
          rw [show A + 2 = 2 + A by ring, Real.rpow_add hlogXpos, Real.rpow_two]
        rw [hEq]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      calc
        x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 2 * (Real.log x) ^ A
            = x ^ ((3 : ℝ) / 4) * ((Real.log x) ^ 2 * (Real.log x) ^ A) := by ring
        _ ≤ x ^ ((3 : ℝ) / 4) * (Real.log x) ^ (A + 3) := mul_le_mul_of_nonneg_left hL (by positivity)
        _ ≤ x ^ ((3 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left hLog14 (by positivity)
        _ = x := by rw [← Real.rpow_add hxPos]; norm_num
    split_ifs
    · exact hT1base.trans (by
        have := mul_le_mul_of_nonneg_left hPowFin (show 0 ≤ C_na / 2 by positivity)
        linarith [show (C_na / 2) * (x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 2) =
            (C_na / 2) * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 2 by ring,
          show (C_na / 2) * (x / (Real.log x) ^ A) = (C_na / 2) * x / (Real.log x) ^ A by ring])
    · positivity

  have hLogXbd : Real.log (X : ℝ) ≤ 2 * Real.log x := by
    have hle : (X : ℝ) ≤ 2 * M_scale * x + (a.natAbs : ℝ) + 4 := by linarith [hXle, hxPos, hMscalePos]
    exact (Real.log_le_log (by exact_mod_cast (show 0 < X by omega)) hle).trans hLog2M
  have hDivSum : ∀ d : ℕ, (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ d)) ≤
      M_scale * (3 : ℝ) ^ (2 ^ d) * x * (Real.log x) ^ (2 ^ d) := by
    intro d
    have h1 := sum_divisors_pow_le_log d (by omega : 1 ≤ X)
    have hlogNn : 0 ≤ Real.log (X : ℝ) + 1 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast (show 1 ≤ X by omega))
      linarith
    have hpow := pow_le_pow_left₀ hlogNn (show Real.log (X : ℝ) + 1 ≤ 3 * Real.log x by linarith) (2 ^ d)
    rw [mul_pow] at hpow
    calc
      (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ d))
          ≤ (X : ℝ) * (Real.log (X : ℝ) + 1) ^ (2 ^ d) := h1
      _ ≤ (M_scale * x) * ((3 : ℝ) ^ (2 ^ d) * (Real.log x) ^ (2 ^ d)) :=
        mul_le_mul hXle hpow (by positivity) (by positivity)
      _ = M_scale * (3 : ℝ) ^ (2 ^ d) * x * (Real.log x) ^ (2 ^ d) := by ring
  have hShiftSum : (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
        ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 8)) ≤
      2 * (2 * M_scale + 1) * (3 : ℝ) ^ (2 ^ d2) * x * (Real.log x) ^ (2 ^ d2) := by
    let Y : ℕ := X + a.natAbs
    have hY1 : 1 ≤ Y := by dsimp [Y]; omega
    have hYle : (Y : ℝ) ≤ (2 * M_scale + 1) * x := by
      dsimp [Y]; push_cast; linarith [hXle, haLe, hxPos, hMscalePos]
    have h2to1 : (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
          ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 8)) ≤
        2 * ∑ m ∈ Finset.Icc 1 Y, ((m.divisors.card : ℝ) ^ 8) := by
      let Spos := ((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a)).filter (fun n : ℕ => a < (n : ℤ))
      let Sneg := ((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a)).filter (fun n : ℕ => ¬ a < (n : ℤ))
      have hSplitS := (Finset.sum_filter_add_sum_filter_not
        ((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a))
        (fun n : ℕ => a < (n : ℤ))
        (fun n : ℕ => ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 8))).symm
      have hSide : ∀ S : Finset ℕ, S ⊆ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a) →
          Set.InjOn (fun n : ℕ => ((n : ℤ) - a).natAbs) (S : Set ℕ) →
          (∑ n ∈ S, ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 8)) ≤
          ∑ m ∈ Finset.Icc 1 Y, ((m.divisors.card : ℝ) ^ 8) := by
        intro S hSsub hInj
        have hImg : S.image (fun n : ℕ => ((n : ℤ) - a).natAbs) ⊆ Finset.Icc 1 Y := by
          intro m hm
          obtain ⟨n, hnS, rfl⟩ := Finset.mem_image.mp hm
          obtain ⟨hnI, hne⟩ := Finset.mem_filter.mp (hSsub hnS)
          have hnX := (Finset.mem_Icc.mp hnI).2
          refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
          dsimp [Y]; omega
        rw [← Finset.sum_image (f := fun m : ℕ => ((m.divisors.card : ℝ) ^ 8))
          (fun x hx y hy h => hInj hx hy h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg hImg (fun _ _ _ => by positivity)
      have hP := hSide Spos (Finset.filter_subset _ _) (fun n₁ h1 n₂ h2 heq => by
        dsimp only at heq
        have ht1 := (Finset.mem_filter.mp h1).2
        have ht2 := (Finset.mem_filter.mp h2).2
        omega)
      have hN' := hSide Sneg (Finset.filter_subset _ _) (fun n₁ h1 n₂ h2 heq => by
        dsimp only at heq
        have ht1 := (Finset.mem_filter.mp h1).2
        have ht2 := (Finset.mem_filter.mp h2).2
        have hne1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        have hne2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
        omega)
      linarith
    have hYbd := sum_divisors_pow_le_log 8 hY1
    have hLogY : Real.log (Y : ℝ) ≤ 2 * Real.log x := by
      have hle : (Y : ℝ) ≤ 2 * M_scale * x + (a.natAbs : ℝ) + 4 := by
        dsimp [Y]; push_cast; linarith [hXle, hxPos, hMscalePos]
      exact (Real.log_le_log (by exact_mod_cast (show 0 < Y by omega)) hle).trans hLog2M
    have hlogNn : 0 ≤ Real.log (Y : ℝ) + 1 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (Y : ℝ) by exact_mod_cast hY1)
      linarith
    have hpow := pow_le_pow_left₀ hlogNn (show Real.log (Y : ℝ) + 1 ≤ 3 * Real.log x by linarith) (2 ^ 8)
    rw [mul_pow] at hpow
    calc
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
          ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 8))
          ≤ 2 * ((Y : ℝ) * (Real.log (Y : ℝ) + 1) ^ (2 ^ 8)) :=
        h2to1.trans (mul_le_mul_of_nonneg_left hYbd (by norm_num))
      _ ≤ 2 * (((2 * M_scale + 1) * x) * ((3 : ℝ) ^ (2 ^ 8) * (Real.log x) ^ (2 ^ 8))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hYle hpow (by positivity) (by positivity))
          (by norm_num)
      _ = 2 * (2 * M_scale + 1) * (3 : ℝ) ^ (2 ^ d2) * x * (Real.log x) ^ (2 ^ d2) := by
        dsimp [d2]; ring
  have hSqrtLogPow : ∀ m : ℕ, Real.sqrt ((Real.log x) ^ m) = (Real.log x) ^ ((m : ℝ) / 2) := by
    intro m
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.log x) m, ← Real.rpow_mul hlogXpos.le]
    congr 1; ring
  have hSqrtSqrtLogPow : ∀ m : ℕ,
      Real.sqrt (Real.sqrt ((Real.log x) ^ m)) = (Real.log x) ^ ((m : ℝ) / 4) := by
    intro m
    rw [hSqrtLogPow m, Real.sqrt_eq_rpow, ← Real.rpow_mul hlogXpos.le]
    congr 1; ring
  have hSqrtSqrtX : Real.sqrt (Real.sqrt x) = x ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hxPos.le]
    congr 1; norm_num
  have hBadSqrt : Real.sqrt (Bad.card : ℝ) ≤
      Real.sqrt B_bad * Real.sqrt x / (Real.log x) ^ ((C_K : ℝ) / 2) := by
    have h1 := Real.sqrt_le_sqrt hBadCard2
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hBbadNn, hSqrtLogPow C_K] at h1
    exact h1

  have hTerm2 :
      Real.sqrt (Bad.card : ℝ) *
        Real.sqrt (Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (4 * B₀ + 2 * r)))) *
        Real.sqrt (Real.sqrt (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
          ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * (1 + 1))))) ≤
      (C_t2 / 2) * x / (Real.log x) ^ A := by
    have hS1 : Real.sqrt (Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ d1))) ≤
        Real.sqrt (Real.sqrt (M_scale * (3 : ℝ) ^ (2 ^ d1))) *
          x ^ ((1 : ℝ) / 4) * (Real.log x) ^ (((2 ^ d1 : ℕ) : ℝ) / 4) := by
      have h1 := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (hDivSum d1))
      have hEq : Real.sqrt (Real.sqrt (M_scale * (3 : ℝ) ^ (2 ^ d1) * x * (Real.log x) ^ (2 ^ d1))) =
          Real.sqrt (Real.sqrt (M_scale * (3 : ℝ) ^ (2 ^ d1))) *
            x ^ ((1 : ℝ) / 4) * (Real.log x) ^ (((2 ^ d1 : ℕ) : ℝ) / 4) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          hSqrtSqrtX, hSqrtSqrtLogPow (2 ^ d1)]
      exact h1.trans_eq hEq
    have hS2 : Real.sqrt (Real.sqrt (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
          ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 8))) ≤
        Real.sqrt (Real.sqrt (2 * (2 * M_scale + 1) * (3 : ℝ) ^ (2 ^ d2))) *
          x ^ ((1 : ℝ) / 4) * (Real.log x) ^ (((2 ^ d2 : ℕ) : ℝ) / 4) := by
      have h1 := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hShiftSum)
      have hEq : Real.sqrt (Real.sqrt (2 * (2 * M_scale + 1) * (3 : ℝ) ^ (2 ^ d2) * x * (Real.log x) ^ (2 ^ d2))) =
          Real.sqrt (Real.sqrt (2 * (2 * M_scale + 1) * (3 : ℝ) ^ (2 ^ d2))) *
            x ^ ((1 : ℝ) / 4) * (Real.log x) ^ (((2 ^ d2 : ℕ) : ℝ) / 4) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          hSqrtSqrtX, hSqrtSqrtLogPow (2 ^ d2)]
      exact h1.trans_eq hEq
    have hLogRatio : (Real.log x) ^ (((2 ^ d1 : ℕ) : ℝ) / 4) * (Real.log x) ^ (((2 ^ d2 : ℕ) : ℝ) / 4) /
        (Real.log x) ^ ((C_K : ℝ) / 2) ≤ 1 / (Real.log x) ^ A := by
      rw [← Real.rpow_add hlogXpos, div_le_div_iff₀ (Real.rpow_pos_of_pos hlogXpos _) (Real.rpow_pos_of_pos hlogXpos _),
        one_mul, ← Real.rpow_add hlogXpos]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have hd2v : ((2 ^ d2 : ℕ) : ℝ) = 256 := by dsimp [d2]
      have hd1v : ((2 ^ d1 : ℕ) : ℝ) = (2 : ℝ) ^ d1 := by push_cast; rfl
      rw [hd1v, hd2v]; linarith
    have hXmul : Real.sqrt x * x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) = x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hxPos, ← Real.rpow_add hxPos]; norm_num
    have hBadRhsNn : 0 ≤ Real.sqrt B_bad * Real.sqrt x / (Real.log x) ^ ((C_K : ℝ) / 2) :=
      div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.rpow_nonneg hlogXpos.le _)
    have hS1RhsNn : 0 ≤ Real.sqrt (Real.sqrt (M_scale * (3 : ℝ) ^ (2 ^ d1))) *
        x ^ ((1 : ℝ) / 4) * (Real.log x) ^ (((2 ^ d1 : ℕ) : ℝ) / 4) :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hxPos.le _)) (Real.rpow_nonneg hlogXpos.le _)
    have hProd := mul_le_mul (mul_le_mul hBadSqrt hS1 (Real.sqrt_nonneg _) hBadRhsNn) hS2
      (Real.sqrt_nonneg _) (mul_nonneg hBadRhsNn hS1RhsNn)
    have hReorg :
        (Real.sqrt B_bad * Real.sqrt x / (Real.log x) ^ ((C_K : ℝ) / 2)) *
          (Real.sqrt (Real.sqrt (M_scale * (3 : ℝ) ^ (2 ^ d1))) *
            x ^ ((1 : ℝ) / 4) * (Real.log x) ^ (((2 ^ d1 : ℕ) : ℝ) / 4)) *
          (Real.sqrt (Real.sqrt (2 * (2 * M_scale + 1) * (3 : ℝ) ^ (2 ^ d2))) *
            x ^ ((1 : ℝ) / 4) * (Real.log x) ^ (((2 ^ d2 : ℕ) : ℝ) / 4)) =
        (C_t2 / 2) * (Real.sqrt x * x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4)) *
          ((Real.log x) ^ (((2 ^ d1 : ℕ) : ℝ) / 4) * (Real.log x) ^ (((2 ^ d2 : ℕ) : ℝ) / 4) /
            (Real.log x) ^ ((C_K : ℝ) / 2)) := by
      dsimp [C_t2]; ring
    rw [hReorg, hXmul] at hProd
    have hCt2Nn : 0 ≤ C_t2 / 2 :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (by norm_num)
    calc
      _ ≤ (C_t2 / 2) * x * ((Real.log x) ^ (((2 ^ d1 : ℕ) : ℝ) / 4) * (Real.log x) ^ (((2 ^ d2 : ℕ) : ℝ) / 4) /
            (Real.log x) ^ ((C_K : ℝ) / 2)) := hProd
      _ ≤ (C_t2 / 2) * x * (1 / (Real.log x) ^ A) :=
        mul_le_mul_of_nonneg_left hLogRatio (mul_nonneg hCt2Nn hxPos.le)
      _ = (C_t2 / 2) * x / (Real.log x) ^ A := by ring

  have hTerm3 :
      (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ 1) / (Nat.totient q : ℝ)) *
        (Real.sqrt (Bad.card : ℝ) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (2 * B₀ + r)))) ≤
      (C_t3 / 2) * x / (Real.log x) ^ A := by
    have hPhi1 : (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ 1) / (Nat.totient q : ℝ)) ≤
        C_phi * (2 : ℝ) ^ 3 * (Real.log x) ^ 3 := by
      have h1 := hPhiBd Q hQge1
      have hmaxLe : max Q 3 ≤ x ^ 2 := by
        have hx34 : x ^ ((3 : ℝ) / 4) ≤ x := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (show (3 : ℝ) / 4 ≤ 1 by norm_num)
        exact max_le (by nlinarith only [hQle, hx34, hx16]) (by nlinarith only [hx16])
      have hlogMax : Real.log (max Q 3) ≤ 2 * Real.log x := by
        calc
          Real.log (max Q 3) ≤ Real.log (x ^ 2) := Real.log_le_log (by positivity) hmaxLe
          _ = 2 * Real.log x := by rw [Real.log_pow]; ring
      have hpow := pow_le_pow_left₀ (Real.log_nonneg (by linarith [le_max_right Q 3])) hlogMax 3
      rw [mul_pow] at hpow
      have h1' : (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ 1) / (Nat.totient q : ℝ)) ≤
          C_phi * (Real.log (max Q 3)) ^ 3 := by simpa using h1
      calc
        _ ≤ C_phi * ((2 : ℝ) ^ 3 * (Real.log x) ^ 3) := h1'.trans (mul_le_mul_of_nonneg_left hpow hCphiPos.le)
        _ = C_phi * (2 : ℝ) ^ 3 * (Real.log x) ^ 3 := by ring
    have hS3 : Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ d3)) ≤
        Real.sqrt (M_scale * (3 : ℝ) ^ (2 ^ d3)) *
          Real.sqrt x * (Real.log x) ^ (((2 ^ d3 : ℕ) : ℝ) / 2) := by
      have h1 := Real.sqrt_le_sqrt (hDivSum d3)
      have hEq : Real.sqrt (M_scale * (3 : ℝ) ^ (2 ^ d3) * x * (Real.log x) ^ (2 ^ d3)) =
          Real.sqrt (M_scale * (3 : ℝ) ^ (2 ^ d3)) *
            Real.sqrt x * (Real.log x) ^ (((2 ^ d3 : ℕ) : ℝ) / 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), hSqrtLogPow (2 ^ d3)]
      exact h1.trans_eq hEq
    have hLogRatio : (Real.log x) ^ 3 * (Real.log x) ^ (((2 ^ d3 : ℕ) : ℝ) / 2) /
        (Real.log x) ^ ((C_K : ℝ) / 2) ≤ 1 / (Real.log x) ^ A := by
      have h3eq : (Real.log x) ^ 3 = (Real.log x) ^ (3 : ℝ) := (Real.rpow_natCast _ 3).symm
      rw [h3eq, ← Real.rpow_add hlogXpos,
        div_le_div_iff₀ (Real.rpow_pos_of_pos hlogXpos _) (Real.rpow_pos_of_pos hlogXpos _),
        one_mul, ← Real.rpow_add hlogXpos]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have hd3le : (2 : ℕ) ^ d3 ≤ (2 : ℕ) ^ d1 := Nat.pow_le_pow_right (by norm_num) (by dsimp [d3, d1]; omega)
      have hd3leR : ((2 ^ d3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ d1 := by
        have : ((2 ^ d3 : ℕ) : ℝ) ≤ ((2 ^ d1 : ℕ) : ℝ) := by exact_mod_cast hd3le
        simpa using this
      linarith
    have hBadRhsNn : 0 ≤ Real.sqrt B_bad * Real.sqrt x / (Real.log x) ^ ((C_K : ℝ) / 2) :=
      div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.rpow_nonneg hlogXpos.le _)
    have hPhiRhsNn : 0 ≤ C_phi * (2 : ℝ) ^ 3 * (Real.log x) ^ 3 := by positivity
    have hProd := mul_le_mul hPhi1 (mul_le_mul hBadSqrt hS3 (Real.sqrt_nonneg _) hBadRhsNn)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hPhiRhsNn
    have hReorg :
        (C_phi * (2 : ℝ) ^ 3 * (Real.log x) ^ 3) *
          ((Real.sqrt B_bad * Real.sqrt x / (Real.log x) ^ ((C_K : ℝ) / 2)) *
           (Real.sqrt (M_scale * (3 : ℝ) ^ (2 ^ d3)) *
             Real.sqrt x * (Real.log x) ^ (((2 ^ d3 : ℕ) : ℝ) / 2))) =
        (C_t3 / 2) * (Real.sqrt x * Real.sqrt x) *
          ((Real.log x) ^ 3 * (Real.log x) ^ (((2 ^ d3 : ℕ) : ℝ) / 2) / (Real.log x) ^ ((C_K : ℝ) / 2)) := by
      dsimp [C_t3]; ring
    rw [hReorg, Real.mul_self_sqrt hxPos.le] at hProd
    have hCt3Nn : 0 ≤ C_t3 / 2 :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)) (by norm_num)
    calc
      _ ≤ (C_t3 / 2) * x * ((Real.log x) ^ 3 * (Real.log x) ^ (((2 ^ d3 : ℕ) : ℝ) / 2) /
            (Real.log x) ^ ((C_K : ℝ) / 2)) := hProd
      _ ≤ (C_t3 / 2) * x * (1 / (Real.log x) ^ A) := mul_le_mul_of_nonneg_left hLogRatio (mul_nonneg hCt3Nn hxPos.le)
      _ = (C_t3 / 2) * x / (Real.log x) ^ A := by ring
  have hSum3 : (C_na / 2) * x / (Real.log x) ^ A + (C_t2 / 2) * x / (Real.log x) ^ A +
      (C_t3 / 2) * x / (Real.log x) ^ A ≤ ((C_na + C_t2 + C_t3 + 1) / 2) * x / (Real.log x) ^ A := by
    have hEq : (C_na / 2) * x / (Real.log x) ^ A + (C_t2 / 2) * x / (Real.log x) ^ A +
        (C_t3 / 2) * x / (Real.log x) ^ A = ((C_na + C_t2 + C_t3) / 2) * x / (Real.log x) ^ A := by ring
    rw [hEq]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hxPos.le) (by positivity)
  linarith [hSS, hTerm1, hTerm2, hTerm3, hSum3]

theorem sg_separation_monomial_apC {r : ℕ} (B₀ W_max : ℕ) (a : ℤ) (A c₂ : ℝ)
    (hA0 : 0 < A) (hc2 : 0 < c₂) :
    let C_K : ℕ := ⌈2 * A + (2 : ℝ) ^ (4 * B₀ + 2 * r) + 300⌉₊
    ∃ C_err : ℝ, 0 < C_err ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ : ℝ) (N : Fin r → ℝ) (constraints : List (MonomialConstraint r))
        (α : (Fin r → ℕ) → ℂ),
        x₀ ≤ x → 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) →
        (∀ i, 1 ≤ N i) → (∏ i : Fin r, N i) ≤ c₂ * x →
        (constraints.map MonomialConstraint.sepWidth).sum ≤ W_max →
        (∀ c ∈ constraints, (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ N c.pivot) →
        (∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin r, n i).divisors.card : ℝ) ^ B₀) →
        let K := ⌊(Real.log x) ^ C_K⌋₊
        (∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ (dyadicBox N).filter (fun n => ∀ c ∈ constraints, c.holds n),
                α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖) ≤
        C_err * x / (Real.log x) ^ A +
        ∑ j ∈ (Fintype.piFinset fun _ : Fin r => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
          ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖ := by
  intro C_K
  obtain ⟨C_phi, hCphiPos, hPhiBd⟩ := sum_dyadicIoc_tau_pow_div_totient_le 1
  let d1 : ℕ := 4 * B₀ + 2 * r
  let d2 : ℕ := 8
  let d3 : ℕ := 2 * B₀ + r
  let M_scale : ℝ := (2 : ℝ) ^ r * c₂
  have hMscalePos : 0 < M_scale := by positivity
  have hEvLog : ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ (A + 3) ≤ x ^ ((1 : ℝ) / 4) ∧
      (2 * W_max + 4 : ℝ) ≤ (Real.log x) ^ C_K ∧
      max 3 (2 * M_scale + (a.natAbs : ℝ) + 4) ≤ x ∧
      Real.log (2 * M_scale * x + (a.natAbs : ℝ) + 4) ≤ 2 * Real.log x := by
    have h1 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (A + 3) ≤ x ^ ((1 : ℝ) / 4) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (A + 3) (by norm_num : (0 : ℝ) < 1 / 4)).bound
        (show (0 : ℝ) < 1 by norm_num)
      filter_upwards [ho, eventually_gt_atTop (1 : ℝ)] with x hx hx1
      have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1.le
      simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog0 _),
        abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _)] using hx
    have h2 : ∀ᶠ x : ℝ in atTop, (2 * W_max + 4 : ℝ) ≤ (Real.log x) ^ C_K := by
      have hCK1 : 1 ≤ C_K := by
        have hGe1 : (1 : ℝ) ≤ 2 * A + (2 : ℝ) ^ (4 * B₀ + 2 * r) + 300 := by
          linarith [hA0, show (0 : ℝ) ≤ (2 : ℝ) ^ (4 * B₀ + 2 * r) by positivity]
        have : (1 : ℝ) ≤ (C_K : ℝ) := hGe1.trans (Nat.le_ceil _)
        exact_mod_cast this
      filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 2 (2 * W_max + 4 : ℝ))] with x hx
      have hge1 : (1 : ℝ) ≤ Real.log x := (show (1 : ℝ) ≤ 2 by norm_num).trans ((le_max_left _ _).trans hx)
      calc
        (2 * W_max + 4 : ℝ) ≤ (Real.log x) ^ 1 := by rw [pow_one]; exact (le_max_right _ _).trans hx
        _ ≤ (Real.log x) ^ C_K := pow_le_pow_right₀ hge1 hCK1
    have h3 := eventually_ge_atTop (max 3 (2 * M_scale + (a.natAbs : ℝ) + 4))
    have h4 : ∀ᶠ x : ℝ in atTop, Real.log (2 * M_scale * x + (a.natAbs : ℝ) + 4) ≤ 2 * Real.log x := by
      filter_upwards [eventually_ge_atTop (max 2 (2 * M_scale + (a.natAbs : ℝ) + 4))] with x hx
      have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
      have hlin : 2 * M_scale * x + (a.natAbs : ℝ) + 4 ≤ x ^ 2 := by
        have hbig : 2 * M_scale + (a.natAbs : ℝ) + 4 ≤ x := (le_max_right _ _).trans hx
        nlinarith [hx2, hMscalePos]
      calc
        Real.log (2 * M_scale * x + (a.natAbs : ℝ) + 4) ≤ Real.log (x ^ 2) :=
          Real.log_le_log (by positivity) hlin
        _ = 2 * Real.log x := by rw [Real.log_pow]; ring
    filter_upwards [h1, h2, h3, h4] with x a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4⟩
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEvLog
  let x₀ : ℝ := max 16 (max x₁ (3 / M_scale + 4))
  let C_na : ℝ := 2 * (((a.natAbs.divisors.card : ℝ) ^ (B₀ + r) + 1) * 36)
  let B_bad : ℝ := 6 * (2 : ℝ) ^ r * ((W_max : ℝ) + 1) * c₂
  let C_t2 : ℝ := 2 * Real.sqrt B_bad *
    Real.sqrt (Real.sqrt (M_scale * (3 : ℝ) ^ (2 ^ d1))) *
    Real.sqrt (Real.sqrt (2 * (2 * M_scale + 1) * (3 : ℝ) ^ (2 ^ d2)))
  let C_t3 : ℝ := 2 * (C_phi * (2 : ℝ) ^ 3) * Real.sqrt B_bad *
    Real.sqrt (M_scale * (3 : ℝ) ^ (2 ^ d3))
  let C_err : ℝ := C_na + C_t2 + C_t3 + 1
  refine ⟨C_err, by positivity, x₀, le_max_left _ _, ?_⟩
  intro x Q₁ Q₂ N constraints α hx hQ1 hQ2 hQprod hN hNprod hWsum hPivot hα K
  obtain ⟨hLog14, hLogCK, hxBig, hLog2M⟩ := hx₁ x ((le_max_left _ _).trans ((le_max_right 16 _).trans hx))
  have hx16 : 16 ≤ x := (le_max_left 16 _).trans hx
  have hxPos : 0 < x := by linarith
  have hlogXpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hKge : 2 * W_max + 2 ≤ K := by
    have hlt := Nat.lt_floor_add_one ((Real.log x) ^ C_K)
    have h1 : (2 * W_max + 3 : ℝ) < (K : ℝ) + 1 := by linarith
    have h2 : (2 * W_max + 2 : ℝ) < (K : ℝ) := by linarith
    have h3 : ((2 * W_max + 2 : ℕ) : ℝ) < (K : ℝ) := by push_cast; linarith
    exact Nat.le_of_lt (by exact_mod_cast h3)
  have hK1 : 1 ≤ K := by omega
  have hKgeHalf : (1 / 2) * (Real.log x) ^ C_K ≤ (K : ℝ) := by
    have h1 : (Real.log x) ^ C_K < (K : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 2 ≤ K by omega)
    linarith
  have hKc : ∀ c ∈ constraints, 2 * c.sepWidth ≤ K ∧ (K : ℝ) ≤ N c.pivot := by
    intro c hc
    have hle : c.sepWidth ≤ (constraints.map MonomialConstraint.sepWidth).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hc)
    exact ⟨by omega, hPivot c hc⟩
  obtain ⟨Bad, hBadSub, hBadCard, hSplit⟩ := sg_separation_monomial_split_apC a Q₁ Q₂ hN constraints hK1 hKc α
  have hBadSumLe :
      (∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ Bad, α n * apWeightC a (q₁ * q₂) (∏ i : Fin r, n i)‖) ≤
      C_err * x / (Real.log x) ^ A := by
    let X : ℕ := ⌊M_scale * x⌋₊
    have hX3 : 3 ≤ X := by
      apply Nat.le_floor
      have h1 : 3 / M_scale + 4 ≤ x := (le_max_right _ _).trans ((le_max_right 16 _).trans hx)
      have h2 := mul_le_mul_of_nonneg_left h1 hMscalePos.le
      rw [mul_add, mul_div_cancel₀ _ hMscalePos.ne'] at h2
      norm_num; linarith
    have hXle : (X : ℝ) ≤ M_scale * x := Nat.floor_le (by positivity)
    have hProdBd : ∀ n ∈ dyadicBox N, 1 ≤ (∏ i : Fin r, n i) ∧ (∏ i : Fin r, n i) ≤ X := by
      intro n hn
      constructor
      · refine Finset.one_le_prod fun i _ => ?_
        have h1 := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn i)).1
        omega
      · apply Nat.le_floor
        rw [Nat.cast_prod]
        calc
          (∏ i : Fin r, (n i : ℝ)) ≤ ∏ i : Fin r, (2 * N i) := by
            refine sg0_prod_le_prod_nonneg (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
            have hhi := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn i)).2
            exact (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by linarith [hN i]))
          _ = (2 : ℝ) ^ r * (∏ i : Fin r, N i) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
          _ ≤ M_scale * x := by
            dsimp [M_scale]
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hNprod (by positivity)
    have hBadCard2 : (Bad.card : ℝ) ≤ B_bad * x / (Real.log x) ^ C_K := by
      have hW : ((constraints.map MonomialConstraint.sepWidth).sum : ℝ) ≤ (W_max : ℝ) + 1 := by
        have : ((constraints.map MonomialConstraint.sepWidth).sum : ℝ) ≤ (W_max : ℝ) := by exact_mod_cast hWsum
        linarith
      calc
        (Bad.card : ℝ) ≤ 3 * (2 : ℝ) ^ r * ((constraints.map MonomialConstraint.sepWidth).sum : ℝ) *
            (∏ i : Fin r, N i) / (K : ℝ) := hBadCard
        _ ≤ 3 * (2 : ℝ) ^ r * ((W_max : ℝ) + 1) * (c₂ * x) / ((1 / 2) * (Real.log x) ^ C_K) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) hKgeHalf
          have h1 : 3 * (2 : ℝ) ^ r * ((constraints.map MonomialConstraint.sepWidth).sum : ℝ) ≤
              3 * (2 : ℝ) ^ r * ((W_max : ℝ) + 1) := mul_le_mul_of_nonneg_left hW (by positivity)
          exact mul_le_mul h1 hNprod (Finset.prod_nonneg fun i _ => by linarith [hN i]) (by positivity)
        _ = B_bad * x / (Real.log x) ^ C_K := by
          dsimp [B_bad]; field_simp [(pow_pos hlogXpos C_K).ne']; ring
    have haLe : (a.natAbs : ℝ) ≤ x := by
      have h1 : 2 * M_scale + (a.natAbs : ℝ) + 4 ≤ x := (le_max_right _ _).trans hxBig
      linarith
    have hCKge : 2 * A + (2 : ℝ) ^ (4 * B₀ + 2 * r) + 300 ≤ (C_K : ℝ) :=
      Nat.le_ceil (2 * A + (2 : ℝ) ^ (4 * B₀ + 2 * r) + 300)
    have hTwo := first_pair a hQ1 hQ2
      (fun q => ‖∑ n ∈ Bad, α n * apWeightC a q (∏ i : Fin r, n i)‖) (fun _ => norm_nonneg _)
    have hA1 := sg0_separation_bad_half_le B₀ C_K a A x (Q₁ * Q₂) C_phi M_scale B_bad N Bad α X
      hx16 hLog14 hLog2M haLe hMscalePos (by positivity) hCphiPos hPhiBd hCKge
      (by nlinarith [hQ1, hQ2]) (by linarith [hQprod, show (0 : ℝ) ≤ x ^ ((3 : ℝ) / 4) by positivity])
      hX3 hXle hBadSub hProdBd hα hBadCard2
    have hA2 := sg0_separation_bad_half_le B₀ C_K a A x (2 * (Q₁ * Q₂)) C_phi M_scale B_bad N Bad α X
      hx16 hLog14 hLog2M haLe hMscalePos (by positivity) hCphiPos hPhiBd hCKge
      (by nlinarith [hQ1, hQ2]) (by linarith) hX3 hXle hBadSub hProdBd hα hBadCard2
    simp only [pow_one] at hA1 hA2
    rw [← mul_assoc] at hA2
    change _ ≤ (C_err / 2) * x / (Real.log x) ^ A at hA1 hA2
    have hHalfSum : (C_err / 2) * x / (Real.log x) ^ A + (C_err / 2) * x / (Real.log x) ^ A =
        C_err * x / (Real.log x) ^ A := by ring
    exact hTwo.trans ((add_le_add hA1 hA2).trans_eq hHalfSum)
  linarith [hSplit, hBadSumLe]

end
end Conjectures.Goldbach.Maynard11over21.Single

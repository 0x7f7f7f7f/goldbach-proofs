import Mathlib
import Conjectures.EdgePublic.TothRefreshedDiagramPath
import Conjectures.EdgePublic.TothStationaryMixingOrder.KernelL1
import Conjectures.EdgePublic.TothStationaryMixingOrder.PermCycles
import Conjectures.EdgePublic.TothStationaryMixingOrder.StickCoupling
import Conjectures.EdgePublic.TothStationaryMixingOrder.SemigroupAndLower
import Conjectures.EdgePublic.TothStationaryMixingOrder.RewiringMartingale

open scoped BigOperators
open Filter RefreshPath

noncomputable section

namespace TothMixing

/-! ### Section 7a: `ℓ^∞` contraction of `rank`, cycle layout, outgoing arc rewiring, and finite moment bounds -/

lemma rank_linf_lip {x y : Y} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hsx : Summable x) (hsy : Summable y) {δ : ℝ} (hδ : 0 ≤ δ)
    (hxy : ∀ i, |x i - y i| ≤ δ) (n : ℕ) : |rank x n - rank y n| ≤ δ := by
  let M : ℝ := max (∑' k, x k) (∑' k, y k)
  have hxM : ∀ i, x i ≤ M := fun i => (hsx.le_tsum i fun k _ => hx k).trans (le_max_left _ _)
  have hyM : ∀ i, y i ≤ M := fun i => (hsy.le_tsum i fun k _ => hy k).trans (le_max_right _ _)
  exact rank_close_any hδ hxM hyM hxy n

lemma sum_cycles_eq {k : ℕ} {M : Type*} [AddCommMonoid M] (τ : G k) (f : Fin k → M) :
    ∑ D ∈ cycles τ, ∑ i ∈ D, f i = ∑ i : Fin k, f i := by
  have h := Finset.sum_biUnion (s := cycles τ) (t := id) (f := f)
    (fun _ h₁ _ h₂ hne => cyc_disjoint_of_ne τ h₁ h₂ hne)
  rw [biUnion_cycles τ] at h
  exact h.symm

lemma EN_sum_cycle_sq {k : ℕ} (d : Fin k → ℝ) :
    EN (fun τ : G k => ∑ D ∈ cycles τ, (∑ i ∈ D, d i) ^ 2) =
      (1 / 2 : ℝ) * ∑ i : Fin k, d i ^ 2 + (1 / 2 : ℝ) * (∑ i : Fin k, d i) ^ 2 := by
  have hexp : ∀ τ : G k, ∑ D ∈ cycles τ, (∑ i ∈ D, d i) ^ 2 =
      ∑ i : Fin k, d i ^ 2 + ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
        if τ.SameCycle i j then d i * d j else 0 := fun τ => by
    have hsplit : ∀ D ∈ cycles τ, (∑ i ∈ D, d i) ^ 2 =
        ∑ i ∈ D, d i ^ 2 + ∑ i ∈ D, ∑ j ∈ D.erase i, d i * d j := fun D _ => by
      rw [sq, Finset.sum_mul]
      have h1 : ∀ i ∈ D, d i * ∑ j ∈ D, d j = d i ^ 2 + ∑ j ∈ D.erase i, d i * d j := fun i hi => by
        rw [Finset.mul_sum, ← Finset.add_sum_erase D (fun j => d i * d j) hi, sq]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, sum_cycles_eq τ]
    congr 1
    have hbi2 : ∑ D ∈ cycles τ, ∑ i ∈ D, ∑ j ∈ D.erase i, d i * d j =
        ∑ D ∈ cycles τ, ∑ i ∈ D, ∑ j ∈ Finset.univ.erase i, if τ.SameCycle i j then d i * d j else 0 := by
      refine Finset.sum_congr rfl fun D hD => Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨a₀, _, rfl⟩ := Finset.mem_image.mp hD
      have hDeq : cyc τ a₀ = cyc τ i := (cyc_eq_iff τ a₀ i).mpr ((mem_cyc_iff τ a₀ i).mp hi)
      rw [hDeq, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true, mem_cyc_iff]
    rw [hbi2, sum_cycles_eq τ]
  have hEN_eq : EN (fun τ : G k => ∑ D ∈ cycles τ, (∑ i ∈ D, d i) ^ 2) =
      ∑ i : Fin k, d i ^ 2 + ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
        EN (fun τ : G k => if τ.SameCycle i j then d i * d j else 0) := by
    simp_rw [hexp]
    rw [EN_add, EN_const]; congr 1
    simp only [EN, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hEN_eq]
  have hterm : ∀ i : Fin k, ∀ j ∈ Finset.univ.erase i,
      EN (fun τ : G k => if τ.SameCycle i j then d i * d j else 0) = (1 / 2 : ℝ) * (d i * d j) := fun i j hj => by
    have hne : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
    have hrew : (fun τ : G k => if τ.SameCycle i j then d i * d j else 0) =
        fun τ => (d i * d j) * (if τ.SameCycle i j then (1 : ℝ) else 0) := funext fun τ => by split_ifs <;> ring
    rw [hrew, EN_smul, EN_sameCycle_eq_half hne]; ring
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => hterm i j hj]
  have hsq : (∑ i : Fin k, d i) ^ 2 = ∑ i : Fin k, d i ^ 2 + ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, d i * d j := by
    rw [sq, Finset.sum_mul]
    have h1 : ∀ i : Fin k, d i * ∑ j : Fin k, d j = d i ^ 2 + ∑ j ∈ Finset.univ.erase i, d i * d j := fun i => by
      rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ (fun j => d i * d j) (Finset.mem_univ i), sq]
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib]
  have hhalf : ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, (1 / 2 : ℝ) * (d i * d j) =
      (1 / 2 : ℝ) * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, d i * d j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  rw [hhalf, hsq]; ring

lemma multisetToY_diff_sq_le {N k : ℕ} (hN : 0 < N) {f : Y → ℝ} (hf : bl f)
    (U_ms : Multiset ℕ) (a b : Fin k → ℕ) (τ : G k)
    (hsum1 : (U_ms + (cycles τ).val.map (fun D => ∑ i ∈ D, a i)).sum = N)
    (hsum2 : ((cycles τ).val.map (fun D => ∑ i ∈ D, b i)).sum = N) :
    (f (multisetToY N (U_ms + (cycles τ).val.map (fun D => ∑ i ∈ D, a i))) -
     f (multisetToY N ((cycles τ).val.map (fun D => ∑ i ∈ D, b i)))) ^ 2 ≤
      ((U_ms.sum : ℝ) / (N : ℝ)) ^ 2 +
        ∑ D ∈ cycles τ, (∑ i ∈ D, ((a i : ℝ) - (b i : ℝ)) / (N : ℝ)) ^ 2 := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let cs : List (Finset (Fin k)) := (cycles τ).toList
  let ul : List ℕ := U_ms.toList
  let l1 : List ℕ := cs.map (fun D => ∑ i ∈ D, a i) ++ ul
  let l2 : List ℕ := cs.map (fun D => ∑ i ∈ D, b i)
  have hl1_coe : (l1 : Multiset ℕ) = U_ms + (cycles τ).val.map (fun D => ∑ i ∈ D, a i) := by
    dsimp only [l1, cs, ul]
    rw [← Multiset.coe_add, ← Multiset.map_coe, Finset.coe_toList, Multiset.coe_toList, add_comm]
  have hl2_coe : (l2 : Multiset ℕ) = (cycles τ).val.map (fun D => ∑ i ∈ D, b i) := by
    dsimp only [l2, cs]
    rw [← Multiset.map_coe, Finset.coe_toList]
  have hl1_sum : l1.sum = N := by rw [← Multiset.sum_coe, hl1_coe, hsum1]
  have hl2_sum : l2.sum = N := by rw [← Multiset.sum_coe, hl2_coe, hsum2]
  rw [← hl1_coe, ← hl2_coe, ← rank_list_eq_multisetToY hN l1 hl1_sum, ← rank_list_eq_multisetToY hN l2 hl2_sum]
  let x : Y := fun r => ((l1.getD r 0 : ℕ) : ℝ) / (N : ℝ)
  let y : Y := fun r => ((l2.getD r 0 : ℕ) : ℝ) / (N : ℝ)
  let B : ℝ := Real.sqrt (((U_ms.sum : ℝ) / (N : ℝ)) ^ 2 +
    ∑ D ∈ cycles τ, (∑ i ∈ D, ((a i : ℝ) - (b i : ℝ)) / (N : ℝ)) ^ 2)
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hB_sq : B ^ 2 = ((U_ms.sum : ℝ) / (N : ℝ)) ^ 2 +
      ∑ D ∈ cycles τ, (∑ i ∈ D, ((a i : ℝ) - (b i : ℝ)) / (N : ℝ)) ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hxy : ∀ r : ℕ, |x r - y r| ≤ B := fun r => by
    suffices hsq : (x r - y r) ^ 2 ≤ B ^ 2 by
      have h1 : |x r - y r| ^ 2 ≤ B ^ 2 := by rwa [sq_abs]
      exact le_of_sq_le_sq h1 hB_nn
    rw [hB_sq]
    by_cases hr : r < cs.length
    · have hl1_r : l1.getD r 0 = ∑ i ∈ cs[r], a i := by
        dsimp only [l1]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp [hr]),
          List.getElem_map]
      have hl2_r : l2.getD r 0 = ∑ i ∈ cs[r], b i := by
        dsimp only [l2]
        rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_map]
      have hdiff : x r - y r = ∑ i ∈ cs[r], ((a i : ℝ) - (b i : ℝ)) / (N : ℝ) := by
        dsimp only [x, y]; rw [hl1_r, hl2_r, ← sub_div, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib,
          Finset.sum_div]
      rw [hdiff]
      have hmem : cs[r] ∈ cycles τ := Finset.mem_toList.mp (List.getElem_mem hr)
      have hle := Finset.single_le_sum (f := fun D => (∑ i ∈ D, ((a i : ℝ) - (b i : ℝ)) / (N : ℝ)) ^ 2)
        (fun _ _ => sq_nonneg _) hmem
      linarith [sq_nonneg ((U_ms.sum : ℝ) / (N : ℝ))]
    · have hl2_r : l2.getD r 0 = 0 := List.getD_eq_default _ _ (by simp [l2]; omega)
      have hy0 : y r = 0 := by dsimp only [y]; rw [hl2_r]; simp
      rw [hy0, sub_zero]
      have hxr_le : x r ≤ (U_ms.sum : ℝ) / (N : ℝ) := by
        dsimp only [x]
        refine div_le_div_of_nonneg_right ?_ hNR.le
        norm_cast
        by_cases hr1 : r < l1.length
        · rw [List.getD_eq_getElem _ _ hr1]
          have hmem : l1[r] ∈ ul := by
            dsimp only [l1]
            rw [List.getElem_append_right (by simp; omega)]
            exact List.getElem_mem _
          have hmemM : l1[r] ∈ U_ms := Multiset.mem_toList.mp hmem
          exact Multiset.le_sum_of_mem hmemM
        · rw [List.getD_eq_default _ _ (not_lt.mp hr1)]; exact Nat.zero_le _
      have hxr_nn : 0 ≤ x r := by dsimp only [x]; positivity
      have hsq1 : (x r) ^ 2 ≤ ((U_ms.sum : ℝ) / (N : ℝ)) ^ 2 :=
        sq_le_sq' (by linarith [div_nonneg (Nat.cast_nonneg U_ms.sum) hNR.le]) hxr_le
      linarith [Finset.sum_nonneg (s := cycles τ) fun D _ => sq_nonneg (∑ i ∈ D, ((a i : ℝ) - (b i : ℝ)) / (N : ℝ))]
  have hsx : Summable x := summable_of_ne_finset_zero (s := Finset.range l1.length) fun r hr => by
    dsimp only [x]; rw [List.getD_eq_default _ _ (not_lt.mp (mt Finset.mem_range.mpr hr))]; simp
  have hsy : Summable y := summable_of_ne_finset_zero (s := Finset.range l2.length) fun r hr => by
    dsimp only [y]; rw [List.getD_eq_default _ _ (not_lt.mp (mt Finset.mem_range.mpr hr))]; simp
  have hlip := hf.2 (rank x) (rank y) B (rank_linf_lip (fun _ => by positivity) (fun _ => by positivity) hsx hsy hB_nn hxy)
  calc (f (rank x) - f (rank y)) ^ 2 = |f (rank x) - f (rank y)| ^ 2 := (sq_abs _).symm
    _ ≤ B ^ 2 := sq_le_sq' (by linarith [abs_nonneg (f (rank x) - f (rank y))]) hlip
    _ = ((U_ms.sum : ℝ) / (N : ℝ)) ^ 2 +
          ∑ D ∈ cycles τ, (∑ i ∈ D, ((a i : ℝ) - (b i : ℝ)) / (N : ℝ)) ^ 2 := hB_sq

/-! ### Standard single `N`-cycle `gammaN`, first return times `retTime`, induced permutation, and rewired cycle multiset -/

def gammaN (N : ℕ) (hN : 0 < N) : G N :=
  { toFun := fun i => ⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩
    invFun := fun i => ⟨(i.val + N - 1) % N, Nat.mod_lt _ hN⟩
    left_inv := fun i => Fin.ext (by
      dsimp only
      have hi := i.isLt
      by_cases h : i.val + 1 = N
      · simp [h, Nat.mod_self, Nat.mod_eq_of_lt (by omega : N - 1 < N)]; omega
      · have hlt : i.val + 1 < N := by omega
        rw [Nat.mod_eq_of_lt hlt, show i.val + 1 + N - 1 = i.val + N by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi])
    right_inv := fun i => Fin.ext (by
      dsimp only
      have hi := i.isLt
      by_cases h : i.val = 0
      · simp [h, Nat.mod_eq_of_lt (by omega : N - 1 < N), Nat.sub_add_cancel hN]
      · have : i.val + N - 1 = (i.val - 1) + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < N),
          Nat.sub_add_cancel (by omega : 1 ≤ i.val), Nat.mod_eq_of_lt hi]) }

lemma gammaN_pow_apply {N : ℕ} (hN : 0 < N) (r : ℕ) (i : Fin N) :
    ((gammaN N hN ^ r) i).val = (i.val + r) % N := by
  induction r with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change (((gammaN N hN ^ r) i).val + 1) % N = (i.val + (r + 1)) % N
    rw [ih, Nat.mod_add_mod, add_assoc]

lemma cyc_gammaN {N : ℕ} (hN : 0 < N) (a : Fin N) : cyc (gammaN N hN) a = Finset.univ := by
  ext x; simp only [Finset.mem_univ, iff_true, mem_cyc_iff]
  refine ⟨((x.val + N - a.val : ℕ) : ℤ), Fin.ext ?_⟩
  rw [zpow_natCast, gammaN_pow_apply]
  have ha := a.isLt; have hx := x.isLt
  rw [show a.val + (x.val + N - a.val) = x.val + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

lemma cycles_gammaN {N : ℕ} (hN : 0 < N) : cycles (gammaN N hN) = {Finset.univ} := by
  ext C; simp only [cycles, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun ⟨a, ha⟩ => ha ▸ cyc_gammaN hN a, fun h => ⟨⟨0, hN⟩, h ▸ cyc_gammaN hN ⟨0, hN⟩⟩⟩

def retTime {k N : ℕ} (ρ : G N) (y : Fin k ↪ Fin N) (i : Fin k) : ℕ :=
  Nat.find (⟨cycLen ρ (y i), cycLen_pos ρ (y i),
    by rw [(orbit_period_props ρ (y i)).2.1]; exact ⟨i, rfl⟩⟩ :
      ∃ d : ℕ, 0 < d ∧ (ρ ^ d) (y i) ∈ Set.range y)

lemma retTime_pos {k N : ℕ} (ρ : G N) (y : Fin k ↪ Fin N) (i : Fin k) : 0 < retTime ρ y i :=
  (Nat.find_spec (⟨cycLen ρ (y i), cycLen_pos ρ (y i),
    by rw [(orbit_period_props ρ (y i)).2.1]; exact ⟨i, rfl⟩⟩ :
      ∃ d : ℕ, 0 < d ∧ (ρ ^ d) (y i) ∈ Set.range y)).1

lemma retTime_mem_range {k N : ℕ} (ρ : G N) (y : Fin k ↪ Fin N) (i : Fin k) :
    (ρ ^ retTime ρ y i) (y i) ∈ Set.range y :=
  (Nat.find_spec (⟨cycLen ρ (y i), cycLen_pos ρ (y i),
    by rw [(orbit_period_props ρ (y i)).2.1]; exact ⟨i, rfl⟩⟩ :
      ∃ d : ℕ, 0 < d ∧ (ρ ^ d) (y i) ∈ Set.range y)).2

lemma retTime_le_cycLen {k N : ℕ} (ρ : G N) (y : Fin k ↪ Fin N) (i : Fin k) :
    retTime ρ y i ≤ cycLen ρ (y i) :=
  Nat.find_min' _ ⟨cycLen_pos ρ (y i), by rw [(orbit_period_props ρ (y i)).2.1]; exact ⟨i, rfl⟩⟩

lemma retTime_min {k N : ℕ} (ρ : G N) (y : Fin k ↪ Fin N) (i : Fin k) {d : ℕ}
    (hd0 : 0 < d) (hd : d < retTime ρ y i) : (ρ ^ d) (y i) ∉ Set.range y :=
  fun hmem => Nat.find_min _ hd ⟨hd0, hmem⟩

def nextIdx {k N : ℕ} (ρ : G N) (y : Fin k ↪ Fin N) (i : Fin k) : Fin k :=
  (retTime_mem_range ρ y i).choose

lemma nextIdx_spec {k N : ℕ} (ρ : G N) (y : Fin k ↪ Fin N) (i : Fin k) :
    y (nextIdx ρ y i) = (ρ ^ retTime ρ y i) (y i) :=
  (retTime_mem_range ρ y i).choose_spec

lemma nextIdx_injective {k N : ℕ} (ρ : G N) (y : Fin k ↪ Fin N) :
    Function.Injective (nextIdx ρ y) := by
  intro i₁ i₂ h
  have heq : (ρ ^ retTime ρ y i₁) (y i₁) = (ρ ^ retTime ρ y i₂) (y i₂) := by
    rw [← nextIdx_spec, ← nextIdx_spec, h]
  have hd_eq : retTime ρ y i₁ = retTime ρ y i₂ := by
    have hp1 := retTime_pos ρ y i₁; have hp2 := retTime_pos ρ y i₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (ρ ^ (retTime ρ y i₂ - retTime ρ y i₁)) (y i₂) = y i₁ := by
        have hstep := congrArg (⇑((ρ ^ retTime ρ y i₁)⁻¹)) heq.symm
        simp only [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at hstep
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add,
          show -(retTime ρ y i₁ : ℤ) + (retTime ρ y i₂ : ℤ) = ((retTime ρ y i₂ - retTime ρ y i₁ : ℕ) : ℤ) by omega,
          zpow_natCast] at hstep
        exact hstep
      exact retTime_min ρ y i₂ (by omega) (by omega) ⟨i₁, h1.symm⟩
    · have h1 : (ρ ^ (retTime ρ y i₁ - retTime ρ y i₂)) (y i₁) = y i₂ := by
        have hstep := congrArg (⇑((ρ ^ retTime ρ y i₂)⁻¹)) heq
        simp only [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at hstep
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add,
          show -(retTime ρ y i₂ : ℤ) + (retTime ρ y i₁ : ℤ) = ((retTime ρ y i₁ - retTime ρ y i₂ : ℕ) : ℤ) by omega,
          zpow_natCast] at hstep
        exact hstep
      exact retTime_min ρ y i₁ (by omega) (by omega) ⟨i₂, h1.symm⟩
  rw [hd_eq] at heq
  exact y.injective ((ρ ^ retTime ρ y i₂).injective heq)

def inducedPerm {k N : ℕ} (ρ : G N) (y : Fin k ↪ Fin N) : G k :=
  Equiv.ofBijective (nextIdx ρ y) ((Finite.injective_iff_bijective).mp (nextIdx_injective ρ y))

def arc {k N : ℕ} (ρ : G N) (y : Fin k ↪ Fin N) (i : Fin k) : Finset (Fin N) :=
  (Finset.Icc 1 (retTime ρ y i)).image (fun r => (ρ ^ r) (y i))

lemma arc_card {k N : ℕ} (ρ : G N) (y : Fin k ↪ Fin N) (i : Fin k) :
    (arc ρ y i).card = retTime ρ y i := by
  unfold arc
  rw [Finset.card_image_of_injOn, Nat.card_Icc]; omega
  intro r₁ h1 r₂ h2 h
  have h1' := Finset.mem_Icc.mp h1; have h2' := Finset.mem_Icc.mp h2
  have hle := retTime_le_cycLen ρ y i
  have hinj := (orbit_period_props ρ (y i)).1
  have hper := (orbit_period_props ρ (y i)).2.1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hfix : (ρ ^ (r₂ - r₁)) (y i) = y i := by
      have hstep := congrArg (⇑((ρ ^ r₁)⁻¹)) h.symm
      dsimp only at hstep
      simp only [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at hstep
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add,
        show -(r₁ : ℤ) + (r₂ : ℤ) = ((r₂ - r₁ : ℕ) : ℤ) by omega, zpow_natCast] at hstep
      exact hstep
    exact retTime_min ρ y i (by omega) (by omega) ⟨i, hfix.symm⟩
  · have hfix : (ρ ^ (r₁ - r₂)) (y i) = y i := by
      have hstep := congrArg (⇑((ρ ^ r₂)⁻¹)) h
      dsimp only at hstep
      simp only [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at hstep
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add,
        show -(r₂ : ℤ) + (r₁ : ℤ) = ((r₁ - r₂ : ℕ) : ℤ) by omega, zpow_natCast] at hstep
      exact hstep
    exact retTime_min ρ y i (by omega) (by omega) ⟨i, hfix.symm⟩

lemma arc_disjoint {k N : ℕ} (ρ : G N) (y : Fin k ↪ Fin N) {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂) :
    Disjoint (arc ρ y i₁) (arc ρ y i₂) := by
  refine Finset.disjoint_left.mpr fun z h1 h2 => ?_
  obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨r₂, hr₂, heq⟩ := Finset.mem_image.mp h2
  obtain ⟨hr1lo, hr1hi⟩ := Finset.mem_Icc.mp hr₁
  obtain ⟨hr2lo, hr2hi⟩ := Finset.mem_Icc.mp hr₂
  by_cases hreq : r₁ = r₂
  · subst hreq; exact hne (y.injective ((ρ ^ r₁).injective heq.symm))
  · rcases lt_or_gt_of_ne hreq with hlt | hgt
    · have h1' : (ρ ^ (r₂ - r₁)) (y i₂) = y i₁ := by
        have hstep := congrArg (⇑((ρ ^ r₁)⁻¹)) heq
        simp only [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at hstep
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add,
          show -(r₁ : ℤ) + (r₂ : ℤ) = ((r₂ - r₁ : ℕ) : ℤ) by omega, zpow_natCast] at hstep
        exact hstep
      exact retTime_min ρ y i₂ (by omega) (by omega) ⟨i₁, h1'.symm⟩
    · have h1' : (ρ ^ (r₁ - r₂)) (y i₁) = y i₂ := by
        have hstep := congrArg (⇑((ρ ^ r₂)⁻¹)) heq.symm
        simp only [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at hstep
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add,
          show -(r₂ : ℤ) + (r₁ : ℤ) = ((r₁ - r₂ : ℕ) : ℤ) by omega, zpow_natCast] at hstep
        exact hstep
      exact retTime_min ρ y i₁ (by omega) (by omega) ⟨i₂, h1'.symm⟩

def untouchedCycles {k N : ℕ} (ρ : G N) (y : Fin k ↪ Fin N) : Finset (Finset (Fin N)) :=
  (cycles ρ).filter fun C => Disjoint C (Finset.univ.image y)

def untouchedMultiset {k N : ℕ} (ρ : G N) (y : Fin k ↪ Fin N) : Multiset ℕ :=
  (untouchedCycles ρ y).val.map Finset.card

lemma biUnion_arc_eq_hit {k N : ℕ} (ρ : G N) (y : Fin k ↪ Fin N) :
    Finset.univ.biUnion (arc ρ y) = ((cycles ρ).filter fun C => (C ∩ Finset.univ.image y).Nonempty).biUnion id := by
  ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, id]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hi
    refine ⟨cyc ρ (y i), ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      ⟨y i, Finset.mem_inter.mpr ⟨mem_cyc_self ρ (y i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩⟩⟩,
      (mem_cyc_iff ρ (y i) _).mpr ⟨(r : ℤ), by simp⟩⟩
  · rintro ⟨C, ⟨hCm, a, ha⟩, hzC⟩
    obtain ⟨haC, hay⟩ := Finset.mem_inter.mp ha
    obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hay
    obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hCm
    have hsc : ρ.SameCycle (y i₀) z := ((mem_cyc_iff ρ x₀ (y i₀)).mp haC).symm.trans ((mem_cyc_iff ρ x₀ z).mp hzC)
    -- Backward walk from `z` until first hit of `Set.range y`
    have hex : ∃ d : ℕ, 0 < d ∧ (ρ⁻¹ ^ d) z ∈ Set.range y := by
      obtain ⟨m, hm⟩ := hsc
      let L := cycLen ρ (y i₀)
      have hLpos : 0 < L := cycLen_pos ρ (y i₀)
      obtain ⟨_, hper, _⟩ := orbit_period_props ρ (y i₀)
      have hfix_z : ∀ q : ℤ, (ρ ^ ((L : ℤ) * q)) (y i₀) = y i₀ := fun q => by
        rw [zpow_mul, zpow_natCast]
        induction q using Int.induction_on with
        | zero => simp
        | succ q ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hper, ih]
        | pred q ih =>
          rw [zpow_sub_one, Equiv.Perm.mul_apply]
          have : (ρ ^ L)⁻¹ (y i₀) = y i₀ := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hper.symm
          rw [this, ih]
      let r : ℕ := (m % (L : ℤ)).toNat
      have hr_lt : r < L := by
        have := Int.emod_lt_of_pos m (Nat.cast_pos.mpr hLpos)
        have := Int.emod_nonneg m (Nat.cast_ne_zero.mpr hLpos.ne')
        omega
      have hz_eq : (ρ ^ r) (y i₀) = z := by
        have hdiv := Int.mul_ediv_add_emod m (L : ℤ)
        have hnn := Int.emod_nonneg m (Nat.cast_ne_zero.mpr hLpos.ne')
        have hm' : m = (r : ℤ) + (L : ℤ) * (m / (L : ℤ)) := by omega
        rw [← hm, hm', zpow_add, Equiv.Perm.mul_apply, hfix_z, zpow_natCast]
      let d : ℕ := if r = 0 then L else r
      refine ⟨d, by dsimp [d]; split_ifs; exact hLpos; omega, i₀, ?_⟩
      have hzd : (ρ ^ d) (y i₀) = z := by
        dsimp only [d]; split_ifs with hr0
        · rw [hr0] at hz_eq
          have hperL : (ρ ^ L) (y i₀) = y i₀ := hper
          rw [hperL]; simpa using hz_eq
        · exact hz_eq
      rw [← hzd, inv_pow, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    let d := Nat.find hex
    have hd_pos : 0 < d := (Nat.find_spec hex).1
    obtain ⟨i, hi_eq⟩ := (Nat.find_spec hex).2
    have hzd : (ρ ^ d) (y i) = z := by
      rw [hi_eq, inv_pow, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    have hd_le : d ≤ retTime ρ y i := by
      have hrt_pos := retTime_pos ρ y i
      by_contra hgt; push Not at hgt
      have h1 : (ρ⁻¹ ^ (d - retTime ρ y i)) z = (ρ ^ retTime ρ y i) (y i) := by
        rw [← hzd, inv_pow, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add,
          show -((d - retTime ρ y i : ℕ) : ℤ) + (d : ℤ) = (retTime ρ y i : ℤ) by omega, zpow_natCast]
      exact Nat.find_min hex (by omega : d - retTime ρ y i < d)
        ⟨by omega, by rw [h1]; exact retTime_mem_range ρ y i⟩
    exact ⟨i, Finset.mem_image.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, hzd⟩⟩

lemma retTime_sum_add_untouched {k N : ℕ} (ρ : G N) (y : Fin k ↪ Fin N) :
    (∑ i : Fin k, retTime ρ y i) + (untouchedMultiset ρ y).sum = N := by
  have h1 : ∑ i : Fin k, retTime ρ y i = (Finset.univ.biUnion (arc ρ y)).card := by
    rw [Finset.card_biUnion (fun i₁ _ i₂ _ hne => arc_disjoint ρ y hne)]
    exact Finset.sum_congr rfl fun i _ => (arc_card ρ y i).symm
  have h2 : (untouchedMultiset ρ y).sum = ((untouchedCycles ρ y).biUnion id).card := by
    change ∑ C ∈ untouchedCycles ρ y, C.card = ((untouchedCycles ρ y).biUnion id).card
    rw [Finset.card_biUnion]
    · rfl
    · intro C₁ h₁ C₂ h₂ hne
      exact cyc_disjoint_of_ne ρ (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 hne
  have hdisj : Disjoint (Finset.univ.biUnion (arc ρ y)) ((untouchedCycles ρ y).biUnion id) := by
    rw [biUnion_arc_eq_hit]
    refine Finset.disjoint_left.mpr fun z h1 h2 => ?_
    obtain ⟨C₁, hC₁, hz1⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨C₂, hC₂, hz2⟩ := Finset.mem_biUnion.mp h2
    obtain ⟨hC₁m, hC₁h⟩ := Finset.mem_filter.mp hC₁
    obtain ⟨hC₂m, hC₂d⟩ := Finset.mem_filter.mp hC₂
    have heq : C₁ = C₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (cyc_disjoint_of_ne ρ hC₁m hC₂m hne) hz1 hz2
    subst heq
    obtain ⟨a, ha⟩ := hC₁h
    exact Finset.disjoint_left.mp hC₂d (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp ha).2
  have hunion : Finset.univ.biUnion (arc ρ y) ∪ (untouchedCycles ρ y).biUnion id = Finset.univ := by
    rw [biUnion_arc_eq_hit]
    ext z; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, id, untouchedCycles,
      Finset.mem_univ, iff_true]
    by_cases hhit : (cyc ρ z ∩ Finset.univ.image y).Nonempty
    · left; exact ⟨cyc ρ z, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ z), hhit⟩, mem_cyc_self ρ z⟩
    · right
      refine ⟨cyc ρ z, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ z), ?_⟩, mem_cyc_self ρ z⟩
      rw [Finset.disjoint_iff_inter_eq_empty]
      exact Finset.not_nonempty_iff_eq_empty.mp hhit
  rw [h1, h2, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

lemma cycMultiset_rewired {k N : ℕ} (ρ : G N) (y : Fin k ↪ Fin N) (σ : G k) :
    cycMultiset (ρ * embed y σ) =
      untouchedMultiset ρ y + ((cycles (σ * inducedPerm ρ y)).val.map fun D => ∑ i ∈ D, retTime ρ y i) := by
  let π := ρ * embed y σ
  let τ := σ * inducedPerm ρ y
  -- 1. Untouched cycles are unchanged under `π`
  have hunt_cyc : ∀ C ∈ untouchedCycles ρ y, ∀ z ∈ C, cyc π z = C := by
    intro C hC z hzC
    obtain ⟨hCm, hCdisj⟩ := Finset.mem_filter.mp hC
    have hstep : ∀ w ∈ C, π w = ρ w ∧ π⁻¹ w = ρ⁻¹ w := fun w hw => by
      have hw_not : w ∉ Set.range y := fun ⟨i, hi⟩ =>
        Finset.disjoint_left.mp hCdisj hw (hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have hρinv_mem : ρ⁻¹ w ∈ C := by
        obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hCm
        exact (mem_cyc_iff ρ x₀ _).mpr (((mem_cyc_iff ρ x₀ w).mp hw).trans ⟨-1, by simp⟩)
      have hρinv_not : ρ⁻¹ w ∉ Set.range y := fun ⟨i, hi⟩ =>
        Finset.disjoint_left.mp hCdisj hρinv_mem (hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      refine ⟨by simp [π, Equiv.Perm.mul_apply, embed_apply_not_mem y σ hw_not], ?_⟩
      change ((embed y σ)⁻¹ * ρ⁻¹) w = ρ⁻¹ w
      rw [Equiv.Perm.mul_apply, ← embed_inv, embed_apply_not_mem y σ⁻¹ hρinv_not]
    have hpow : ∀ m : ℤ, (π ^ m) z = (ρ ^ m) z := fun m => by
      obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hCm
      induction m using Int.induction_on with
      | zero => simp
      | succ m ih =>
        rw [show (m : ℤ) + 1 = 1 + m by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply,
          zpow_add, zpow_one, Equiv.Perm.mul_apply, ih]
        exact (hstep _ ((mem_cyc_iff ρ x₀ _).mpr (((mem_cyc_iff ρ x₀ z).mp hzC).trans ⟨m, rfl⟩))).1
      | pred m ih =>
        rw [show -(m : ℤ) - 1 = (-1) + -(m : ℤ) by ring, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
          zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]
        exact (hstep _ ((mem_cyc_iff ρ x₀ _).mpr (((mem_cyc_iff ρ x₀ z).mp hzC).trans ⟨-(m : ℤ), rfl⟩))).2
    obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hCm
    have hCz : cyc ρ z = cyc ρ x₀ := (cyc_eq_iff ρ z x₀).mpr ((mem_cyc_iff ρ x₀ z).mp hzC).symm
    rw [← hCz]
    ext w; simp only [mem_cyc_iff]
    exact ⟨fun ⟨m, hm⟩ => ⟨m, by rwa [← hpow m]⟩, fun ⟨m, hm⟩ => ⟨m, by rwa [hpow m]⟩⟩
  -- 2. On hit vertices, walking `π` from `y (σ⁻¹ i)` traces `arc ρ y i` ending at `y (inducedPerm ρ y i)`
  have harc_walk : ∀ (i : Fin k) (r : ℕ), 1 ≤ r → r ≤ retTime ρ y i →
      (π ^ r) (y (σ⁻¹ i)) = (ρ ^ r) (y i) := fun i r hr1 hrL => by
    induction r with
    | zero => omega
    | succ r ihr =>
      by_cases hr0 : r = 0
      · subst hr0; simp [π, Equiv.Perm.mul_apply, embed_apply_image]
      · rw [pow_succ', Equiv.Perm.mul_apply, ihr (by omega) (by omega), pow_succ', Equiv.Perm.mul_apply]
        have hnot : (ρ ^ r) (y i) ∉ Set.range y := retTime_min ρ y i (by omega) (by omega)
        simp [Equiv.Perm.mul_apply, embed_apply_not_mem y σ hnot]
  have harc_end : ∀ i : Fin k, (π ^ retTime ρ y i) (y (σ⁻¹ i)) = y (σ⁻¹ (τ i)) := fun i => by
    rw [harc_walk i (retTime ρ y i) (retTime_pos ρ y i) le_rfl, ← nextIdx_spec ρ y i]
    have : σ⁻¹ (τ i) = nextIdx ρ y i := by simp [τ, inducedPerm]
    rw [this]
  have harc_same_cyc : ∀ (i : Fin k) (z : Fin N), z ∈ arc ρ y i → π.SameCycle (y (σ⁻¹ i)) z := fun i z hz => by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hr1, hrL⟩ := Finset.mem_Icc.mp hr
    exact ⟨(r : ℤ), by rw [zpow_natCast, harc_walk i r hr1 hrL]⟩
  have hstep_same : ∀ i : Fin k, π.SameCycle (y (σ⁻¹ i)) (y (σ⁻¹ (τ i))) := fun i =>
    ⟨(retTime ρ y i : ℤ), by rw [zpow_natCast, harc_end i]⟩
  have hpow_same : ∀ (m : ℤ) (i : Fin k), π.SameCycle (y (σ⁻¹ i)) (y (σ⁻¹ ((τ ^ m) i))) := fun m => by
    induction m using Int.induction_on with
    | zero => intro i; simp [Equiv.Perm.SameCycle.refl]
    | succ m ih =>
      intro i
      rw [zpow_add_one, Equiv.Perm.mul_apply]
      exact (hstep_same i).trans (ih (τ i))
    | pred m ih =>
      intro i
      rw [zpow_sub_one, Equiv.Perm.mul_apply]
      have h1 := hstep_same (τ⁻¹ i)
      simp at h1
      exact h1.symm.trans (ih (τ⁻¹ i))
  -- Exact cycle of `π` containing `y (σ⁻¹ i)` is `D.biUnion (arc ρ y)` where `D = cyc τ i`
  have hcyc_hit : ∀ D ∈ cycles τ, ∀ i ∈ D, cyc π (y (σ⁻¹ i)) = D.biUnion (arc ρ y) := by
    intro D hD i hiD
    have hsub : D.biUnion (arc ρ y) ⊆ cyc π (y (σ⁻¹ i)) := by
      intro z hz
      obtain ⟨j, hjD, hzj⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hD
      have hsc_ij : τ.SameCycle i j := ((mem_cyc_iff τ i₀ i).mp hiD).symm.trans ((mem_cyc_iff τ i₀ j).mp hjD)
      obtain ⟨m, rfl⟩ := hsc_ij
      exact (mem_cyc_iff π _ _).mpr ((hpow_same m i).trans (harc_same_cyc _ z hzj))
    refine Finset.Subset.antisymm (fun z hz => ?_) hsub
    -- Show `D.biUnion (arc ρ y)` is closed under `π` (hence contains `cyc π (y (σ⁻¹ i))`)
    have hclosed : ∀ w ∈ D.biUnion (arc ρ y), π w ∈ D.biUnion (arc ρ y) := by
      intro w hw
      obtain ⟨j, hjD, hwj⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hwj
      obtain ⟨hr1, hrL⟩ := Finset.mem_Icc.mp hr
      by_cases hreq : r = retTime ρ y j
      · subst hreq
        have hstep1 : π ((ρ ^ retTime ρ y j) (y j)) = (ρ ^ 1) (y (τ j)) := by
          rw [← nextIdx_spec ρ y j]
          have h1 : σ (nextIdx ρ y j) = τ j := rfl
          simp [π, Equiv.Perm.mul_apply, embed_apply_image, h1]
        rw [hstep1]
        have hτj : τ j ∈ D := by
          obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hD
          exact (mem_cyc_iff τ i₀ _).mpr (((mem_cyc_iff τ i₀ j).mp hjD).trans ⟨1, by simp⟩)
        exact Finset.mem_biUnion.mpr ⟨τ j, hτj, Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, retTime_pos ρ y (τ j)⟩, rfl⟩⟩
      · have hnot : (ρ ^ r) (y j) ∉ Set.range y := retTime_min ρ y j (by omega) (by omega)
        have hstep1 : π ((ρ ^ r) (y j)) = (ρ ^ (r + 1)) (y j) := by
          rw [pow_succ', Equiv.Perm.mul_apply]; simp [Equiv.Perm.mul_apply, embed_apply_not_mem y σ hnot]
        rw [hstep1]
        exact Finset.mem_biUnion.mpr ⟨j, hjD, Finset.mem_image.mpr ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩⟩
    have hstart : y (σ⁻¹ i) ∈ D.biUnion (arc ρ y) := by
      have hprev : τ⁻¹ i ∈ D := by
        obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hD
        exact (mem_cyc_iff τ i₀ _).mpr (((mem_cyc_iff τ i₀ i).mp hiD).trans ⟨-1, by simp⟩)
      refine Finset.mem_biUnion.mpr ⟨τ⁻¹ i, hprev, Finset.mem_image.mpr
        ⟨retTime ρ y (τ⁻¹ i), Finset.mem_Icc.mpr ⟨retTime_pos ρ y _, le_rfl⟩, ?_⟩⟩
      rw [← nextIdx_spec ρ y (τ⁻¹ i)]
      have : nextIdx ρ y (τ⁻¹ i) = σ⁻¹ i := by
        have h1 : σ (nextIdx ρ y (τ⁻¹ i)) = i := by
          change τ (τ⁻¹ i) = i; simp
        exact σ.injective (by simpa using h1)
      rw [this]
    have hpow_in : ∀ m : ℕ, (π ^ m) (y (σ⁻¹ i)) ∈ D.biUnion (arc ρ y) := fun m => by
      induction m with
      | zero => simpa using hstart
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hclosed _ ih
    obtain ⟨_, _, himg⟩ := orbit_period_props π (y (σ⁻¹ i))
    rw [himg] at hz
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hz
    exact hpow_in m
  -- 3. Combine untouched cycles and hit cycles into `cycles π`
  have hcycles_eq : cycles π = untouchedCycles ρ y ∪ (cycles τ).image (fun D => D.biUnion (arc ρ y)) := by
    ext C; simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · intro hC
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hC
      by_cases hhit : (cyc ρ z ∩ Finset.univ.image y).Nonempty
      · right
        have hz_in : z ∈ Finset.univ.biUnion (arc ρ y) := by
          rw [biUnion_arc_eq_hit]
          exact Finset.mem_biUnion.mpr ⟨cyc ρ z, Finset.mem_filter.mpr
            ⟨Finset.mem_image_of_mem _ (Finset.mem_univ z), hhit⟩, mem_cyc_self ρ z⟩
        obtain ⟨i, _, hzi⟩ := Finset.mem_biUnion.mp hz_in
        refine ⟨cyc τ i, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
        rw [← hcyc_hit (cyc τ i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) i (mem_cyc_self τ i)]
        exact ((cyc_eq_iff π z (y (σ⁻¹ i))).mpr (harc_same_cyc i z hzi).symm).symm
      · left
        have hCunt : cyc ρ z ∈ untouchedCycles ρ y := Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem _ (Finset.mem_univ z),
            Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hhit)⟩
        rwa [hunt_cyc (cyc ρ z) hCunt z (mem_cyc_self ρ z)]
    · rintro (hC | ⟨D, hD, rfl⟩)
      · obtain ⟨hCm, _⟩ := Finset.mem_filter.mp hC
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hCm
        rw [← hunt_cyc (cyc ρ z) hC z (mem_cyc_self ρ z)]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ z)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hD
        rw [← hcyc_hit (cyc τ i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) i (mem_cyc_self τ i)]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hdisj_cyc : Disjoint (untouchedCycles ρ y) ((cycles τ).image (fun D => D.biUnion (arc ρ y))) := by
    refine Finset.disjoint_left.mpr fun C hC1 hC2 => ?_
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hD
    obtain ⟨_, hCdisj⟩ := Finset.mem_filter.mp hC1
    have hy_in : y (nextIdx ρ y i) ∈ (cyc τ i).biUnion (arc ρ y) :=
      Finset.mem_biUnion.mpr ⟨i, mem_cyc_self τ i, Finset.mem_image.mpr
        ⟨retTime ρ y i, Finset.mem_Icc.mpr ⟨retTime_pos ρ y i, le_rfl⟩, (nextIdx_spec ρ y i).symm⟩⟩
    exact Finset.disjoint_left.mp hCdisj hy_in (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have himg_inj : Set.InjOn (fun D : Finset (Fin k) => D.biUnion (arc ρ y)) (cycles τ) := by
    intro D₁ h1 D₂ h2 h
    by_contra hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    have hy_in : (ρ ^ 1) (y i) ∈ D₂.biUnion (arc ρ y) := by
      dsimp only at h; rw [← h]
      exact Finset.mem_biUnion.mpr ⟨i, mem_cyc_self τ i, Finset.mem_image.mpr
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, retTime_pos ρ y i⟩, rfl⟩⟩
    obtain ⟨j, hj2, hmemj⟩ := Finset.mem_biUnion.mp hy_in
    have hij : i = j := by
      by_contra hneij
      exact Finset.disjoint_left.mp (arc_disjoint ρ y hneij)
        (Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, retTime_pos ρ y i⟩, rfl⟩) hmemj
    subst hij
    exact Finset.disjoint_left.mp (cyc_disjoint_of_ne τ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) h2 hne)
      (mem_cyc_self τ i) hj2
  have hunion_val : (untouchedCycles ρ y ∪ (cycles τ).image (fun D => D.biUnion (arc ρ y))).val =
      (untouchedCycles ρ y).val + ((cycles τ).image (fun D => D.biUnion (arc ρ y))).val := by
    rw [← Finset.disjUnion_eq_union _ _ hdisj_cyc]; rfl
  rw [cycMultiset_eq_cycles_map, hcycles_eq, hunion_val, Multiset.map_add]
  congr 1
  have hmap_img : ((cycles τ).image (fun D => D.biUnion (arc ρ y))).val =
      (cycles τ).val.map (fun D => D.biUnion (arc ρ y)) := by
    rw [Finset.image_val_of_injOn himg_inj]
  rw [hmap_img, Multiset.map_map]
  refine Multiset.map_congr rfl fun D _ => ?_
  dsimp only [Function.comp_apply]
  rw [Finset.card_biUnion (fun i₁ _ i₂ _ hne => arc_disjoint ρ y hne)]
  exact Finset.sum_congr rfl fun i _ => arc_card ρ y i

lemma H_Nk_fixed_eq_sorted {k N : ℕ} (ρ : G N) (y : Fin k ↪ Fin N) (f : Y → ℝ) :
    H_Nk_fixed y (f ∘ PN N) ρ =
      EN (fun τ : G k => f (multisetToY N (untouchedMultiset ρ y +
        ((cycles τ).val.map fun D => ∑ i ∈ D, retTime ρ y (Tuple.sort (retTime ρ y) i))))) := by
  let α : G k := inducedPerm ρ y
  let p : G k := Tuple.sort (retTime ρ y)
  unfold H_Nk_fixed EN; congr 1
  let e : G k ≃ G k :=
    { toFun := fun σ => p⁻¹ * (σ * α) * p
      invFun := fun τ => (p * τ * p⁻¹) * α⁻¹
      left_inv := fun σ => by group
      right_inv := fun τ => by group }
  refine Fintype.sum_equiv e _ _ fun σ => ?_
  dsimp only [Function.comp_apply]; rw [PN, cycMultiset_rewired ρ y σ]
  congr 3
  have hconj : cycles (e σ) = (cycles (σ * α)).image (fun D => D.image p.symm) := cycles_conj p⁻¹ (σ * α)
  have hinj : Set.InjOn (fun D : Finset (Fin k) => D.image p.symm) (cycles (σ * α)) := fun D₁ _ D₂ _ h => by
    dsimp only at h
    ext i; constructor <;> intro hi
    · have : p.symm i ∈ D₂.image p.symm := h ▸ Finset.mem_image_of_mem _ hi
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp this; rwa [← p.symm.injective hji]
    · have : p.symm i ∈ D₁.image p.symm := h.symm ▸ Finset.mem_image_of_mem _ hi
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp this; rwa [← p.symm.injective hji]
  rw [hconj, Finset.image_val_of_injOn hinj, Multiset.map_map]
  refine Multiset.map_congr rfl fun D _ => ?_
  dsimp only [Function.comp_apply]
  rw [Finset.sum_image (fun _ _ _ _ h => p.symm.injective h)]
  refine Finset.sum_congr rfl fun i _ => by simp [p]

/-! ### Cycle layout `layout π` mapping contiguous intervals `[S_r, S_r + L_r)` onto cycles of `π` -/

def layoutIntervals {N : ℕ} (π : G N) : List (Finset (Fin N)) := (cycles π).toList

def prefixLen {N : ℕ} (π : G N) (r : ℕ) : ℕ :=
  ((layoutIntervals π).take r).map Finset.card |>.sum

lemma prefixLen_zero {N : ℕ} (π : G N) : prefixLen π 0 = 0 := by simp [prefixLen]

lemma prefixLen_succ {N : ℕ} (π : G N) {r : ℕ} (hr : r < (layoutIntervals π).length) :
    prefixLen π (r + 1) = prefixLen π r + ((layoutIntervals π)[r]).card := by
  simp only [prefixLen, List.take_succ_eq_append_getElem hr, List.map_append, List.map_singleton,
    List.sum_append, List.sum_singleton]

lemma prefixLen_mono {N : ℕ} (π : G N) : Monotone (prefixLen π) := by
  intro a b hab
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    rw [ha0]
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; exact le_rfl
    · refine (ih (by omega)).trans ?_
      by_cases hb : b < (layoutIntervals π).length
      · rw [prefixLen_succ π hb]; omega
      · simp [prefixLen, List.take_of_length_le (by omega : (layoutIntervals π).length ≤ b),
          List.take_of_length_le (by omega : (layoutIntervals π).length ≤ b + 1)]

lemma prefixLen_end {N : ℕ} (π : G N) : prefixLen π (layoutIntervals π).length = N := by
  simp only [prefixLen, List.take_length]
  rw [← Multiset.sum_coe, ← Multiset.map_coe, layoutIntervals, Finset.coe_toList,
    ← cycMultiset_eq_cycles_map, cycMultiset_sum π]

lemma exists_block {N : ℕ} (π : G N) (t : Fin N) :
    ∃ r : ℕ, ∃ _hr : r < (layoutIntervals π).length,
      prefixLen π r ≤ t.val ∧ t.val < prefixLen π (r + 1) := by
  have hlt : t.val < prefixLen π (layoutIntervals π).length := by rw [prefixLen_end]; exact t.isLt
  have hex : ∃ s : ℕ, t.val < prefixLen π s := ⟨(layoutIntervals π).length, hlt⟩
  let s := Nat.find hex
  have hs_pos : 0 < s := by
    by_contra h0; push Not at h0
    have hs0 : s = 0 := by omega
    have hspec : t.val < prefixLen π s := Nat.find_spec hex
    rw [hs0, prefixLen_zero] at hspec; omega
  have hs_le : s ≤ (layoutIntervals π).length := Nat.find_min' hex hlt
  refine ⟨s - 1, by omega, ?_, ?_⟩
  · by_contra hgt; push Not at hgt
    exact Nat.find_min hex (by omega : s - 1 < s) hgt
  · rw [Nat.sub_add_cancel hs_pos]; exact Nat.find_spec hex

def blockIdx {N : ℕ} (π : G N) (t : Fin N) : ℕ := (exists_block π t).choose

lemma blockIdx_lt {N : ℕ} (π : G N) (t : Fin N) : blockIdx π t < (layoutIntervals π).length :=
  (exists_block π t).choose_spec.choose

lemma blockIdx_bounds {N : ℕ} (π : G N) (t : Fin N) :
    prefixLen π (blockIdx π t) ≤ t.val ∧ t.val < prefixLen π (blockIdx π t + 1) :=
  (exists_block π t).choose_spec.choose_spec

lemma blockIdx_unique {N : ℕ} (π : G N) (t : Fin N) {r : ℕ}
    (hlo : prefixLen π r ≤ t.val) (hhi : t.val < prefixLen π (r + 1)) : blockIdx π t = r := by
  have hb := blockIdx_bounds π t
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := prefixLen_mono π (show blockIdx π t + 1 ≤ r by omega); omega
  · have := prefixLen_mono π (show r + 1 ≤ blockIdx π t by omega); omega

def blockRep {N : ℕ} (π : G N) (r : ℕ) (hr : r < (layoutIntervals π).length) : Fin N :=
  have hC : (layoutIntervals π)[r] ∈ cycles π := Finset.mem_toList.mp (List.getElem_mem hr)
  have hne : ((layoutIntervals π)[r]).Nonempty := by
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hC; exact ⟨a, ha ▸ mem_cyc_self π a⟩
  ((layoutIntervals π)[r]).min' hne

lemma blockRep_cyc {N : ℕ} (π : G N) (r : ℕ) (hr : r < (layoutIntervals π).length) :
    cyc π (blockRep π r hr) = (layoutIntervals π)[r] := by
  have hC : (layoutIntervals π)[r] ∈ cycles π := Finset.mem_toList.mp (List.getElem_mem hr)
  have hmem : blockRep π r hr ∈ (layoutIntervals π)[r] := Finset.min'_mem _ _
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hC
  rw [← ha] at hmem ⊢
  exact (cyc_eq_iff π _ a).mpr ((mem_cyc_iff π a _).mp hmem).symm

def layoutFun {N : ℕ} (π : G N) (t : Fin N) : Fin N :=
  (π ^ (t.val - prefixLen π (blockIdx π t))) (blockRep π (blockIdx π t) (blockIdx_lt π t))

lemma layoutFun_bijective {N : ℕ} (π : G N) : Function.Bijective (layoutFun π) := by
  rw [← Finite.injective_iff_bijective]
  intro t₁ t₂ h
  let r₁ := blockIdx π t₁; let r₂ := blockIdx π t₂
  have hr₁ := blockIdx_lt π t₁; have hr₂ := blockIdx_lt π t₂
  have hb₁ := blockIdx_bounds π t₁; have hb₂ := blockIdx_bounds π t₂
  have hm₁ : layoutFun π t₁ ∈ (layoutIntervals π)[r₁] := by
    rw [← blockRep_cyc π r₁ hr₁]
    exact (mem_cyc_iff π _ _).mpr ⟨((t₁.val - prefixLen π r₁ : ℕ) : ℤ), by simp [layoutFun, r₁]⟩
  have hm₂ : layoutFun π t₂ ∈ (layoutIntervals π)[r₂] := by
    rw [← blockRep_cyc π r₂ hr₂]
    exact (mem_cyc_iff π _ _).mpr ⟨((t₂.val - prefixLen π r₂ : ℕ) : ℤ), by simp [layoutFun, r₂]⟩
  have hreq : r₁ = r₂ := by
    by_contra hne
    have hnd : (layoutIntervals π).Nodup := Finset.nodup_toList _
    have hcne : (layoutIntervals π)[r₁] ≠ (layoutIntervals π)[r₂] := fun hc =>
      hne ((List.Nodup.getElem_inj_iff hnd).mp hc)
    have hdj := cyc_disjoint_of_ne π (Finset.mem_toList.mp (List.getElem_mem hr₁))
      (Finset.mem_toList.mp (List.getElem_mem hr₂)) hcne
    exact Finset.disjoint_left.mp hdj hm₁ (h ▸ hm₂)
  have h1 : layoutFun π t₁ = (π ^ (t₁.val - prefixLen π r₁)) (blockRep π r₁ hr₁) := rfl
  have hbi_eq : blockIdx π t₂ = r₁ := hreq.symm
  have h2 : layoutFun π t₂ = (π ^ (t₂.val - prefixLen π r₁)) (blockRep π r₁ hr₁) := by
    dsimp only [layoutFun]; simp only [hbi_eq]
  have hL : cycLen π (blockRep π r₁ hr₁) = ((layoutIntervals π)[r₁]).card :=
    congrArg Finset.card (blockRep_cyc π r₁ hr₁)
  have hsucc1 : prefixLen π (r₁ + 1) = prefixLen π r₁ + ((layoutIntervals π)[r₁]).card := prefixLen_succ π hr₁
  have hlt1 : t₁.val - prefixLen π r₁ < cycLen π (blockRep π r₁ hr₁) := by
    rw [hL]; change prefixLen π r₁ ≤ t₁.val ∧ t₁.val < prefixLen π (r₁ + 1) at hb₁; omega
  have hlt2 : t₂.val - prefixLen π r₁ < cycLen π (blockRep π r₁ hr₁) := by
    rw [hL]; rw [hbi_eq] at hb₂; omega
  have hsub := (orbit_period_props π (blockRep π r₁ hr₁)).1 _ _ hlt1 hlt2 (h1.symm.trans (h.trans h2))
  rw [hbi_eq] at hb₂
  change prefixLen π r₁ ≤ t₁.val ∧ t₁.val < prefixLen π (r₁ + 1) at hb₁
  exact Fin.ext (by omega)

def layout {N : ℕ} (π : G N) : G N := Equiv.ofBijective (layoutFun π) (layoutFun_bijective π)

def layoutPerm {N : ℕ} (π : G N) : G N := (layout π)⁻¹ * π * layout π

lemma layoutPerm_apply {N : ℕ} (π : G N) (t : Fin N) :
    (layoutPerm π t).val =
      if t.val + 1 < prefixLen π (blockIdx π t + 1) then t.val + 1 else prefixLen π (blockIdx π t) := by
  let r := blockIdx π t
  have hr : r < (layoutIntervals π).length := blockIdx_lt π t
  have hb : prefixLen π r ≤ t.val ∧ t.val < prefixLen π (r + 1) := blockIdx_bounds π t
  have hsucc : prefixLen π (r + 1) = prefixLen π r + ((layoutIntervals π)[r]).card := prefixLen_succ π hr
  have hL : cycLen π (blockRep π r hr) = ((layoutIntervals π)[r]).card :=
    congrArg Finset.card (blockRep_cyc π r hr)
  have hper := (orbit_period_props π (blockRep π r hr)).2.1
  have htarget : ∀ s : Fin N, layout π s = π (layout π t) → layoutPerm π t = s := fun s hs => by
    dsimp only [layoutPerm]; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hs]
    exact (layout π).symm_apply_apply s
  split_ifs with hlt
  · have hs_lt : t.val + 1 < N := lt_of_lt_of_le hlt
      ((prefixLen_mono π (by omega : r + 1 ≤ (layoutIntervals π).length)).trans_eq (prefixLen_end π))
    let s : Fin N := ⟨t.val + 1, hs_lt⟩
    have hbs : blockIdx π s = r := blockIdx_unique π s (by dsimp [s]; omega) (by dsimp [s]; omega)
    have hls : layout π s = π (layout π t) := by
      change (π ^ (s.val - prefixLen π (blockIdx π s))) (blockRep π (blockIdx π s) (blockIdx_lt π s)) =
        π ((π ^ (t.val - prefixLen π r)) (blockRep π r hr))
      have h1 : s.val - prefixLen π (blockIdx π s) = (t.val - prefixLen π r) + 1 := by
        rw [hbs]; dsimp [s]; omega
      rw [h1, pow_succ', Equiv.Perm.mul_apply]
      congr 2; simp [hbs]
    rw [htarget s hls]
  · change ¬t.val + 1 < prefixLen π (r + 1) at hlt
    have hs_lt : prefixLen π r < N := lt_of_le_of_lt hb.1 t.isLt
    let s : Fin N := ⟨prefixLen π r, hs_lt⟩
    have hbs : blockIdx π s = r := blockIdx_unique π s le_rfl (by dsimp [s]; omega)
    have hls : layout π s = π (layout π t) := by
      change (π ^ (s.val - prefixLen π (blockIdx π s))) (blockRep π (blockIdx π s) (blockIdx_lt π s)) =
        π ((π ^ (t.val - prefixLen π r)) (blockRep π r hr))
      have h0 : s.val - prefixLen π (blockIdx π s) = 0 := by rw [hbs]; simp [s]
      have hfull : (t.val - prefixLen π r) + 1 = cycLen π (blockRep π r hr) := by rw [hL]; omega
      rw [h0, pow_zero, Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply, ← pow_succ', hfull, hper]
      simp only [hbs]
    rw [htarget s hls]

lemma blockIdx_layoutPerm {N : ℕ} (π : G N) (t : Fin N) :
    blockIdx π (layoutPerm π t) = blockIdx π t := by
  have hb := blockIdx_bounds π t
  have hval := layoutPerm_apply π t
  refine blockIdx_unique π (layoutPerm π t) ?_ ?_ <;> (rw [hval]; split_ifs <;> omega)

lemma cyc_layoutPerm {N : ℕ} (π : G N) (t : Fin N) :
    cyc (layoutPerm π) t = Finset.univ.filter fun s : Fin N => blockIdx π s = blockIdx π t := by
  let r := blockIdx π t
  have hr : r < (layoutIntervals π).length := blockIdx_lt π t
  have hsucc : prefixLen π (r + 1) = prefixLen π r + ((layoutIntervals π)[r]).card := prefixLen_succ π hr
  have hsub : cyc (layoutPerm π) t ⊆ Finset.univ.filter fun s : Fin N => blockIdx π s = r := by
    intro s hs
    obtain ⟨m, rfl⟩ := (mem_cyc_iff _ _ _).mp hs
    clear hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    induction m using Int.induction_on with
    | zero => simp [r]
    | succ m ih =>
      rw [show (m : ℤ) + 1 = 1 + m by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply, blockIdx_layoutPerm, ih]
    | pred m ih =>
      rw [show -(m : ℤ) - 1 = (-1) + -(m : ℤ) by ring, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      have hinv : ∀ w : Fin N, blockIdx π ((layoutPerm π)⁻¹ w) = blockIdx π w := fun w => by
        have := blockIdx_layoutPerm π ((layoutPerm π)⁻¹ w); simpa using this.symm
      rw [hinv, ih]
  refine Finset.Subset.antisymm hsub fun s hs => ?_
  have hbs : blockIdx π s = r := (Finset.mem_filter.mp hs).2
  have hcard1 : (cyc (layoutPerm π) t).card = ((layoutIntervals π)[r]).card := by
    have h1 : cyc (layoutPerm π) t = (cyc π (layout π t)).image (layout π).symm := by
      have h2 : ∀ a : Fin N, cyc ((layout π)⁻¹ * π * layout π) ((layout π).symm a) = (cyc π a).image (layout π).symm := by
        intro a; ext w; simp only [mem_cyc_iff, Finset.mem_image]
        constructor
        · rintro ⟨m, rfl⟩; refine ⟨(π ^ m) a, ⟨m, rfl⟩, ?_⟩
          have hcz : ((layout π)⁻¹ * π * layout π) ^ m = (layout π)⁻¹ * π ^ m * layout π := by
            let σL : G N := (layout π)⁻¹
            have hσL : σL⁻¹ = layout π := inv_inv (layout π)
            change (σL * π * layout π) ^ m = σL * π ^ m * layout π
            rw [← hσL, conj_zpow]
          rw [hcz]; simp [Equiv.Perm.mul_apply]
        · rintro ⟨u, ⟨m, rfl⟩, rfl⟩
          refine ⟨m, ?_⟩
          have hcz : ((layout π)⁻¹ * π * layout π) ^ m = (layout π)⁻¹ * π ^ m * layout π := by
            let σL : G N := (layout π)⁻¹
            have hσL : σL⁻¹ = layout π := inv_inv (layout π)
            change (σL * π * layout π) ^ m = σL * π ^ m * layout π
            rw [← hσL, conj_zpow]
          rw [hcz]; simp [Equiv.Perm.mul_apply]
      simpa [layoutPerm] using h2 (layout π t)
    rw [h1, Finset.card_image_of_injective _ (layout π).symm.injective]
    have ht_in : layout π t ∈ (layoutIntervals π)[r] := by
      rw [← blockRep_cyc π r hr]
      exact (mem_cyc_iff π _ _).mpr ⟨((t.val - prefixLen π r : ℕ) : ℤ), by simp [layout, layoutFun, r]⟩
    have heq : cyc π (layout π t) = (layoutIntervals π)[r] := by
      rw [← blockRep_cyc π r hr] at ht_in ⊢
      exact (cyc_eq_iff π _ _).mpr ((mem_cyc_iff π _ _).mp ht_in).symm
    rw [heq]
  have hcard2 : (Finset.univ.filter fun w : Fin N => blockIdx π w = r).card = ((layoutIntervals π)[r]).card := by
    have heq_set : (Finset.univ.filter fun w : Fin N => blockIdx π w = r) =
        (Finset.Ico (prefixLen π r) (prefixLen π (r + 1))).attach.image fun x =>
          ⟨x.val, lt_of_lt_of_le (Finset.mem_Ico.mp x.2).2
            ((prefixLen_mono π (by omega : r + 1 ≤ (layoutIntervals π).length)).trans_eq (prefixLen_end π))⟩ := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach]
      constructor
      · intro hw
        have hbw := blockIdx_bounds π w; rw [hw] at hbw
        exact ⟨⟨w.val, Finset.mem_Ico.mpr hbw⟩, Fin.ext rfl⟩
      · rintro ⟨⟨v, hv⟩, rfl⟩
        exact blockIdx_unique π _ (Finset.mem_Ico.mp hv).1 (Finset.mem_Ico.mp hv).2
    rw [heq_set, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Nat.card_Ico]; omega
  have hEq : cyc (layoutPerm π) t = Finset.univ.filter fun w : Fin N => blockIdx π w = r :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard1, hcard2])
  rw [hEq]; exact hs

/-! ### Tail points (`isTail`) and equality of non-tail arc lengths between `layoutPerm π` and `gammaN` -/

def isTail {k N : ℕ} (π : G N) (y : Fin k ↪ Fin N) (i : Fin k) : Prop :=
  ∀ j : Fin k, blockIdx π (y j) = blockIdx π (y i) → (y j).val ≤ (y i).val

instance {k N : ℕ} (π : G N) (y : Fin k ↪ Fin N) (i : Fin k) : Decidable (isTail π y i) :=
  Fintype.decidableForallFintype

lemma retTime_eq_of_not_isTail {k N : ℕ} (hN : 0 < N) (π : G N) (y : Fin k ↪ Fin N) (i : Fin k)
    (hnot : ¬isTail π y i) :
    retTime (layoutPerm π) y i = retTime (gammaN N hN) y i := by
  unfold isTail at hnot; push Not at hnot
  obtain ⟨j₀, hj₀_blk, hj₀_gt⟩ := hnot
  have hb_j₀ := blockIdx_bounds π (y j₀); rw [hj₀_blk] at hb_j₀
  have hstep_same : ∀ d : ℕ, d ≤ (y j₀).val - (y i).val →
      ((layoutPerm π ^ d) (y i)).val = (y i).val + d ∧ ((gammaN N hN ^ d) (y i)).val = (y i).val + d := by
    intro d hd
    have hlt_N : (y i).val + d < N := lt_of_le_of_lt (by omega : (y i).val + d ≤ (y j₀).val) (y j₀).isLt
    refine ⟨?_, by rw [gammaN_pow_apply hN, Nat.mod_eq_of_lt hlt_N]⟩
    clear hlt_N
    induction d with
    | zero => simp
    | succ d ihd =>
      rw [pow_succ', Equiv.Perm.mul_apply, layoutPerm_apply]
      have hbd : blockIdx π ((layoutPerm π ^ d) (y i)) = blockIdx π (y i) := by
        have hmem : (layoutPerm π ^ d) (y i) ∈ cyc (layoutPerm π) (y i) :=
          (mem_cyc_iff _ _ _).mpr ⟨(d : ℤ), by simp⟩
        rw [cyc_layoutPerm] at hmem; exact (Finset.mem_filter.mp hmem).2
      rw [hbd, ihd (by omega), ite_eq_left (by omega)]; omega
  have hhit : (layoutPerm π ^ ((y j₀).val - (y i).val)) (y i) = y j₀ ∧
      (gammaN N hN ^ ((y j₀).val - (y i).val)) (y i) = y j₀ := by
    have h := hstep_same ((y j₀).val - (y i).val) le_rfl
    exact ⟨Fin.ext (by rw [h.1]; omega), Fin.ext (by rw [h.2]; omega)⟩
  have hle1 : retTime (layoutPerm π) y i ≤ (y j₀).val - (y i).val :=
    Nat.find_min' _ ⟨by omega, j₀, hhit.1.symm⟩
  have hle2 : retTime (gammaN N hN) y i ≤ (y j₀).val - (y i).val :=
    Nat.find_min' _ ⟨by omega, j₀, hhit.2.symm⟩
  apply le_antisymm
  · refine Nat.find_min' _ ⟨retTime_pos (gammaN N hN) y i, ?_⟩
    have h := hstep_same (retTime (gammaN N hN) y i) hle2
    have heq : (layoutPerm π ^ retTime (gammaN N hN) y i) (y i) = (gammaN N hN ^ retTime (gammaN N hN) y i) (y i) :=
      Fin.ext (h.1.trans h.2.symm)
    rw [heq]; exact retTime_mem_range (gammaN N hN) y i
  · refine Nat.find_min' _ ⟨retTime_pos (layoutPerm π) y i, ?_⟩
    have h := hstep_same (retTime (layoutPerm π) y i) hle1
    have heq : (gammaN N hN ^ retTime (layoutPerm π) y i) (y i) = (layoutPerm π ^ retTime (layoutPerm π) y i) (y i) :=
      Fin.ext (h.2.trans h.1.symm)
    rw [heq]; exact retTime_mem_range (layoutPerm π) y i

lemma card_isTail_eq_hit {k N : ℕ} (π : G N) (y : Fin k ↪ Fin N) :
    (Finset.univ.filter (isTail π y)).card =
      ((cycles (layoutPerm π)).filter fun C => (C ∩ Finset.univ.image y).Nonempty).card := by
  refine Finset.card_bij (fun i _ => cyc (layoutPerm π) (y i)) ?_ ?_ ?_
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      ⟨y i, Finset.mem_inter.mpr ⟨mem_cyc_self _ _, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩⟩⟩
  · intro i₁ h1 i₂ h2 h
    have ht1 : isTail π y i₁ := (Finset.mem_filter.mp h1).2
    have ht2 : isTail π y i₂ := (Finset.mem_filter.mp h2).2
    have hblk : blockIdx π (y i₁) = blockIdx π (y i₂) := by
      have hm : y i₁ ∈ cyc (layoutPerm π) (y i₂) := h ▸ mem_cyc_self _ _
      rw [cyc_layoutPerm] at hm; exact (Finset.mem_filter.mp hm).2
    exact y.injective (Fin.ext (le_antisymm (ht2 i₁ hblk) (ht1 i₂ hblk.symm)))
  · intro C hC
    obtain ⟨hCm, a, ha⟩ := Finset.mem_filter.mp hC
    obtain ⟨haC, hay⟩ := Finset.mem_inter.mp ha
    obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hay
    have hCeq : C = cyc (layoutPerm π) (y i₀) := by
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hCm
      exact (cyc_eq_iff (layoutPerm π) z (y i₀)).mpr ((mem_cyc_iff (layoutPerm π) z (y i₀)).mp haC)
    let S : Finset (Fin k) := Finset.univ.filter fun j => blockIdx π (y j) = blockIdx π (y i₀)
    have hSne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    obtain ⟨imax, himax, hmax⟩ := Finset.exists_max_image S (fun j => (y j).val) hSne
    have himax_blk : blockIdx π (y imax) = blockIdx π (y i₀) := (Finset.mem_filter.mp himax).2
    refine ⟨imax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj =>
      hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.trans himax_blk⟩)⟩, ?_⟩
    rw [hCeq, cyc_layoutPerm, cyc_layoutPerm, himax_blk]

/-! ### Main variance coupling inequality for `H_Nk` -/

lemma H_Nk_var_le_coupling {k N : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) {f : Y → ℝ} (hf : bl f) :
    let hN : 0 < N := lt_of_lt_of_le hk hkN
    let F₀ : G N → ℝ := fun π => f (PN N π) - EN (f ∘ PN N)
    innerN (H_Nk k F₀) (H_Nk k F₀) ≤
      (3 / 2 : ℝ) * EN (fun π : G N => ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
        ∑ y : Fin k ↪ Fin N, (((untouchedMultiset (layoutPerm π) y).sum : ℝ) / (N : ℝ)) ^ 2) +
      (1 / (2 * (k : ℝ) ^ 2)) * EN (fun π : G N => ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
        ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
          ((k : ℝ) * ((retTime (layoutPerm π) y (Tuple.sort (retTime (layoutPerm π) y) i) : ℝ) / (N : ℝ)) -
           (k : ℝ) * ((retTime (gammaN N hN) y (Tuple.sort (retTime (gammaN N hN) y) i) : ℝ) / (N : ℝ))) ^ 2) := by
  intro hN F₀
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hc_pos : (0 : ℝ) < (Fintype.card (Fin k ↪ Fin N) : ℝ) := Nat.cast_pos.mpr (card_emb_pos hkN)
  let F : G N → ℝ := f ∘ PN N
  let cN : ℝ := H_Nk k F (gammaN N hN)
  -- Step 1: `Var(H_Nk k F) ≤ E[(H_Nk k F - cN)^2]`
  have hvar_le : innerN (H_Nk k F₀) (H_Nk k F₀) ≤ EN (fun π : G N => (H_Nk k F π - cN) ^ 2) := by
    have hF₀_eq : H_Nk k F₀ = fun π => H_Nk k F π - EN F := by
      funext π; dsimp only [F₀]; rw [H_Nk_sub, H_Nk_const hkN]; rfl
    rw [hF₀_eq]
    have h1 : innerN (fun π => H_Nk k F π - EN F) (fun π => H_Nk k F π - EN F) =
        EN (fun π => (H_Nk k F π - cN) ^ 2) - (EN F - cN) ^ 2 := by
      have hrew : (fun π : G N => (H_Nk k F π - cN) ^ 2) =
          fun π => (H_Nk k F π - EN F) ^ 2 + (2 * (EN F - cN)) * (H_Nk k F π - EN F) + (EN F - cN) ^ 2 :=
        funext fun π => by ring
      rw [hrew, EN_add, EN_add, EN_smul, EN_sub, EN_H_Nk hkN, EN_const, EN_const]
      simp only [innerN, sq]; ring
    linarith [sq_nonneg (EN F - cN)]
  -- Step 2: Reindex `x = y.trans (layout π).toEmbedding` inside `H_Nk k F π`
  have hHNk_layout : ∀ π : G N, H_Nk k F π =
      ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) * ∑ y : Fin k ↪ Fin N, H_Nk_fixed y F (layoutPerm π) := fun π => by
    unfold H_Nk; congr 1
    let e : (Fin k ↪ Fin N) ≃ (Fin k ↪ Fin N) :=
      { toFun := fun y => y.trans (layout π).toEmbedding
        invFun := fun x => x.trans (layout π).symm.toEmbedding
        left_inv := fun y => by ext i; simp
        right_inv := fun x => by ext i; simp }
    symm
    refine Fintype.sum_equiv e _ _ fun y => ?_
    unfold H_Nk_fixed; congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    dsimp only [F, Function.comp_apply, PN]
    have hconj_eq : layoutPerm π * embed y σ = (layout π)⁻¹ * (π * embed (e y) σ) * layout π := by
      dsimp only [layoutPerm]
      have h := embed_conj (layout π)⁻¹ (e y) σ
      have heq : (e y).trans (layout π)⁻¹.toEmbedding = y := by ext i; simp [e]
      rw [heq] at h
      calc (layout π)⁻¹ * π * layout π * embed y σ
          = (layout π)⁻¹ * π * layout π * ((layout π)⁻¹ * embed (e y) σ * layout π) := by
            rw [← h]; simp
        _ = (layout π)⁻¹ * (π * embed (e y) σ) * layout π := by group
    congr 2
    rw [hconj_eq, cycMultiset_eq_cycles_map, cycMultiset_eq_cycles_map]
    have hcyc_conj : cycles ((layout π)⁻¹ * (π * embed (e y) σ) * layout π) =
        (cycles (π * embed (e y) σ)).image (fun C => C.image (layout π).symm) := by
      let σL : G N := (layout π)⁻¹
      have hσL : σL⁻¹ = layout π := inv_inv (layout π)
      change cycles (σL * (π * embed (e y) σ) * layout π) = _
      rw [← hσL, cycles_conj]; rfl
    rw [hcyc_conj]
    have hinj : Set.InjOn (fun C : Finset (Fin N) => C.image (layout π).symm) (cycles (π * embed (e y) σ)) :=
      fun C₁ _ C₂ _ h => by
        dsimp only at h
        ext a; constructor <;> intro ha
        · have : (layout π).symm a ∈ C₂.image (layout π).symm := h ▸ Finset.mem_image_of_mem _ ha
          obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp this; rwa [← (layout π).symm.injective hba]
        · have : (layout π).symm a ∈ C₁.image (layout π).symm := h.symm ▸ Finset.mem_image_of_mem _ ha
          obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp this; rwa [← (layout π).symm.injective hba]
    rw [Finset.image_val_of_injOn hinj, Multiset.map_map]
    refine Multiset.map_congr rfl fun C _ => Finset.card_image_of_injective C (layout π).symm.injective
  -- Step 3: Pointwise coupling bound for fixed `(π, y)`
  have hper_y : ∀ (π : G N) (y : Fin k ↪ Fin N),
      (H_Nk_fixed y F (layoutPerm π) - H_Nk_fixed y F (gammaN N hN)) ^ 2 ≤
        (3 / 2 : ℝ) * (((untouchedMultiset (layoutPerm π) y).sum : ℝ) / (N : ℝ)) ^ 2 +
        (1 / (2 * (k : ℝ) ^ 2)) * ∑ i : Fin k,
          ((k : ℝ) * ((retTime (layoutPerm π) y (Tuple.sort (retTime (layoutPerm π) y) i) : ℝ) / (N : ℝ)) -
           (k : ℝ) * ((retTime (gammaN N hN) y (Tuple.sort (retTime (gammaN N hN) y) i) : ℝ) / (N : ℝ))) ^ 2 := by
    intro π y
    rw [H_Nk_fixed_eq_sorted (layoutPerm π) y f, H_Nk_fixed_eq_sorted (gammaN N hN) y f]
    let a : Fin k → ℕ := fun i => retTime (layoutPerm π) y (Tuple.sort (retTime (layoutPerm π) y) i)
    let b : Fin k → ℕ := fun i => retTime (gammaN N hN) y (Tuple.sort (retTime (gammaN N hN) y) i)
    let U_ms := untouchedMultiset (layoutPerm π) y
    have hunt_g : untouchedMultiset (gammaN N hN) y = 0 := by
      unfold untouchedMultiset untouchedCycles
      rw [cycles_gammaN hN]
      have hnot : ¬Disjoint (Finset.univ : Finset (Fin N)) (Finset.univ.image y) := fun hdj =>
        Finset.disjoint_left.mp hdj (Finset.mem_univ (y ⟨0, hk⟩)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      simp [hnot]
    simp_rw [hunt_g, zero_add]
    have hsum_a : ∀ τ : G k, (U_ms + (cycles τ).val.map (fun D => ∑ i ∈ D, a i)).sum = N := fun τ => by
      rw [Multiset.sum_add]
      change U_ms.sum + ∑ D ∈ cycles τ, ∑ i ∈ D, a i = N
      rw [sum_cycles_eq τ]
      have hperm : ∑ i : Fin k, a i = ∑ i : Fin k, retTime (layoutPerm π) y i :=
        Fintype.sum_equiv (Tuple.sort (retTime (layoutPerm π) y)) _ _ fun _ => rfl
      rw [hperm, add_comm]; exact retTime_sum_add_untouched (layoutPerm π) y
    have hsum_b : ∀ τ : G k, ((cycles τ).val.map (fun D => ∑ i ∈ D, b i)).sum = N := fun τ => by
      change ∑ D ∈ cycles τ, ∑ i ∈ D, b i = N
      rw [sum_cycles_eq τ]
      have hperm : ∑ i : Fin k, b i = ∑ i : Fin k, retTime (gammaN N hN) y i :=
        Fintype.sum_equiv (Tuple.sort (retTime (gammaN N hN) y)) _ _ fun _ => rfl
      rw [hperm]
      have := retTime_sum_add_untouched (gammaN N hN) y
      rw [hunt_g, Multiset.sum_zero, add_zero] at this; exact this
    have hjensen : (EN (fun τ : G k => f (multisetToY N (U_ms + (cycles τ).val.map (fun D => ∑ i ∈ D, a i)))) -
          EN (fun τ : G k => f (multisetToY N ((cycles τ).val.map (fun D => ∑ i ∈ D, b i))))) ^ 2 ≤
        EN (fun τ : G k => (f (multisetToY N (U_ms + (cycles τ).val.map (fun D => ∑ i ∈ D, a i))) -
          f (multisetToY N ((cycles τ).val.map (fun D => ∑ i ∈ D, b i)))) ^ 2) := by
      rw [← EN_sub]
      have hcs := innerN_cs (fun _ : G k => (1 : ℝ)) (fun τ =>
        f (multisetToY N (U_ms + (cycles τ).val.map (fun D => ∑ i ∈ D, a i))) -
        f (multisetToY N ((cycles τ).val.map (fun D => ∑ i ∈ D, b i))))
      simpa [innerN, EN_const, sq] using hcs
    refine hjensen.trans ((EN_mono fun τ => multisetToY_diff_sq_le hN hf U_ms a b τ (hsum_a τ) (hsum_b τ)).trans ?_)
    rw [EN_add, EN_const, EN_sum_cycle_sq (fun i => ((a i : ℝ) - (b i : ℝ)) / (N : ℝ))]
    have hsum_d : ∑ i : Fin k, ((a i : ℝ) - (b i : ℝ)) / (N : ℝ) = -((U_ms.sum : ℝ) / (N : ℝ)) := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum]
      have ha_s : ∑ i : Fin k, a i = N - U_ms.sum := by
        have h := hsum_a 1; rw [Multiset.sum_add] at h
        change U_ms.sum + ∑ D ∈ cycles (1 : G k), ∑ i ∈ D, a i = N at h
        rw [sum_cycles_eq (1 : G k)] at h; omega
      have hb_s : ∑ i : Fin k, b i = N := by
        have h := hsum_b 1
        change ∑ D ∈ cycles (1 : G k), ∑ i ∈ D, b i = N at h
        rwa [sum_cycles_eq (1 : G k)] at h
      have hUle : U_ms.sum ≤ N := by
        have h := hsum_a 1; rw [Multiset.sum_add] at h; omega
      rw [ha_s, hb_s, Nat.cast_sub hUle]; ring
    rw [hsum_d, neg_sq]
    have hscale : (1 / 2 : ℝ) * ∑ i : Fin k, (((a i : ℝ) - (b i : ℝ)) / (N : ℝ)) ^ 2 =
        (1 / (2 * (k : ℝ) ^ 2)) * ∑ i : Fin k, ((k : ℝ) * ((a i : ℝ) / (N : ℝ)) - (k : ℝ) * ((b i : ℝ) / (N : ℝ))) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by field_simp [hkpos.ne', hNR.ne']
    linarith
  -- Step 4: Apply Jensen over `y` and take `EN` over `π`
  refine hvar_le.trans ?_
  have hper_π : ∀ π : G N, (H_Nk k F π - cN) ^ 2 ≤
      (3 / 2 : ℝ) * (((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
        ∑ y : Fin k ↪ Fin N, (((untouchedMultiset (layoutPerm π) y).sum : ℝ) / (N : ℝ)) ^ 2) +
      (1 / (2 * (k : ℝ) ^ 2)) * (((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
        ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
          ((k : ℝ) * ((retTime (layoutPerm π) y (Tuple.sort (retTime (layoutPerm π) y) i) : ℝ) / (N : ℝ)) -
           (k : ℝ) * ((retTime (gammaN N hN) y (Tuple.sort (retTime (gammaN N hN) y) i) : ℝ) / (N : ℝ))) ^ 2) := fun π => by
    rw [hHNk_layout π]
    dsimp only [cN, H_Nk]
    rw [← mul_sub, ← Finset.sum_sub_distrib, mul_pow]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin k ↪ Fin N)))
      (fun _ => (1 : ℝ)) (fun y => H_Nk_fixed y F (layoutPerm π) - H_Nk_fixed y F (gammaN N hN))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
    have h1 : (((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) ^ 2 *
        (∑ y : Fin k ↪ Fin N, (H_Nk_fixed y F (layoutPerm π) - H_Nk_fixed y F (gammaN N hN))) ^ 2) ≤
        ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
          ∑ y : Fin k ↪ Fin N, (H_Nk_fixed y F (layoutPerm π) - H_Nk_fixed y F (gammaN N hN)) ^ 2 :=
      (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans_eq (by field_simp [hc_pos.ne'])
    refine h1.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hper_y π y) (by positivity)).trans_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  exact (EN_mono hper_π).trans_eq (by rw [EN_add, EN_smul]; congr 1; rw [EN_smul])

end TothMixing
end

import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics

/-!
# Discrete Stars-and-Bars Big-Cycle Gap Bounds on `Sym(k)`

Proves that for a uniform `m`-subset `S ⊆ Fin k` (`256 ≤ m`, `m ^ 5 ≤ k`), with probability
at least `1 - C_gap / m ^ 4`, the rescaled big-cycle gaps `b_q = m * V_q / k` hit every
subinterval of length `δ = R / N_box` in `[0, R]` where `R = (Real.log m) / 48` and
`N_box = Nat.ceil (R * m ^ (5 / 8))`.
Also proves the deterministic truncated rank-shift `ℓ_2` bound.
-/

namespace Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymSplitMergeGaps

open Finset BigOperators
open scoped Classical
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics

private lemma orderEmb_eq_of_range_eq {n : ℕ} (f g : Fin n ↪o ℕ)
    (hr : Set.range f = Set.range g) : ∀ i, f i = g i := by
  suffices h : ∀ (m : ℕ) (hm : m < n), f ⟨m, hm⟩ = g ⟨m, hm⟩ from fun i => h i.val i.isLt
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    have hle : ∀ (a b : Fin n ↪o ℕ), (∀ j : Fin n, j.val < m → a j = b j) →
        Set.range a = Set.range b → b ⟨m, hm⟩ ≤ a ⟨m, hm⟩ := by
      intro a b hprev hrab
      have hmem : a ⟨m, hm⟩ ∈ Set.range b := by rw [← hrab]; exact ⟨⟨m, hm⟩, rfl⟩
      rcases hmem with ⟨k, hk⟩
      have hik : (⟨m, hm⟩ : Fin n) ≤ k := by
        by_contra hlt; push Not at hlt
        have h1 : a k = b k := hprev k hlt
        have h2 : a k < a ⟨m, hm⟩ := a.strictMono hlt
        omega
      rw [← hk]; exact b.monotone hik
    exact le_antisymm
      (hle g f (fun j hj => (ih j.val hj j.isLt).symm) hr.symm)
      (hle f g (fun j hj => ih j.val hj j.isLt) hr)

/-! ## Section 1: Subsets, Big-Cycle Gaps, and Grid Parameters -/

def subsetsK (k m : ℕ) : Finset (Finset (Fin k)) :=
  Finset.univ.filter (fun S : Finset (Fin k) => S.card = m)

lemma card_subsetsK (k m : ℕ) : (subsetsK k m).card = k.choose m := by
  have heq : subsetsK k m = Finset.powersetCard m (Finset.univ : Finset (Fin k)) := by
    ext S; simp [subsetsK, Finset.mem_powersetCard]
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

def shiftFin (k d : ℕ) : Equiv.Perm (Fin k) :=
  if hk : 0 < k then
    { toFun := fun x => ⟨(x.val + d) % k, Nat.mod_lt _ hk⟩
      invFun := fun x => ⟨(x.val + (k - d % k)) % k, Nat.mod_lt _ hk⟩
      left_inv := fun x => by
        ext; dsimp only
        rw [Nat.mod_add_mod, add_assoc]
        have h1 : (d + (k - d % k)) % k = 0 := by
          have hd : d % k < k := Nat.mod_lt d hk
          have hdiv : d = k * (d / k) + d % k := (Nat.div_add_mod d k).symm
          have hsum : d + (k - d % k) = k * (d / k + 1) := by rw [Nat.mul_add, mul_one]; omega
          rw [hsum, Nat.mul_mod_right]
        rw [Nat.add_mod, h1, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt x.isLt]
      right_inv := fun x => by
        ext; dsimp only
        rw [Nat.mod_add_mod, add_assoc]
        have h1 : ((k - d % k) + d) % k = 0 := by
          have hd : d % k < k := Nat.mod_lt d hk
          have hdiv : d = k * (d / k) + d % k := (Nat.div_add_mod d k).symm
          have hsum : (k - d % k) + d = k * (d / k + 1) := by rw [Nat.mul_add, mul_one]; omega
          rw [hsum, Nat.mul_mod_right]
        rw [Nat.add_mod, h1, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt x.isLt] }
  else 1

lemma shiftFin_apply {k : ℕ} (hk : 0 < k) (d : ℕ) (x : Fin k) :
    (shiftFin k d x).val = (x.val + d) % k := by
  simp [shiftFin, hk]

lemma shiftFin_add {k : ℕ} (hk : 0 < k) (d₁ d₂ : ℕ) (x : Fin k) :
    shiftFin k d₁ (shiftFin k d₂ x) = shiftFin k (d₁ + d₂) x := by
  ext; rw [shiftFin_apply hk, shiftFin_apply hk, shiftFin_apply hk, Nat.mod_add_mod]
  congr 1; omega

def bigGapInt {k m : ℕ} (S : Finset (Fin k)) (hS : S.card = m) (q : Fin m) : ℕ :=
  let s := S.orderEmbOfFin hS
  if hq : 0 < q.val then
    (s q).val - (s ⟨q.val - 1, by omega⟩).val
  else
    (s q).val + (k - (s ⟨m - 1, by have := q.isLt; omega⟩).val)

noncomputable def bVec {k m : ℕ} (S : Finset (Fin k)) (hS : S.card = m) (q : Fin m) : ℝ :=
  (m : ℝ) * (bigGapInt S hS q : ℝ) / (k : ℝ)

lemma bigGapInt_pos {k m : ℕ} (S : Finset (Fin k)) (hS : S.card = m) (q : Fin m) :
    1 ≤ bigGapInt S hS q := by
  unfold bigGapInt
  dsimp only
  split_ifs with hq
  · have hlt : (⟨q.val - 1, by omega⟩ : Fin m) < q := by show q.val - 1 < q.val; omega
    have hst := (S.orderEmbOfFin hS).strictMono hlt
    have : ((S.orderEmbOfFin hS) ⟨q.val - 1, by omega⟩).val < ((S.orderEmbOfFin hS) q).val := hst
    omega
  · have hlt := ((S.orderEmbOfFin hS) ⟨m - 1, by have := q.isLt; omega⟩).isLt
    omega

lemma bigGapInt_le {k m : ℕ} (S : Finset (Fin k)) (hS : S.card = m) (q : Fin m) :
    bigGapInt S hS q ≤ k := by
  unfold bigGapInt; dsimp only
  split_ifs with hq
  · have := ((S.orderEmbOfFin hS) q).isLt; omega
  · have hle : q ≤ ⟨m - 1, by have := q.isLt; omega⟩ := by
      show q.val ≤ m - 1; have := q.isLt; omega
    have hmono := (S.orderEmbOfFin hS).monotone hle
    have hval : ((S.orderEmbOfFin hS) q).val ≤
        ((S.orderEmbOfFin hS) ⟨m - 1, by have := q.isLt; omega⟩).val := hmono
    have hlt := ((S.orderEmbOfFin hS) ⟨m - 1, by have := q.isLt; omega⟩).isLt
    omega

lemma sum_bigGapInt {k m : ℕ} (hm : 1 ≤ m) (S : Finset (Fin k)) (hS : S.card = m) :
    ∑ q : Fin m, bigGapInt S hS q = k := by
  set s := S.orderEmbOfFin hS
  have htele : ∀ r : ℕ, (hr : r < m) →
      ∑ q ∈ Finset.univ.filter (fun q : Fin m => 0 < q.val ∧ q.val ≤ r),
        ((s q).val - (s ⟨q.val - 1, by omega⟩).val) =
      (s ⟨r, hr⟩).val - (s ⟨0, hm⟩).val := by
    intro r; induction r with
    | zero =>
      intro hr
      have hempty : Finset.univ.filter (fun q : Fin m => 0 < q.val ∧ q.val ≤ 0) = ∅ := by
        ext q; simp; omega
      rw [hempty]; simp
    | succ r ih =>
      intro hr
      have hsplit : Finset.univ.filter (fun q : Fin m => 0 < q.val ∧ q.val ≤ r + 1) =
          insert ⟨r + 1, hr⟩ (Finset.univ.filter (fun q : Fin m => 0 < q.val ∧ q.val ≤ r)) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnm : (⟨r + 1, hr⟩ : Fin m) ∉
          Finset.univ.filter (fun q : Fin m => 0 < q.val ∧ q.val ≤ r) := by simp
      rw [hsplit, Finset.sum_insert hnm, ih (by omega)]
      have h1 : (s ⟨0, hm⟩).val ≤ (s ⟨r, by omega⟩).val := s.monotone (Nat.zero_le _)
      have h2 : (s ⟨r, by omega⟩).val ≤ (s ⟨r + 1, hr⟩).val := s.monotone (Nat.le_succ _)
      have hsub : (⟨(r + 1) - 1, by omega⟩ : Fin m) = ⟨r, by omega⟩ := Fin.ext (by simp)
      rw [hsub]; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hm⟩ : Fin m))]
  have h0 : bigGapInt S hS ⟨0, hm⟩ = (s ⟨0, hm⟩).val + (k - (s ⟨m - 1, by omega⟩).val) := by
    simp [bigGapInt, s]
  have hrest : ∑ q ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), bigGapInt S hS q =
      ∑ q ∈ Finset.univ.filter (fun q : Fin m => 0 < q.val ∧ q.val ≤ m - 1),
        ((s q).val - (s ⟨q.val - 1, by omega⟩).val) := by
    refine Finset.sum_congr ?_ fun q hq => ?_
    · ext q; simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_filter,
        ne_eq, Fin.ext_iff]
      have hlt : q.val < m := q.isLt
      constructor
      · intro hne; exact ⟨Nat.pos_of_ne_zero hne, Nat.le_sub_one_of_lt hlt⟩
      · intro ⟨hpos, _⟩; exact ne_of_gt hpos
    · have hq0 : 0 < q.val := (Finset.mem_filter.mp hq).2.1
      simp [bigGapInt, s, hq0]
  rw [h0, hrest, htele (m - 1) (by omega)]
  have hle1 : (s ⟨0, hm⟩).val ≤ (s ⟨m - 1, by omega⟩).val := s.monotone (Nat.zero_le _)
  have hlt2 : (s ⟨m - 1, by omega⟩).val < k := (s ⟨m - 1, by omega⟩).isLt
  omega

def hasGapIn {k : ℕ} (S : Finset (Fin k)) (A B : ℕ) : Prop :=
  ∃ x ∈ S, ∃ g : ℕ, A ≤ g ∧ g ≤ B ∧ 1 ≤ g ∧ g ≤ k ∧
    shiftFin k g x ∈ S ∧ ∀ t : ℕ, 1 ≤ t → t < g → shiftFin k t x ∉ S

lemma hasGapIn_shift {k : ℕ} (hk : 0 < k) (S : Finset (Fin k)) (d A B : ℕ) :
    hasGapIn (S.image (shiftFin k d)) A B ↔ hasGapIn S A B := by
  constructor
  · rintro ⟨y, hy, g, hA, hB, hg1, hgk, hmem, hfree⟩
    rcases Finset.mem_image.mp hy with ⟨x, hxS, rfl⟩
    refine ⟨x, hxS, g, hA, hB, hg1, hgk, ?_, ?_⟩
    · rcases Finset.mem_image.mp hmem with ⟨z, hzS, hz⟩
      rw [shiftFin_add hk, add_comm g d, ← shiftFin_add hk] at hz
      rw [← (shiftFin k d).injective hz]; exact hzS
    · intro t ht1 htg htin
      apply hfree t ht1 htg
      rw [shiftFin_add hk, add_comm t d, ← shiftFin_add hk]
      exact Finset.mem_image_of_mem _ htin
  · rintro ⟨x, hxS, g, hA, hB, hg1, hgk, hmem, hfree⟩
    refine ⟨shiftFin k d x, Finset.mem_image_of_mem _ hxS, g, hA, hB, hg1, hgk, ?_, ?_⟩
    · rw [shiftFin_add hk, add_comm g d, ← shiftFin_add hk]
      exact Finset.mem_image_of_mem _ hmem
    · intro t ht1 htg htin
      rcases Finset.mem_image.mp htin with ⟨z, hzS, hz⟩
      rw [shiftFin_add hk, add_comm t d, ← shiftFin_add hk] at hz
      exact hfree t ht1 htg ((shiftFin k d).injective hz ▸ hzS)

lemma hasGapIn_iff_exists_bigGapInt {k m : ℕ} (hm : 1 ≤ m) (S : Finset (Fin k)) (hS : S.card = m)
    (A B : ℕ) :
    hasGapIn S A B ↔ ∃ q : Fin m, A ≤ bigGapInt S hS q ∧ bigGapInt S hS q ≤ B := by
  have hk : 0 < k := by
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨x, _⟩; exact Nat.pos_of_ne_zero (fun h => Fin.elim0 (h ▸ x))
  set s := S.orderEmbOfFin hS
  constructor
  · rintro ⟨x, hxS, g, hA, hB, hg1, hgk, hmem, hfree⟩
    have hrange : ∀ y, y ∈ S ↔ ∃ q : Fin m, s q = y := fun y => by
      have := Finset.range_orderEmbOfFin S hS
      rw [← Finset.mem_coe, ← this, Set.mem_range]
    obtain ⟨q₀, rfl⟩ := (hrange x).mp hxS
    by_cases hlast : q₀.val + 1 < m
    · let q₁ : Fin m := ⟨q₀.val + 1, hlast⟩
      have hlt_val : (s q₀).val < (s q₁).val := s.strictMono (show q₀ < q₁ from Nat.lt_succ_self _)
      have hgap_eq : bigGapInt S hS q₁ = (s q₁).val - (s q₀).val := by
        have hpos : 0 < q₁.val := by dsimp [q₁]; omega
        have hprev : (⟨q₁.val - 1, by omega⟩ : Fin m) = q₀ := Fin.ext (by simp [q₁])
        simp [bigGapInt, s, hpos, hprev]
      have hge_g : (s q₁).val - (s q₀).val ≥ g := by
        by_contra hlt; push Not at hlt
        have hsh : shiftFin k ((s q₁).val - (s q₀).val) (s q₀) = s q₁ := by
          ext; rw [shiftFin_apply hk, Nat.add_sub_of_le (le_of_lt hlt_val),
            Nat.mod_eq_of_lt (s q₁).isLt]
        exact hfree ((s q₁).val - (s q₀).val) (by omega) hlt
          (by rw [hsh]; exact (hrange _).mpr ⟨q₁, rfl⟩)
      have hle_g : (s q₁).val - (s q₀).val ≤ g := by
        by_contra hgt; push Not at hgt
        obtain ⟨q₂, hq₂⟩ := (hrange _).mp hmem
        have hval2 : (s q₂).val = (s q₀).val + g := by
          rw [hq₂, shiftFin_apply hk, Nat.mod_eq_of_lt (by have := (s q₁).isLt; omega)]
        have hgt0 : q₀ < q₂ := by
          by_contra hle; push Not at hle
          have : (s q₂).val ≤ (s q₀).val := s.monotone hle; omega
        have hq1_le : q₁ ≤ q₂ := Nat.succ_le_of_lt hgt0
        have : (s q₁).val ≤ (s q₂).val := s.monotone hq1_le
        omega
      refine ⟨q₁, ?_, ?_⟩ <;> omega
    · have hq₀_eq : q₀ = ⟨m - 1, by omega⟩ := Fin.ext (by simp; have := q₀.isLt; omega)
      let q₁ : Fin m := ⟨0, hm⟩
      have hgap_eq : bigGapInt S hS q₁ = (s q₁).val + (k - (s q₀).val) := by
        simp [bigGapInt, s, q₁, hq₀_eq]
      have hge_g : (s q₁).val + (k - (s q₀).val) ≥ g := by
        by_contra hlt; push Not at hlt
        have hsh : shiftFin k ((s q₁).val + (k - (s q₀).val)) (s q₀) = s q₁ := by
          ext; rw [shiftFin_apply hk]
          have h1 : (s q₀).val + ((s q₁).val + (k - (s q₀).val)) = (s q₁).val + k := by
            have := (s q₀).isLt; omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (s q₁).isLt]
        have hpos_d : 1 ≤ (s q₁).val + (k - (s q₀).val) := by have := (s q₀).isLt; omega
        exact hfree _ hpos_d hlt (by rw [hsh]; exact (hrange _).mpr ⟨q₁, rfl⟩)
      have hle_g : (s q₁).val + (k - (s q₀).val) ≤ g := by
        by_contra hgt; push Not at hgt
        obtain ⟨q₂, hq₂⟩ := (hrange _).mp hmem
        have hle_last : (s q₂).val ≤ (s q₀).val := s.monotone (by rw [hq₀_eq]; exact Nat.le_sub_one_of_lt q₂.isLt)
        have hge_first : (s q₁).val ≤ (s q₂).val := s.monotone (Nat.zero_le _)
        have hmod : (s q₂).val = ((s q₀).val + g) % k := by rw [hq₂, shiftFin_apply hk]
        have hlt_k : (s q₀).val < k := (s q₀).isLt
        by_cases hwrap : (s q₀).val + g < k
        · rw [Nat.mod_eq_of_lt hwrap] at hmod; omega
        · have hsub : ((s q₀).val + g) % k = (s q₀).val + g - k := by
            have h1 : (s q₀).val + g = k + ((s q₀).val + g - k) := by omega
            conv_lhs => rw [h1]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hmod; omega
      refine ⟨q₁, ?_, ?_⟩ <;> omega
  · rintro ⟨q, hA, hB⟩
    have hmem_s : ∀ r : Fin m, s r ∈ S := fun r => by
      have := Finset.range_orderEmbOfFin S hS
      rw [← Finset.mem_coe, ← this]; exact ⟨r, rfl⟩
    by_cases hq : 0 < q.val
    · let q0 : Fin m := ⟨q.val - 1, by omega⟩
      have hgap : bigGapInt S hS q = (s q).val - (s q0).val := by simp [bigGapInt, s, hq, q0]
      have hlt_val : (s q0).val < (s q).val := s.strictMono (show q0.val < q.val by dsimp [q0]; omega)
      refine ⟨s q0, hmem_s q0, bigGapInt S hS q, hA, hB, bigGapInt_pos S hS q,
        bigGapInt_le S hS q, ?_, ?_⟩
      · have hsh : shiftFin k (bigGapInt S hS q) (s q0) = s q := by
          ext; rw [shiftFin_apply hk, hgap, Nat.add_sub_of_le (le_of_lt hlt_val),
            Nat.mod_eq_of_lt (s q).isLt]
        rw [hsh]; exact hmem_s q
      · intro t ht1 htg htin
        have hrange := Finset.range_orderEmbOfFin S hS
        rw [← Finset.mem_coe, ← hrange] at htin
        rcases htin with ⟨r, hr⟩
        have hval : (s r).val = (s q0).val + t := by
          rw [hr, shiftFin_apply hk, Nat.mod_eq_of_lt (by have := (s q).isLt; omega)]
        have hr_gt : q0.val < r.val := by
          by_contra hle; push Not at hle; have := s.monotone hle; change (s r).val ≤ (s q0).val at this; omega
        have hr_lt : r.val < q.val := by
          by_contra hge; push Not at hge; have := s.monotone hge; change (s q).val ≤ (s r).val at this; omega
        have hq0v : q0.val = q.val - 1 := rfl; omega
    · have hq0 : q = ⟨0, hm⟩ := Fin.ext (by simp; omega)
      let qlast : Fin m := ⟨m - 1, by omega⟩
      have hgap : bigGapInt S hS q = (s q).val + (k - (s qlast).val) := by
        simp [bigGapInt, s, hq, qlast]
      refine ⟨s qlast, hmem_s qlast, bigGapInt S hS q, hA, hB, bigGapInt_pos S hS q,
        bigGapInt_le S hS q, ?_, ?_⟩
      · have hsh : shiftFin k (bigGapInt S hS q) (s qlast) = s q := by
          ext; rw [shiftFin_apply hk, hgap]
          have h1 : (s qlast).val + ((s q).val + (k - (s qlast).val)) = (s q).val + k := by
            have := (s qlast).isLt; omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (s q).isLt]
        rw [hsh]; exact hmem_s q
      · intro t ht1 htg htin
        have hrange := Finset.range_orderEmbOfFin S hS
        rw [← Finset.mem_coe, ← hrange] at htin
        rcases htin with ⟨r, hr⟩
        have hle_last : (s r).val ≤ (s qlast).val := s.monotone (Nat.le_sub_one_of_lt r.isLt)
        have hge_first : (s q).val ≤ (s r).val := s.monotone (by rw [hq0]; exact Nat.zero_le _)
        have hmod : (s r).val = ((s qlast).val + t) % k := by rw [hr, shiftFin_apply hk]
        have hlt_k : (s qlast).val < k := (s qlast).isLt
        by_cases hwrap : (s qlast).val + t < k
        · rw [Nat.mod_eq_of_lt hwrap] at hmod; omega
        · have hsub : ((s qlast).val + t) % k = (s qlast).val + t - k := by
            have h1 : (s qlast).val + t = k + ((s qlast).val + t - k) := by omega
            conv_lhs => rw [h1]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hmod; omega

/-! ## Section 2: Rotation Invariance (`subsetsK` ↔ `subsetsZero`) -/

def subsetsZero (k m : ℕ) (hk : 0 < k) : Finset (Finset (Fin k)) :=
  (subsetsK k m).filter (fun S => (⟨0, hk⟩ : Fin k) ∈ S)

lemma card_subsetsZero {k m : ℕ} (hk : 0 < k) (hm : 1 ≤ m) :
    (subsetsZero k m hk).card = (k - 1).choose (m - 1) := by
  let rest : Finset (Fin k) := Finset.univ.erase ⟨0, hk⟩
  have hrest : rest.card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [← hrest, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun S _ => S.erase ⟨0, hk⟩) ?_ ?_ ?_
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSk, h0⟩
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩, ?_⟩
    rw [Finset.card_erase_of_mem h0, (Finset.mem_filter.mp hSk).2]
  · intro S₁ hS₁ S₂ hS₂ heq
    have h01 := (Finset.mem_filter.mp hS₁).2
    have h02 := (Finset.mem_filter.mp hS₂).2
    rw [← Finset.insert_erase h01, ← Finset.insert_erase h02, heq]
  · intro T hT
    rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
    have h0not : (⟨0, hk⟩ : Fin k) ∉ T := fun h => (Finset.mem_erase.mp (hTsub h)).1 rfl
    refine ⟨insert ⟨0, hk⟩ T, ?_, Finset.erase_insert h0not⟩
    simp only [subsetsZero, subsetsK, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.card_insert_of_notMem h0not, hTcard, Finset.mem_insert, true_or, and_true]
    omega

lemma prob_rotation_inv {k m : ℕ} (hk : 0 < k) (hm : 1 ≤ m) (hmk : m ≤ k)
    (P : Finset (Fin k) → Prop) [DecidablePred P]
    (hinv : ∀ S d, P (S.image (shiftFin k d)) ↔ P S) :
    (((subsetsK k m).filter P).card : ℝ) / (k.choose m : ℝ) =
      (((subsetsZero k m hk).filter P).card : ℝ) / ((k - 1).choose (m - 1) : ℝ) := by
  have hdouble : m * ((subsetsK k m).filter P).card = k * ((subsetsZero k m hk).filter P).card := by
    let LHS := ((subsetsK k m).filter P).sigma (fun S => S)
    let RHS := ((subsetsZero k m hk).filter P) ×ˢ (Finset.univ : Finset (Fin k))
    have hL : LHS.card = m * ((subsetsK k m).filter P).card := by
      rw [Finset.card_sigma]
      have hc : ∀ S ∈ (subsetsK k m).filter P, S.card = m := fun S hS =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]
    have hR : RHS.card = k * ((subsetsZero k m hk).filter P).card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
    rw [← hL, ← hR]
    refine Finset.card_bij
      (fun p _ => (p.1.image (shiftFin k (k - p.2.val)), p.2)) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hS, hxS⟩
      rcases Finset.mem_filter.mp hS with ⟨hSk, hPS⟩
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
      refine Finset.mem_filter.mpr ⟨?_, (hinv p.1 (k - p.2.val)).mpr hPS⟩
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · simp only [subsetsK, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Finset.card_image_of_injective _ (shiftFin k _).injective]
        exact (Finset.mem_filter.mp hSk).2
      · refine Finset.mem_image.mpr ⟨p.2, hxS, ?_⟩
        ext; rw [shiftFin_apply hk, Nat.add_sub_of_le (le_of_lt p.2.isLt), Nat.mod_self]
    · intro p₁ _ p₂ _ heq
      have h2 : p₁.2 = p₂.2 := congrArg Prod.snd heq
      have h1 : p₁.1.image (shiftFin k (k - p₁.2.val)) = p₂.1.image (shiftFin k (k - p₁.2.val)) := by
        have hfst : p₁.1.image (shiftFin k (k - p₁.2.val)) = p₂.1.image (shiftFin k (k - p₂.2.val)) :=
          congrArg Prod.fst heq
        rwa [← h2] at hfst
      have hS : p₁.1 = p₂.1 := Finset.image_injective (shiftFin k _).injective h1
      exact Sigma.ext hS (heq_of_eq h2)
    · intro q hq
      rcases Finset.mem_product.mp hq with ⟨hT, _⟩
      rcases Finset.mem_filter.mp hT with ⟨hTz, hPT⟩
      rcases Finset.mem_filter.mp hTz with ⟨hTk, h0T⟩
      let S := q.1.image (shiftFin k q.2.val)
      have hshift_back : S.image (shiftFin k (k - q.2.val)) = q.1 := by
        ext y; simp only [S, Finset.image_image, Finset.mem_image, Function.comp_apply]
        have hid : ∀ z : Fin k, shiftFin k (k - q.2.val) (shiftFin k q.2.val z) = z := fun z => by
          ext; rw [shiftFin_add hk, Nat.sub_add_cancel (le_of_lt q.2.isLt), shiftFin_apply hk,
            Nat.add_mod_right, Nat.mod_eq_of_lt z.isLt]
        simp_rw [hid]; simp
      have hq2S : q.2 ∈ S := by
        refine Finset.mem_image.mpr ⟨⟨0, hk⟩, h0T, ?_⟩
        ext; rw [shiftFin_apply hk, zero_add, Nat.mod_eq_of_lt q.2.isLt]
      refine ⟨⟨S, q.2⟩, Finset.mem_sigma.mpr ⟨?_, hq2S⟩, Prod.ext hshift_back rfl⟩
      refine Finset.mem_filter.mpr ⟨?_, (hinv q.1 q.2.val).mpr hPT⟩
      simp only [subsetsK, Finset.mem_filter, Finset.mem_univ, true_and, S]
      rw [Finset.card_image_of_injective _ (shiftFin k _).injective]
      exact (Finset.mem_filter.mp hTk).2
  have hchoose : m * k.choose m = k * (k - 1).choose (m - 1) := by
    have h1 := Nat.add_one_mul_choose_eq (k - 1) (m - 1)
    rw [Nat.sub_add_cancel hk, Nat.sub_add_cancel hm] at h1
    linarith
  have hd_r : (m : ℝ) * (((subsetsK k m).filter P).card : ℝ) =
      (k : ℝ) * (((subsetsZero k m hk).filter P).card : ℝ) := by exact_mod_cast hdouble
  have hc_r : (m : ℝ) * (k.choose m : ℝ) = (k : ℝ) * ((k - 1).choose (m - 1) : ℝ) := by
    exact_mod_cast hchoose
  have hpos1 : (k.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos hmk))
  have hpos2 : ((k - 1).choose (m - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (by omega)))
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_eq_div_iff hpos1 hpos2]
  have hmul : (m : ℝ) * (k : ℝ) * ((((subsetsK k m).filter P).card : ℝ) *
      ((k - 1).choose (m - 1) : ℝ)) =
      (m : ℝ) * (k : ℝ) * ((((subsetsZero k m hk).filter P).card : ℝ) * (k.choose m : ℝ)) := by
    calc (m : ℝ) * (k : ℝ) * ((((subsetsK k m).filter P).card : ℝ) *
            ((k - 1).choose (m - 1) : ℝ))
        = ((m : ℝ) * (((subsetsK k m).filter P).card : ℝ)) *
            ((k : ℝ) * ((k - 1).choose (m - 1) : ℝ)) := by ring
      _ = ((k : ℝ) * (((subsetsZero k m hk).filter P).card : ℝ)) *
            ((m : ℝ) * (k.choose m : ℝ)) := by rw [hd_r, ← hc_r]
      _ = _ := by ring
  exact mul_left_cancel₀ (mul_ne_zero hm0 hk0) hmul

/-! ## Section 3: Hypergeometric Upper Tail on `subsetsZero` -/

private lemma hypergeom_ratio_le {k m t : ℕ} (hm : 256 ≤ m) (hkm : 2 * m ≤ k) (ht : t < m / 3) :
    4 * ((k / 2).choose t * ((k - 1) - k / 2).choose ((m - 1) - t)) ≤
      3 * ((k / 2).choose (t + 1) * ((k - 1) - k / 2).choose ((m - 1) - (t + 1))) := by
  set h := k / 2
  set n := k - 1
  set r := m - 1
  have h1 := Nat.choose_succ_right_eq h t
  have h2 := Nat.choose_succ_right_eq (n - h) (r - (t + 1))
  have hr_eq : r - (t + 1) + 1 = r - t := by omega
  rw [hr_eq] at h2
  have hmul : (h.choose t * (n - h).choose (r - t)) * ((h - t) * (r - t)) =
      (h.choose (t + 1) * (n - h).choose (r - (t + 1))) *
        ((t + 1) * (n - h - (r - (t + 1)))) := by
    calc (h.choose t * (n - h).choose (r - t)) * ((h - t) * (r - t))
        = (h.choose t * (h - t)) * ((n - h).choose (r - t) * (r - t)) := by ring
      _ = (h.choose (t + 1) * (t + 1)) *
            ((n - h).choose (r - (t + 1)) * (n - h - (r - (t + 1)))) := by rw [← h1, h2]
      _ = _ := by ring
  have hpos_den : 0 < (h - t) * (r - t) := by
    have : 0 < h - t := by omega
    have : 0 < r - t := by omega
    positivity
  have hineq1 : 4 * (t + 1) ≤ 3 * (r - t) := by omega
  have hineq2 : n - h - (r - (t + 1)) ≤ h - t := by omega
  have hineq : 4 * ((t + 1) * (n - h - (r - (t + 1)))) ≤ 3 * ((h - t) * (r - t)) := by
    calc 4 * ((t + 1) * (n - h - (r - (t + 1))))
        = (4 * (t + 1)) * (n - h - (r - (t + 1))) := by ring
      _ ≤ (3 * (r - t)) * (h - t) := Nat.mul_le_mul hineq1 hineq2
      _ = 3 * ((h - t) * (r - t)) := by ring
  have hfin : (4 * (h.choose t * (n - h).choose (r - t))) * ((h - t) * (r - t)) ≤
      (3 * (h.choose (t + 1) * (n - h).choose (r - (t + 1)))) * ((h - t) * (r - t)) := by
    calc (4 * (h.choose t * (n - h).choose (r - t))) * ((h - t) * (r - t))
        = 4 * ((h.choose t * (n - h).choose (r - t)) * ((h - t) * (r - t))) := by ring
      _ = 4 * ((h.choose (t + 1) * (n - h).choose (r - (t + 1))) *
            ((t + 1) * (n - h - (r - (t + 1))))) := by rw [hmul]
      _ = (h.choose (t + 1) * (n - h).choose (r - (t + 1))) *
            (4 * ((t + 1) * (n - h - (r - (t + 1))))) := by ring
      _ ≤ (h.choose (t + 1) * (n - h).choose (r - (t + 1))) *
            (3 * ((h - t) * (r - t))) := Nat.mul_le_mul_left _ hineq
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hfin hpos_den

lemma prob_few_in_first_half_le {k m : ℕ} (hm : 256 ≤ m) (hkm : 2 * m ≤ k) :
    let hk : 0 < k := by omega
    (((subsetsZero k m hk).filter (fun S =>
      (S.filter (fun x : Fin k => 0 < x.val ∧ x.val ≤ k / 2)).card < m / 4)).card : ℝ) /
      ((k - 1).choose (m - 1) : ℝ) ≤
      (m : ℝ) * (3 / 4 : ℝ) ^ (m / 3 - m / 4) := by
  intro hk
  set h := k / 2
  set n := k - 1
  set r := m - 1
  let Aset : Finset (Fin k) := Finset.univ.filter (fun x : Fin k => 0 < x.val ∧ x.val ≤ h)
  let Bset : Finset (Fin k) := Finset.univ.filter (fun x : Fin k => h < x.val)
  have hAcard : Aset.card = h := by
    have : Aset = (Finset.Icc 1 h).attach.image (fun x => ⟨x.1, by
        have := (Finset.mem_Icc.mp x.2).2; omega⟩) := by
      ext x; simp only [Aset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ => ⟨x.val, ⟨h1, h2⟩, rfl⟩, fun ⟨_, ⟨h1, h2⟩, h3⟩ => h3 ▸ ⟨h1, h2⟩⟩
    rw [this, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Nat.card_Icc]; omega
  have hBcard : Bset.card = n - h := by
    have : Bset = (Finset.Icc (h + 1) n).attach.image (fun x => ⟨x.1, by
        have := (Finset.mem_Icc.mp x.2).2; omega⟩) := by
      ext x; simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_Icc]
      exact ⟨fun h1 => ⟨x.val, ⟨by omega, by have := x.isLt; omega⟩, rfl⟩,
             fun ⟨_, ⟨h1, _⟩, h3⟩ => by rw [← h3]; simp; omega⟩
    rw [this, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Nat.card_Icc]; omega
  have hfiber : ∀ t : ℕ, t ≤ r →
      ((subsetsZero k m hk).filter (fun S => (S ∩ Aset).card = t)).card =
        h.choose t * (n - h).choose (r - t) := by
    intro t htr
    rw [← hBcard, ← hAcard, ← Finset.card_powersetCard, ← Finset.card_powersetCard,
      ← Finset.card_product]
    refine Finset.card_bij (fun S _ => (S ∩ Aset, S ∩ Bset)) ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSz, hct⟩
      rcases Finset.mem_filter.mp hSz with ⟨hSk, h0S⟩
      have hScard : S.card = m := (Finset.mem_filter.mp hSk).2
      have hpart : S = insert ⟨0, hk⟩ ((S ∩ Aset) ∪ (S ∩ Bset)) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, Aset, Bset,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hxS; by_cases hx0 : x = ⟨0, hk⟩
          · exact Or.inl hx0
          · right; have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h0 => hx0 (Fin.ext h0))
            by_cases hle : x.val ≤ h
            · exact Or.inl ⟨hxS, hpos, hle⟩
            · exact Or.inr ⟨hxS, by omega⟩
        · rintro (rfl | ⟨hxS, _⟩ | ⟨hxS, _⟩) <;> assumption
      have hdisjAB : Disjoint (S ∩ Aset) (S ∩ Bset) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have ha := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
        have hb := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
        omega
      have h0not : (⟨0, hk⟩ : Fin k) ∉ (S ∩ Aset) ∪ (S ∩ Bset) := by
        simp [Aset, Bset]
      have hcard_eq : m = (S ∩ Aset).card + (S ∩ Bset).card + 1 := by
        conv_lhs => rw [← hScard, hpart]
        rw [Finset.card_insert_of_notMem h0not, Finset.card_union_of_disjoint hdisjAB]
      exact Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hct⟩,
         Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, by dsimp only; omega⟩⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      have hA : S₁ ∩ Aset = S₂ ∩ Aset := congrArg Prod.fst heq
      have hB : S₁ ∩ Bset = S₂ ∩ Bset := congrArg Prod.snd heq
      have h01 := (Finset.mem_filter.mp (Finset.mem_filter.mp hS₁).1).2
      have h02 := (Finset.mem_filter.mp (Finset.mem_filter.mp hS₂).1).2
      ext x
      by_cases hx0 : x = ⟨0, hk⟩
      · subst hx0; exact ⟨fun _ => h02, fun _ => h01⟩
      · have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h0 => hx0 (Fin.ext h0))
        by_cases hle : x.val ≤ h
        · have hxA : x ∈ Aset := by simp [Aset, hpos, hle]
          have := Finset.ext_iff.mp hA x; simpa [hxA] using this
        · have hxB : x ∈ Bset := by simp [Bset]; omega
          have := Finset.ext_iff.mp hB x; simpa [hxB] using this
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_powersetCard.mp hp1 with ⟨hsub1, hc1⟩
      rcases Finset.mem_powersetCard.mp hp2 with ⟨hsub2, hc2⟩
      have hdisj : Disjoint p.1 p.2 := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have ha := (Finset.mem_filter.mp (hsub1 hx1)).2
        have hb := (Finset.mem_filter.mp (hsub2 hx2)).2; omega
      have h0not : (⟨0, hk⟩ : Fin k) ∉ p.1 ∪ p.2 := by
        intro hmem; rcases Finset.mem_union.mp hmem with h1 | h2
        · have h := (Finset.mem_filter.mp (hsub1 h1)).2; dsimp only at h; omega
        · have h := (Finset.mem_filter.mp (hsub2 h2)).2; dsimp only at h; omega
      let S := insert ⟨0, hk⟩ (p.1 ∪ p.2)
      have hSA : S ∩ Aset = p.1 := by
        ext x; simp only [S, Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | h1 | h2, hxA⟩
          · have h := (Finset.mem_filter.mp hxA).2; dsimp only at h; omega
          · exact h1
          · have ha := (Finset.mem_filter.mp hxA).2
            have hb := (Finset.mem_filter.mp (hsub2 h2)).2; omega
        · intro hx1; exact ⟨Or.inr (Or.inl hx1), hsub1 hx1⟩
      have hSB : S ∩ Bset = p.2 := by
        ext x; simp only [S, Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | h1 | h2, hxB⟩
          · have h := (Finset.mem_filter.mp hxB).2; dsimp only at h; omega
          · have ha := (Finset.mem_filter.mp (hsub1 h1)).2
            have hb := (Finset.mem_filter.mp hxB).2; omega
          · exact h2
        · intro hx2; exact ⟨Or.inr (Or.inr hx2), hsub2 hx2⟩
      refine ⟨S, ?_, Prod.ext hSA hSB⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, Finset.mem_insert_self _ _⟩,
        by rw [hSA, hc1]⟩
      simp only [subsetsK, Finset.mem_filter, Finset.mem_univ, true_and, S,
        Finset.card_insert_of_notMem h0not, Finset.card_union_of_disjoint hdisj, hc1, hc2]
      omega
  -- Each fiber t < m/4 satisfies count(t) / C(n, r) ≤ (3/4)^(m/3 - t)
  have hterm : ∀ t : ℕ, t < m / 4 →
      (((subsetsZero k m hk).filter (fun S => (S ∩ Aset).card = t)).card : ℝ) /
        (n.choose r : ℝ) ≤ (3 / 4 : ℝ) ^ (m / 3 - m / 4) := by
    intro t ht
    have hstep : ∀ d : ℕ, ∀ u : ℕ, u + d ≤ m / 3 →
        (h.choose u * (n - h).choose (r - u) : ℝ) ≤
          (3 / 4 : ℝ) ^ d * (h.choose (u + d) * (n - h).choose (r - (u + d)) : ℝ) := by
      intro d; induction d with
      | zero => intro u _; simp
      | succ d ih =>
        intro u hud
        have h1 : (h.choose u * (n - h).choose (r - u) : ℝ) ≤
            (3 / 4 : ℝ) * (h.choose (u + 1) * (n - h).choose (r - (u + 1)) : ℝ) := by
          have hr_nat := hypergeom_ratio_le hm hkm (show u < m / 3 by omega)
          have hr_r : (4 : ℝ) * ((h.choose u * (n - h).choose (r - u) : ℕ) : ℝ) ≤
              3 * ((h.choose (u + 1) * (n - h).choose (r - (u + 1)) : ℕ) : ℝ) := by
            exact_mod_cast hr_nat
          push_cast at hr_r; linarith
        have h2 := ih (u + 1) (by omega)
        have heq : u + 1 + d = u + (d + 1) := by omega
        rw [heq] at h2
        calc (h.choose u * (n - h).choose (r - u) : ℝ)
            ≤ (3 / 4 : ℝ) * (h.choose (u + 1) * (n - h).choose (r - (u + 1)) : ℝ) := h1
          _ ≤ (3 / 4 : ℝ) * ((3 / 4 : ℝ) ^ d *
                (h.choose (u + (d + 1)) * (n - h).choose (r - (u + (d + 1))) : ℝ)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = _ := by rw [pow_succ']; ring
    have hle_total : h.choose (m / 3) * (n - h).choose (r - m / 3) ≤ n.choose r := by
      rw [← hfiber (m / 3) (by omega), ← card_subsetsZero hk (by omega)]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    rw [hfiber t (by omega)]
    have hc_pos : (0 : ℝ) < (n.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    rw [div_le_iff₀ hc_pos]
    have hpow := hstep (m / 3 - t) t (by omega)
    rw [Nat.add_sub_of_le (by omega)] at hpow
    have hpow_mono : (3 / 4 : ℝ) ^ (m / 3 - t) ≤ (3 / 4 : ℝ) ^ (m / 3 - m / 4) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc ((h.choose t * (n - h).choose (r - t) : ℕ) : ℝ)
        = (h.choose t : ℝ) * ((n - h).choose (r - t) : ℝ) := by push_cast; rfl
      _ ≤ (3 / 4 : ℝ) ^ (m / 3 - t) *
            ((h.choose (m / 3) : ℝ) * ((n - h).choose (r - m / 3) : ℝ)) := hpow
      _ ≤ (3 / 4 : ℝ) ^ (m / 3 - m / 4) * (n.choose r : ℝ) :=
          mul_le_mul hpow_mono (by exact_mod_cast hle_total) (by positivity) (by positivity)
  have hpart : ((subsetsZero k m hk).filter (fun S =>
        (S.filter (fun x : Fin k => 0 < x.val ∧ x.val ≤ k / 2)).card < m / 4)).card =
      ∑ t ∈ Finset.range (m / 4),
        ((subsetsZero k m hk).filter (fun S => (S ∩ Aset).card = t)).card := by
    have hfilt_eq : ∀ S : Finset (Fin k),
        S.filter (fun x : Fin k => 0 < x.val ∧ x.val ≤ k / 2) = S ∩ Aset := fun S => by
      ext x; simp [Aset, h]
    simp_rw [hfilt_eq]
    rw [Finset.card_eq_sum_card_fiberwise (f := fun S => (S ∩ Aset).card)
      (fun S hS => Finset.mem_range.mpr (Finset.mem_filter.mp hS).2)]
    refine Finset.sum_congr rfl fun t ht => congrArg Finset.card ?_
    ext S; simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2 ▸ ht⟩, h2⟩⟩
  rw [hpart, Nat.cast_sum, Finset.sum_div]
  calc ∑ t ∈ Finset.range (m / 4),
        (((subsetsZero k m hk).filter (fun S => (S ∩ Aset).card = t)).card : ℝ) / (n.choose r : ℝ)
      ≤ ∑ _t ∈ Finset.range (m / 4), (3 / 4 : ℝ) ^ (m / 3 - m / 4) :=
        Finset.sum_le_sum fun t ht => hterm t (Finset.mem_range.mp ht)
    _ = ((m / 4 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ (m / 3 - m / 4) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (m : ℝ) * (3 / 4 : ℝ) ^ (m / 3 - m / 4) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.div_le_self m 4)) (by positivity)

/-! ## Section 4: Sequential Stars-and-Bars Conditioning for a Single Box -/

private lemma hockey_stick (N r : ℕ) (hr : 1 ≤ r) :
    ∑ g ∈ Finset.Icc 1 N, (N - g).choose (r - 1) = N.choose r := by
  induction N with
  | zero =>
    have hempty : Finset.Icc 1 0 = ∅ := by ext x; simp
    rw [hempty, Finset.sum_empty, Nat.choose_eq_zero_of_lt hr]
  | succ N ih =>
    have hsplit : Finset.Icc 1 (N + 1) = insert 1 ((Finset.Icc 1 N).image (· + 1)) := by
      ext g; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h1 with rfl | hgt
        · left; rfl
        · right; exact ⟨g - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨a, ⟨h1, h2⟩, rfl⟩) <;> omega
    have hnm : (1 : ℕ) ∉ (Finset.Icc 1 N).image (· + 1) := by
      simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and]; omega
    rw [hsplit, Finset.sum_insert hnm, Finset.sum_image (fun _ _ _ _ h => by omega)]
    have hsub : ∀ a ∈ Finset.Icc 1 N, (N + 1 - (a + 1)).choose (r - 1) = (N - a).choose (r - 1) :=
      fun _ _ => by congr 1; omega
    rw [Finset.sum_congr rfl hsub, ih, show N + 1 - 1 = N by omega]
    have hr' : r = (r - 1) + 1 := by omega
    have hrs : (r - 1).succ = r := by omega
    conv_rhs => rw [hr']
    rw [Nat.choose_succ_succ, hrs]

private lemma choose_ratio_lower {N r g : ℕ} (hr : 1 ≤ r) (hg1 : 1 ≤ g) (hgr : g + r ≤ N) :
    ((r : ℝ) / (N : ℝ)) * (1 - (g : ℝ) / ((N - r : ℕ) : ℝ)) ^ (r - 1) * (N.choose r : ℝ) ≤
      ((N - g).choose (r - 1) : ℝ) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr0 : (0 : ℝ) < ((N - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase : (N.choose r : ℝ) = ((N : ℝ) / (r : ℝ)) * ((N - 1).choose (r - 1) : ℝ) := by
    have h1 := Nat.add_one_mul_choose_eq (N - 1) (r - 1)
    rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel hr] at h1
    have h1r : (N : ℝ) * ((N - 1).choose (r - 1) : ℝ) = (N.choose r : ℝ) * (r : ℝ) := by
      exact_mod_cast h1
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hr0]; linarith
  rw [hbase]
  have hcancel : ((r : ℝ) / (N : ℝ)) * (1 - (g : ℝ) / ((N - r : ℕ) : ℝ)) ^ (r - 1) *
      (((N : ℝ) / (r : ℝ)) * ((N - 1).choose (r - 1) : ℝ)) =
      (1 - (g : ℝ) / ((N - r : ℕ) : ℝ)) ^ (r - 1) * ((N - 1).choose (r - 1) : ℝ) := by
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [ne_of_gt hN0, hr0]
  rw [hcancel]
  -- Induction on m = r - 1: (1 - g/(N - r))^m * C(N - 1, m) ≤ C(N - g, m)
  have hind : ∀ s : ℕ, s ≤ r - 1 →
      (1 - (g : ℝ) / ((N - r : ℕ) : ℝ)) ^ s * ((N - 1).choose s : ℝ) ≤
        ((N - g).choose s : ℝ) := by
    intro s; induction s with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      have h1 := Nat.choose_succ_right_eq (N - 1) s
      have h2 := Nat.choose_succ_right_eq (N - g) s
      have h1r : ((N - 1).choose (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ) =
          ((N - 1).choose s : ℝ) * ((N - 1 - s : ℕ) : ℝ) := by exact_mod_cast h1
      have h2r : ((N - g).choose (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ) =
          ((N - g).choose s : ℝ) * ((N - g - s : ℕ) : ℝ) := by exact_mod_cast h2
      have hfac : (1 - (g : ℝ) / ((N - r : ℕ) : ℝ)) * ((N - 1 - s : ℕ) : ℝ) ≤
          ((N - g - s : ℕ) : ℝ) := by
        have h1_le : (N - r : ℕ) ≤ N - 1 - s := by omega
        have hsub : ((N - 1 - s : ℕ) : ℝ) - ((N - g - s : ℕ) : ℝ) = ((g - 1 : ℕ) : ℝ) := by
          have : (N - g - s) + (g - 1) = N - 1 - s := by omega
          have : ((N - g - s : ℕ) : ℝ) + ((g - 1 : ℕ) : ℝ) = ((N - 1 - s : ℕ) : ℝ) := by
            exact_mod_cast this
          linarith
        have hrat : (g : ℝ) / ((N - r : ℕ) : ℝ) * ((N - 1 - s : ℕ) : ℝ) ≥ ((g - 1 : ℕ) : ℝ) := by
          rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hNr0]
          have hcast1 : ((g - 1 : ℕ) : ℝ) ≤ (g : ℝ) := Nat.cast_le.mpr (Nat.sub_le g 1)
          have hcast2 : ((N - r : ℕ) : ℝ) ≤ ((N - 1 - s : ℕ) : ℝ) := Nat.cast_le.mpr h1_le
          exact mul_le_mul hcast1 hcast2 (by positivity) (by positivity)
        linarith
      have hspos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1nn : 0 ≤ 1 - (g : ℝ) / ((N - r : ℕ) : ℝ) := by
        rw [sub_nonneg, div_le_one hNr0]; exact_mod_cast (show g ≤ N - r by omega)
      have hstep : (1 - (g : ℝ) / ((N - r : ℕ) : ℝ)) ^ (s + 1) *
          (((N - 1).choose (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ)) ≤
          ((N - g).choose (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ) := by
        rw [h1r, h2r, pow_succ]
        calc (1 - (g : ℝ) / ((N - r : ℕ) : ℝ)) ^ s * (1 - (g : ℝ) / ((N - r : ℕ) : ℝ)) *
              (((N - 1).choose s : ℝ) * ((N - 1 - s : ℕ) : ℝ))
            = ((1 - (g : ℝ) / ((N - r : ℕ) : ℝ)) ^ s * ((N - 1).choose s : ℝ)) *
              ((1 - (g : ℝ) / ((N - r : ℕ) : ℝ)) * ((N - 1 - s : ℕ) : ℝ)) := by ring
          _ ≤ ((N - g).choose s : ℝ) * ((N - g - s : ℕ) : ℝ) :=
              mul_le_mul (ih (by omega)) hfac (mul_nonneg h1nn (Nat.cast_nonneg _))
                (Nat.cast_nonneg _)
      exact le_of_mul_le_mul_right (by linarith) hspos
  exact hind (r - 1) le_rfl

private lemma one_sub_ge_exp_neg_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have h2 : 1 ≤ (1 + 2 * x) * (1 - x) := by nlinarith
  have h3 : 1 ≤ Real.exp (2 * x) * (1 - x) := h2.trans (mul_le_mul_of_nonneg_right h1 (by linarith))
  have hpos : 0 < Real.exp (2 * x) := Real.exp_pos _
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg, inv_eq_one_div, div_le_iff₀ hpos]
  linarith

noncomputable def R_cut (m : ℕ) : ℝ := Real.log (m : ℝ) / 48

noncomputable def N_box (m : ℕ) : ℕ := Nat.ceil (R_cut m * (m : ℝ) ^ (5 / 8 : ℝ))

noncomputable def δ_box (m : ℕ) : ℝ := R_cut m / (N_box m : ℝ)

def AllBoxesHit (k m : ℕ) (S : Finset (Fin k)) (hS : S.card = m) : Prop :=
  ∀ r : Fin (N_box m), ∃ q : Fin m,
    (r.val : ℝ) * δ_box m ≤ bVec S hS q ∧ bVec S hS q ≤ ((r.val + 1 : ℕ) : ℝ) * δ_box m

private lemma R_cut_bounds {m : ℕ} (hm : 256 ≤ m) :
    1 / 12 ≤ R_cut m ∧ R_cut m ≤ (m : ℝ) ^ (3 / 8 : ℝ) ∧
    1 ≤ R_cut m * (m : ℝ) ^ (5 / 8 : ℝ) := by
  have hm_r : (256 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogm : (4 : ℝ) ≤ Real.log (m : ℝ) := by
    have h256 : (2 : ℝ) ^ (8 : ℕ) ≤ (m : ℝ) := by norm_num; linarith
    have h1 : Real.log ((2 : ℝ) ^ (8 : ℕ)) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by positivity) h256
    rw [Real.log_pow] at h1
    push_cast at h1; linarith
  have hR_lo : 1 / 12 ≤ R_cut m := by unfold R_cut; linarith
  have hR_hi : R_cut m ≤ (m : ℝ) ^ (3 / 8 : ℝ) := by
    unfold R_cut
    have hmpos : (0 : ℝ) < (m : ℝ) ^ (3 / 8 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have h1 := Real.log_le_sub_one_of_pos hmpos
    rw [Real.log_rpow (by linarith)] at h1
    linarith
  have hm58 : (32 : ℝ) ≤ (m : ℝ) ^ (5 / 8 : ℝ) := by
    have h256 : (32 : ℝ) = ((256 : ℝ) ^ (5 / 8 : ℝ)) := by
      have : (256 : ℝ) = (2 : ℝ) ^ (8 : ℝ) := by norm_num
      rw [this, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h256]
    exact Real.rpow_le_rpow (by norm_num) hm_r (by norm_num)
  refine ⟨hR_lo, hR_hi, ?_⟩
  calc (1 : ℝ) ≤ (1 / 12 : ℝ) * 32 := by norm_num
    _ ≤ R_cut m * (m : ℝ) ^ (5 / 8 : ℝ) :=
      mul_le_mul hR_lo hm58 (by norm_num) (by linarith)

private def GoodPref (k A B j : ℕ) : Finset (Finset ℕ) :=
  (Finset.powersetCard j (Finset.Icc 1 (k / 2))).filter fun T =>
    ∃ hT : T.card = j,
      ∀ i : Fin j,
        let prev := if hi : 0 < i.val then (T.orderEmbOfFin hT) ⟨i.val - 1, by omega⟩ else 0
        let cur := (T.orderEmbOfFin hT) i
        ¬ (A ≤ cur - prev ∧ cur - prev ≤ B)

private def maxOf (T : Finset ℕ) : ℕ := T.sup id

private noncomputable def prefWeight (k m A B j : ℕ) : ℝ :=
  ∑ T ∈ GoodPref k A B j, (((k - 1 - maxOf T).choose (m - 1 - j) : ℕ) : ℝ)

private lemma prefWeight_zero {k m A B : ℕ} :
    prefWeight k m A B 0 = ((k - 1).choose (m - 1) : ℝ) := by
  have h0 : GoodPref k A B 0 = {∅} := by
    ext T; simp only [GoodPref, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hc⟩, _⟩; exact Finset.card_eq_zero.mp hc
    · rintro rfl; exact ⟨⟨Finset.empty_subset _, Finset.card_empty⟩, ⟨rfl, fun i => Fin.elim0 i⟩⟩
  simp [prefWeight, h0, maxOf]

private lemma prefWeight_step {k m A B j : ℕ} {p : ℝ} (hm : 256 ≤ m) (hkm : m ^ 5 ≤ k)
    (hA1 : 1 ≤ A) (hB4 : 4 * B ≤ k) (hj : j < m / 4)
    (hstep_box : ∀ s : ℕ, s ≤ k / 2 →
      p * ((k - 1 - s).choose (m - 1 - j) : ℝ) ≤
        ∑ g ∈ Finset.Icc A B, ((k - 1 - s - g).choose (m - 2 - j) : ℝ)) :
    prefWeight k m A B (j + 1) ≤ (1 - p) * prefWeight k m A B j := by
  have hdecomp : prefWeight k m A B (j + 1) ≤
      ∑ T ∈ GoodPref k A B j, ∑ g ∈ (Finset.Icc 1 (k - 1 - maxOf T)).filter (fun g => ¬ (A ≤ g ∧ g ≤ B)),
        (((k - 1 - maxOf T - g).choose (m - 2 - j) : ℕ) : ℝ) := by
    let mapF : Finset ℕ → Finset ℕ × ℕ := fun T' =>
      (T'.erase (maxOf T'), maxOf T' - maxOf (T'.erase (maxOf T')))
    let target := (GoodPref k A B j).sigma fun T =>
      (Finset.Icc 1 (k - 1 - maxOf T)).filter (fun g => ¬ (A ≤ g ∧ g ≤ B))
    have hmaps : ∀ T' ∈ GoodPref k A B (j + 1),
        (⟨(mapF T').1, (mapF T').2⟩ : Σ _ : Finset ℕ, ℕ) ∈ target := by
      intro T' hT'
      rcases Finset.mem_filter.mp hT' with ⟨hpow, ⟨hcard, hnogap⟩⟩
      rcases Finset.mem_powersetCard.mp hpow with ⟨hsub, _⟩
      set s := T'.orderEmbOfFin hcard
      have hne : T'.Nonempty := Finset.card_pos.mp (by omega)
      have hmax_eq : maxOf T' = s ⟨j, Nat.lt_succ_self j⟩ := by
        unfold maxOf
        apply le_antisymm
        · refine Finset.sup_le fun x hx => ?_
          have hr := Finset.range_orderEmbOfFin T' hcard
          rw [← Finset.mem_coe, ← hr] at hx
          rcases hx with ⟨i, rfl⟩
          exact s.monotone (Nat.le_of_lt_succ i.isLt)
        · have hm : s ⟨j, Nat.lt_succ_self j⟩ ∈ T' := by
            have hr := Finset.range_orderEmbOfFin T' hcard
            rw [← Finset.mem_coe, ← hr]; exact ⟨⟨j, Nat.lt_succ_self j⟩, rfl⟩
          exact Finset.le_sup (f := id) hm
      have hmax_mem : maxOf T' ∈ T' := by
        rw [hmax_eq]; have hr := Finset.range_orderEmbOfFin T' hcard
        rw [← Finset.mem_coe, ← hr]; exact ⟨⟨j, Nat.lt_succ_self j⟩, rfl⟩
      let T := T'.erase (maxOf T')
      have hTcard : T.card = j := by rw [Finset.card_erase_of_mem hmax_mem, hcard]; omega
      have hTemb : ∀ i : Fin j, (T.orderEmbOfFin hTcard) i = s i.castSucc := by
        have hT_eq : T = Finset.univ.image (fun i : Fin j => s i.castSucc) := by
          ext x; simp only [T, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
          have hr := Finset.range_orderEmbOfFin T' hcard
          constructor
          · rintro ⟨hne_m, hxT'⟩
            rw [← Finset.mem_coe, ← hr] at hxT'
            rcases hxT' with ⟨r, rfl⟩
            have hlt : r.val < j := by
              have hne' : r ≠ ⟨j, Nat.lt_succ_self j⟩ := fun h => hne_m (by rw [hmax_eq, h])
              have hne_v : r.val ≠ j := fun h => hne' (Fin.ext h)
              have := r.isLt; omega
            exact ⟨⟨r.val, hlt⟩, rfl⟩
          · rintro ⟨i, rfl⟩
            refine ⟨?_, by rw [← Finset.mem_coe, ← hr]; exact ⟨i.castSucc, rfl⟩⟩
            rw [hmax_eq]; exact ne_of_lt (s.strictMono (show i.castSucc < ⟨j, _⟩ from i.isLt))
        have hmono : StrictMono (fun i : Fin j => s i.castSucc) :=
          fun a b hab => s.strictMono hab
        let e : Fin j ↪o ℕ := OrderEmbedding.ofStrictMono (fun i : Fin j => s i.castSucc) hmono
        have hrange_e : Set.range e = (T : Set ℕ) := by
          ext x; simp [e, hT_eq]
        exact orderEmb_eq_of_range_eq (T.orderEmbOfFin hTcard) e
          (by rw [Finset.range_orderEmbOfFin, hrange_e])
      have hmaxT : maxOf T = if hj0 : 0 < j then s ⟨j - 1, by omega⟩ else 0 := by
        split_ifs with hj0
        · unfold maxOf
          apply le_antisymm
          · refine Finset.sup_le fun x hx => ?_
            have hr := Finset.range_orderEmbOfFin T hTcard
            rw [← Finset.mem_coe, ← hr] at hx
            rcases hx with ⟨i, rfl⟩
            rw [hTemb i]; exact s.monotone (show i.castSucc ≤ ⟨j - 1, by omega⟩ by
              change i.val ≤ j - 1; omega)
          · have hm : s ⟨j - 1, by omega⟩ ∈ T := by
              have hcs : (⟨j - 1, by omega⟩ : Fin j).castSucc = ⟨j - 1, by omega⟩ := rfl
              rw [← hcs, ← hTemb ⟨j - 1, by omega⟩]
              have hr := Finset.range_orderEmbOfFin T hTcard
              rw [← Finset.mem_coe, ← hr]; exact ⟨⟨j - 1, by omega⟩, rfl⟩
            exact Finset.le_sup (f := id) hm
        · have hjz : j = 0 := by omega
          have hTe : T = ∅ := Finset.card_eq_zero.mp (by omega)
          simp [maxOf, hTe]
      refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨(Finset.erase_subset _ _).trans hsub, hTcard⟩, ⟨hTcard, ?_⟩⟩
        intro i
        have hgi := hnogap i.castSucc
        rw [hTemb i]
        by_cases hi : 0 < i.val
        · simp only [Fin.val_castSucc, hi, ↓reduceDIte] at hgi ⊢
          rw [hTemb ⟨i.val - 1, by omega⟩]
          exact hgi
        · simp only [Fin.val_castSucc, hi, ↓reduceDIte] at hgi ⊢
          exact hgi
      · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
        · change 1 ≤ maxOf T' - maxOf T
          rw [hmax_eq, hmaxT]
          split_ifs with hj0
          · have := s.strictMono (show (⟨j - 1, by omega⟩ : Fin (j + 1)) < ⟨j, by omega⟩ by
              change j - 1 < j; omega)
            omega
          · have := (Finset.mem_Icc.mp (hsub hmax_mem)).1
            rw [hmax_eq] at this; omega
        · change maxOf T' - maxOf T ≤ k - 1 - maxOf T
          have hle_half := (Finset.mem_Icc.mp (hsub hmax_mem)).2
          have hmaxT_le : maxOf T ≤ maxOf T' := Finset.sup_mono (Finset.erase_subset _ _)
          have h2 : 2 ≤ k := by
            have : m ≤ m ^ 5 := le_self_pow₀ (by omega) (by norm_num); omega
          omega
        · change ¬ (A ≤ maxOf T' - maxOf T ∧ maxOf T' - maxOf T ≤ B)
          have hglast := hnogap ⟨j, Nat.lt_succ_self j⟩
          rw [hmax_eq, hmaxT]
          exact hglast
    have hinj : Set.InjOn (fun T' : Finset ℕ => (⟨(mapF T').1, (mapF T').2⟩ : Σ _ : Finset ℕ, ℕ))
        (GoodPref k A B (j + 1)) := by
      intro T₁ hT₁ T₂ hT₂ heq
      have h1 : (mapF T₁).1 = (mapF T₂).1 := congrArg Sigma.fst heq
      have h2 : (mapF T₁).2 = (mapF T₂).2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      have hm1_mem : maxOf T₁ ∈ T₁ := by
        have hc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT₁).1).2
        obtain ⟨x, hx, hxeq⟩ := Finset.exists_mem_eq_sup T₁ (Finset.card_pos.mp (by omega)) id
        change T₁.sup id ∈ T₁; rw [hxeq]; exact hx
      have hm2_mem : maxOf T₂ ∈ T₂ := by
        have hc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT₂).1).2
        obtain ⟨x, hx, hxeq⟩ := Finset.exists_mem_eq_sup T₂ (Finset.card_pos.mp (by omega)) id
        change T₂.sup id ∈ T₂; rw [hxeq]; exact hx
      have hle1 : maxOf (T₁.erase (maxOf T₁)) ≤ maxOf T₁ :=
        Finset.sup_mono (Finset.erase_subset _ _)
      have hle2 : maxOf (T₂.erase (maxOf T₂)) ≤ maxOf T₂ :=
        Finset.sup_mono (Finset.erase_subset _ _)
      have hmax_eq : maxOf T₁ = maxOf T₂ := by
        dsimp [mapF] at h1 h2; rw [h1] at h2 hle1; omega
      rw [← Finset.insert_erase hm1_mem, ← Finset.insert_erase hm2_mem, hmax_eq]
      have h1' : T₁.erase (maxOf T₂) = T₂.erase (maxOf T₂) := by
        dsimp [mapF] at h1; rwa [hmax_eq] at h1
      exact congrArg (insert (maxOf T₂)) h1'
    have hsub_img : (GoodPref k A B (j + 1)).image
        (fun T' => (⟨(mapF T').1, (mapF T').2⟩ : Σ _ : Finset ℕ, ℕ)) ⊆ target :=
      Finset.image_subset_iff.mpr hmaps
    have hsum_img : prefWeight k m A B (j + 1) = ∑ p ∈ (GoodPref k A B (j + 1)).image
          (fun T' => (⟨(mapF T').1, (mapF T').2⟩ : Σ _ : Finset ℕ, ℕ)),
          (((k - 1 - maxOf p.1 - p.2).choose (m - 2 - j) : ℕ) : ℝ) := by
      unfold prefWeight
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun T' _ => ?_
      have hle : maxOf (T'.erase (maxOf T')) ≤ maxOf T' :=
        Finset.sup_mono (Finset.erase_subset _ _)
      have h1 : k - 1 - maxOf (T'.erase (maxOf T')) -
          (maxOf T' - maxOf (T'.erase (maxOf T'))) = k - 1 - maxOf T' := by omega
      have h2 : m - 1 - (j + 1) = m - 2 - j := by omega
      dsimp only [mapF]; rw [h1, h2]
    rw [hsum_img]
    calc ∑ p ∈ (GoodPref k A B (j + 1)).image (fun T' => (⟨(mapF T').1, (mapF T').2⟩ : Σ _ : Finset ℕ, ℕ)),
            (((k - 1 - maxOf p.1 - p.2).choose (m - 2 - j) : ℕ) : ℝ)
        ≤ ∑ p ∈ target, (((k - 1 - maxOf p.1 - p.2).choose (m - 2 - j) : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ => Nat.cast_nonneg _
      _ = _ := Finset.sum_sigma _ _ _
  refine hdecomp.trans ?_
  unfold prefWeight; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun T hT => ?_
  have hmax_le : maxOf T ≤ k / 2 := by
    have hsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1
    exact Finset.sup_le fun x hx => (Finset.mem_Icc.mp (hsub hx)).2
  have hB_le : B ≤ k - 1 - maxOf T := by
    have : 256 ≤ k := le_trans (le_trans hm (le_self_pow₀ (by omega) (by norm_num))) hkm
    omega
  have htot_sum : ∑ g ∈ Finset.Icc 1 (k - 1 - maxOf T),
      (((k - 1 - maxOf T - g).choose (m - 2 - j) : ℕ) : ℝ) =
      (((k - 1 - maxOf T).choose (m - 1 - j) : ℕ) : ℝ) := by
    have hs := hockey_stick (k - 1 - maxOf T) (m - 1 - j) (by omega)
    have heq : m - 1 - j - 1 = m - 2 - j := by omega
    rw [heq] at hs; exact_mod_cast hs
  have hsplit_sum : ∑ g ∈ (Finset.Icc 1 (k - 1 - maxOf T)).filter (fun g => ¬ (A ≤ g ∧ g ≤ B)),
        (((k - 1 - maxOf T - g).choose (m - 2 - j) : ℕ) : ℝ) +
      ∑ g ∈ Finset.Icc A B, (((k - 1 - maxOf T - g).choose (m - 2 - j) : ℕ) : ℝ) =
      ∑ g ∈ Finset.Icc 1 (k - 1 - maxOf T),
        (((k - 1 - maxOf T - g).choose (m - 2 - j) : ℕ) : ℝ) := by
    have hflt : (Finset.Icc 1 (k - 1 - maxOf T)).filter (fun g => A ≤ g ∧ g ≤ B) = Finset.Icc A B := by
      ext g; simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨hA1.trans h.1, h.2.trans hB_le⟩, h⟩⟩
    rw [← hflt, add_comm]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hbox := hstep_box (maxOf T) hmax_le
  linarith

private lemma single_box_card_le_prefWeight {k m A B : ℕ} (hm : 256 ≤ m) (_hkm : m ^ 5 ≤ k)
    (hk : 0 < k) :
    (((subsetsZero k m hk).filter (fun S =>
      m / 4 ≤ (S.filter (fun x : Fin k => 0 < x.val ∧ x.val ≤ k / 2)).card ∧
      ¬ hasGapIn S A B)).card : ℝ) ≤ prefWeight k m A B (m / 4) := by
  set L := m / 4
  let bad := (subsetsZero k m hk).filter (fun S =>
    L ≤ (S.filter (fun x : Fin k => 0 < x.val ∧ x.val ≤ k / 2)).card ∧ ¬ hasGapIn S A B)
  let firstL : Finset (Fin k) → Finset ℕ := fun S =>
    if hS : S.card = m then
      (Finset.univ : Finset (Fin L)).image (fun i =>
        ((S.orderEmbOfFin hS) ⟨i.val + 1, by omega⟩).val)
    else ∅
  have hmaps : ∀ S ∈ bad, firstL S ∈ GoodPref k A B L := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSz, hcnt, hnogap⟩
    rcases Finset.mem_filter.mp hSz with ⟨hSk, h0S⟩
    have hScard : S.card = m := (Finset.mem_filter.mp hSk).2
    set s := S.orderEmbOfFin hScard
    have hs0 : s ⟨0, by omega⟩ = ⟨0, hk⟩ := by
      have hmem := Finset.range_orderEmbOfFin S hScard
      rw [← Finset.mem_coe, ← hmem] at h0S
      rcases h0S with ⟨i, hi⟩
      have hle : (s ⟨0, by omega⟩).val ≤ (s i).val := s.monotone (Nat.zero_le _)
      rw [hi] at hle; exact Fin.ext (by dsimp at hle ⊢; omega)
    have hinj_emb : Function.Injective (fun i : Fin L => (s ⟨i.val + 1, by omega⟩).val) :=
      fun a b hab => Fin.ext (by
        have := s.injective (Fin.ext hab)
        have hval := congrArg Fin.val this; dsimp at hval; omega)
    have hTcard : (firstL S).card = L := by
      simp only [firstL, hScard, ↓reduceDIte]
      rw [Finset.card_image_of_injective _ hinj_emb, Finset.card_univ, Fintype.card_fin]
    have hT_emb : ∀ i : Fin L, ((firstL S).orderEmbOfFin hTcard) i =
        (s ⟨i.val + 1, by omega⟩).val := by
      let e : Fin L ↪o ℕ := OrderEmbedding.ofStrictMono
        (fun i : Fin L => (s ⟨i.val + 1, by omega⟩).val)
        (fun a b hab => s.strictMono (show (⟨a.val + 1, by omega⟩ : Fin m) < ⟨b.val + 1, by omega⟩ by
          change a.val + 1 < b.val + 1; exact Nat.add_lt_add_right hab 1))
      have hre : Set.range e = (firstL S : Set ℕ) := by
        ext y; simp only [Set.mem_range, Finset.mem_coe, firstL, hScard, ↓reduceDIte,
          Finset.mem_image, Finset.mem_univ, true_and]
        rfl
      exact orderEmb_eq_of_range_eq ((firstL S).orderEmbOfFin hTcard) e
        (by rw [Finset.range_orderEmbOfFin, hre])
    have hsub_half : firstL S ⊆ Finset.Icc 1 (k / 2) := by
      intro y hy
      simp only [firstL, hScard, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and] at hy
      rcases hy with ⟨i, rfl⟩
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · have hlt := s.strictMono (show (⟨0, by omega⟩ : Fin m) < ⟨i.val + 1, by omega⟩ by
          change 0 < i.val + 1; omega)
        rw [hs0] at hlt; exact hlt
      · by_contra hgt; push Not at hgt
        have hsub_lt : S.filter (fun x : Fin k => 0 < x.val ∧ x.val ≤ k / 2) ⊆
            (Finset.univ.filter (fun q : Fin m => 0 < q.val ∧ q.val < i.val + 1)).image s := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxS, hx0, hxhalf⟩
          have hmem := Finset.range_orderEmbOfFin S hScard
          rw [← Finset.mem_coe, ← hmem] at hxS
          rcases hxS with ⟨q, rfl⟩
          refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
          · by_contra hq0; have hqe : q = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
            change 0 < (s q).val at hx0
            rw [hqe, hs0] at hx0; exact lt_irrefl 0 hx0
          · by_contra hge; push Not at hge
            have hmono : (s ⟨i.val + 1, by omega⟩).val ≤ (s q).val := s.monotone hge
            change k / 2 < (s ⟨i.val + 1, by omega⟩).val at hgt
            change (s q).val ≤ k / 2 at hxhalf
            omega
        have hc1 := Finset.card_le_card hsub_lt
        have hc2 : ((Finset.univ.filter (fun q : Fin m => 0 < q.val ∧ q.val < i.val + 1)).image s).card ≤
            i.val := by
          refine Finset.card_image_le.trans ?_
          have hsub_r : (Finset.univ.filter (fun q : Fin m => 0 < q.val ∧ q.val < i.val + 1)).image
              Fin.val ⊆ Finset.Icc 1 i.val := fun v hv => by
            rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
            rcases (Finset.mem_filter.mp hq).2 with ⟨h1, h2⟩
            exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
          have hci := Finset.card_le_card hsub_r
          rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Icc] at hci
          omega
        have := i.isLt; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub_half, hTcard⟩, ⟨hTcard, ?_⟩⟩
    intro i
    dsimp only
    rw [hT_emb i]
    have hgap_i : bigGapInt S hScard ⟨i.val + 1, by omega⟩ =
        (s ⟨i.val + 1, by omega⟩).val -
        (if hi : 0 < i.val then ((firstL S).orderEmbOfFin hTcard) ⟨i.val - 1, by omega⟩ else 0) := by
      simp only [bigGapInt, s, show 0 < i.val + 1 by omega, ↓reduceDIte]
      split_ifs with hi
      · rw [hT_emb ⟨i.val - 1, by omega⟩]
        have hidx : (⟨i.val - 1 + 1, by omega⟩ : Fin m) = ⟨i.val, by omega⟩ :=
          Fin.ext (by simp; omega)
        have hidx2 : (⟨(i.val + 1) - 1, by omega⟩ : Fin m) = ⟨i.val, by omega⟩ :=
          Fin.ext (by simp)
        simp only [s, hidx, hidx2]
      · have h0eq : (⟨(i.val + 1) - 1, by omega⟩ : Fin m) = ⟨0, by omega⟩ :=
          Fin.ext (by simp; omega)
        simp only [s, h0eq, hs0]
    rw [← hgap_i]
    intro hAB_in
    exact hnogap ((hasGapIn_iff_exists_bigGapInt (by omega) S hScard A B).mpr
      ⟨⟨i.val + 1, by omega⟩, hAB_in⟩)
  have hfib : ∀ T ∈ GoodPref k A B L,
      (bad.filter (fun S => firstL S = T)).card ≤ (k - 1 - maxOf T).choose (m - 1 - L) := by
    intro T hT
    let remSet : Finset (Fin k) := Finset.univ.filter (fun x : Fin k => maxOf T < x.val)
    have hrem_card : remSet.card = k - 1 - maxOf T := by
      have hmax_le : maxOf T ≤ k / 2 := by
        have hsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1
        exact Finset.sup_le fun x hx => (Finset.mem_Icc.mp (hsub hx)).2
      have heq : remSet = (Finset.Icc (maxOf T + 1) (k - 1)).attach.image
          (fun x => ⟨x.1, by have := (Finset.mem_Icc.mp x.2).2; omega⟩) := by
        ext x; simp only [remSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_Icc]
        exact ⟨fun h => ⟨x.val, ⟨by omega, by have := x.isLt; omega⟩, rfl⟩,
               fun ⟨_, ⟨h1, _⟩, h3⟩ => by rw [← h3]; simp; omega⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Nat.card_Icc]; omega
    rw [← hrem_card, ← Finset.card_powersetCard]
    refine Finset.card_le_card_of_injOn (fun S => S ∩ remSet) ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSbad, hfl⟩
      rcases Finset.mem_filter.mp hSbad with ⟨hSz, _, _⟩
      rcases Finset.mem_filter.mp hSz with ⟨hSk, h0S⟩
      have hScard : S.card = m := (Finset.mem_filter.mp hSk).2
      set s := S.orderEmbOfFin hScard
      have hs0 : s ⟨0, by omega⟩ = ⟨0, hk⟩ := by
        have hmem := Finset.range_orderEmbOfFin S hScard
        rw [← Finset.mem_coe, ← hmem] at h0S
        rcases h0S with ⟨i, hi⟩
        have hle : (s ⟨0, by omega⟩).val ≤ (s i).val := s.monotone (Nat.zero_le _)
        rw [hi] at hle; exact Fin.ext (by dsimp at hle ⊢; omega)
      have hmax_eq : maxOf T = (s ⟨L, by omega⟩).val := by
        rw [← hfl]; simp only [firstL, hScard, ↓reduceDIte, maxOf]
        apply le_antisymm
        · refine Finset.sup_le fun y hy => ?_
          rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
          exact s.monotone (show (⟨i.val + 1, by omega⟩ : Fin m) ≤ ⟨L, by omega⟩ by
            change i.val + 1 ≤ L; exact i.isLt)
        · have hm_mem : (s ⟨L, by omega⟩).val ∈
              (Finset.univ : Finset (Fin L)).image
                (fun i => (s ⟨i.val + 1, by omega⟩).val) :=
            Finset.mem_image.mpr ⟨⟨L - 1, by omega⟩, Finset.mem_univ _, by
              congr 2; ext; simp; omega⟩
          exact Finset.le_sup (f := id) hm_mem
      have hrem_eq : S ∩ remSet =
          (Finset.univ.filter (fun q : Fin m => L < q.val)).image s := by
        ext x; simp only [Finset.mem_inter, remSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, hmax_eq]
        have hmem := Finset.range_orderEmbOfFin S hScard
        constructor
        · rintro ⟨hxS, hgt⟩
          rw [← Finset.mem_coe, ← hmem] at hxS
          rcases hxS with ⟨q, rfl⟩
          refine ⟨q, ?_, rfl⟩
          by_contra hle; push Not at hle
          have : (s q).val ≤ (s ⟨L, by omega⟩).val := s.monotone hle
          change (s ⟨L, by omega⟩).val < (s q).val at hgt
          omega
        · rintro ⟨q, hgt, rfl⟩
          exact ⟨by rw [← Finset.mem_coe, ← hmem]; exact ⟨q, rfl⟩,
            s.strictMono (show (⟨L, by omega⟩ : Fin m) < q from hgt)⟩
      refine Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, ?_⟩
      dsimp only
      rw [hrem_eq, Finset.card_image_of_injective _ s.injective]
      have heq_f : (Finset.univ.filter (fun q : Fin m => L < q.val)).image Fin.val =
          Finset.Icc (L + 1) (m - 1) := by
        ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Icc]
        exact ⟨fun ⟨q, h1, h2⟩ => h2 ▸ ⟨by omega, by have := q.isLt; omega⟩,
               fun ⟨h1, h2⟩ => ⟨⟨v, by omega⟩, by dsimp; omega, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, heq_f, Nat.card_Icc]; omega
    · intro S₁ hS₁ S₂ hS₂ heq
      rcases Finset.mem_filter.mp hS₁ with ⟨hS1bad, hfl1⟩
      rcases Finset.mem_filter.mp hS₂ with ⟨hS2bad, hfl2⟩
      have h01 := (Finset.mem_filter.mp (Finset.mem_filter.mp hS1bad).1).2
      have h02 := (Finset.mem_filter.mp (Finset.mem_filter.mp hS2bad).1).2
      have hSc1 : S₁.card = m := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS1bad).1).1).2
      have hSc2 : S₂.card = m := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS2bad).1).1).2
      have hvals : ∀ S (hSc : S.card = m), (⟨0, hk⟩ : Fin k) ∈ S → firstL S = T →
          ∀ x : Fin k, x.val ≤ maxOf T → (x ∈ S ↔ x = ⟨0, hk⟩ ∨ x.val ∈ T) := by
        intro S hSc h0S hfl x hxle
        set s := S.orderEmbOfFin hSc
        have hs0 : s ⟨0, by omega⟩ = ⟨0, hk⟩ := by
          have hmem := Finset.range_orderEmbOfFin S hSc
          rw [← Finset.mem_coe, ← hmem] at h0S
          rcases h0S with ⟨i, hi⟩
          have hle : (s ⟨0, by omega⟩).val ≤ (s i).val := s.monotone (Nat.zero_le _)
          rw [hi] at hle; exact Fin.ext (by dsimp at hle ⊢; omega)
        have hmax_eq : maxOf T = (s ⟨L, by omega⟩).val := by
          rw [← hfl]; simp only [firstL, hSc, ↓reduceDIte, maxOf]
          apply le_antisymm
          · refine Finset.sup_le fun y hy => ?_
            rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
            exact s.monotone (show (⟨i.val + 1, by omega⟩ : Fin m) ≤ ⟨L, by omega⟩ by
              change i.val + 1 ≤ L; exact i.isLt)
          · exact Finset.le_sup (f := id) (Finset.mem_image.mpr
              ⟨⟨L - 1, by omega⟩, Finset.mem_univ _, by congr 2; ext; simp; omega⟩)
        constructor
        · intro hxS
          have hmem := Finset.range_orderEmbOfFin S hSc
          rw [← Finset.mem_coe, ← hmem] at hxS
          rcases hxS with ⟨q, rfl⟩
          rcases Nat.eq_zero_or_pos q.val with hq0 | hqpos
          · left; rw [show q = ⟨0, by omega⟩ from Fin.ext hq0, hs0]
          · right; rw [← hfl]; simp only [firstL, hSc, ↓reduceDIte, Finset.mem_image,
              Finset.mem_univ, true_and]
            have hqle : q.val ≤ L := by
              by_contra hgt; push Not at hgt
              have := s.strictMono (show (⟨L, by omega⟩ : Fin m) < q from hgt)
              rw [hmax_eq] at hxle; exact not_lt_of_ge hxle this
            exact ⟨⟨q.val - 1, by omega⟩, by congr 2; ext; simp; omega⟩
        · rintro (rfl | hxT)
          · exact h0S
          · rw [← hfl] at hxT
            simp only [firstL, hSc, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and] at hxT
            rcases hxT with ⟨i, hi⟩
            have hx_eq : x = s ⟨i.val + 1, by omega⟩ := Fin.ext hi.symm
            rw [hx_eq]; have hmem := Finset.range_orderEmbOfFin S hSc
            rw [← Finset.mem_coe, ← hmem]; simp [s]
      ext x
      by_cases hx : x.val ≤ maxOf T
      · rw [hvals S₁ hSc1 h01 hfl1 x hx, hvals S₂ hSc2 h02 hfl2 x hx]
      · have hxrem : x ∈ remSet := by simp [remSet]; omega
        have := Finset.ext_iff.mp heq x; simpa [hxrem] using this
  have hcard_nat : bad.card ≤ ∑ T ∈ GoodPref k A B L, (k - 1 - maxOf T).choose (m - 1 - L) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    exact Finset.sum_le_sum hfib
  calc (bad.card : ℝ) ≤ ((∑ T ∈ GoodPref k A B L, (k - 1 - maxOf T).choose (m - 1 - L) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hcard_nat
    _ = prefWeight k m A B L := by unfold prefWeight; push_cast; rfl

private lemma single_box_miss_prob_le {k m A B : ℕ} (hm : 256 ≤ m) (hkm : m ^ 5 ≤ k)
    (hA1 : 1 ≤ A) (hAB : A ≤ B) (hB : (B : ℝ) ≤ R_cut m * (k : ℝ) / (m : ℝ))
    (hwidth : (1 / 4 : ℝ) * (m : ℝ) ^ (-(5 / 8 : ℝ)) * ((k : ℝ) / (m : ℝ)) ≤
      ((B - A + 1 : ℕ) : ℝ)) :
    let hk : 0 < k := by
      have : 1 ≤ m ^ 5 := Nat.one_le_pow 5 m (by omega); omega
    (((subsetsZero k m hk).filter (fun S =>
      m / 4 ≤ (S.filter (fun x : Fin k => 0 < x.val ∧ x.val ≤ k / 2)).card ∧
      ¬ hasGapIn S A B)).card : ℝ) / ((k - 1).choose (m - 1) : ℝ) ≤
      Real.exp (-(1 / 64 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) := by
  intro hk
  set L := m / 4
  set p : ℝ := (1 / 8 : ℝ) * (m : ℝ) ^ (-(3 / 4 : ℝ))
  have hm_r : (256 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hkm_r : (m : ℝ) ^ 5 ≤ (k : ℝ) := by exact_mod_cast hkm
  have hR_bds := R_cut_bounds hm
  have h3R_le : 3 * R_cut m / (m : ℝ) ≤ 1 / 2 := by
    have hlog : Real.log (m : ℝ) ≤ (m : ℝ) := by linarith [Real.log_le_sub_one_of_pos hmpos]
    unfold R_cut; rw [div_le_iff₀ hmpos]; linarith
  have hB4 : 4 * B ≤ k := by
    have hRm : R_cut m / (m : ℝ) ≤ 1 / 4 := by
      have : 3 * R_cut m / (m : ℝ) = 3 * (R_cut m / (m : ℝ)) := by ring
      linarith [h3R_le]
    have hB' : (B : ℝ) ≤ (R_cut m / (m : ℝ)) * (k : ℝ) := by
      have : R_cut m * (k : ℝ) / (m : ℝ) = R_cut m / (m : ℝ) * (k : ℝ) := by ring
      linarith
    have hBk : (B : ℝ) ≤ (k : ℝ) / 4 := by
      calc (B : ℝ) ≤ (R_cut m / (m : ℝ)) * (k : ℝ) := hB'
        _ ≤ (1 / 4 : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_right hRm (by positivity)
        _ = (k : ℝ) / 4 := by ring
    exact_mod_cast (show (4 * B : ℝ) ≤ (k : ℝ) by linarith)
  have hstep_box : ∀ (s j : ℕ), s ≤ k / 2 → j < L →
      p * ((k - 1 - s).choose (m - 1 - j) : ℝ) ≤
        ∑ g ∈ Finset.Icc A B, ((k - 1 - s - g).choose (m - 2 - j) : ℝ) := by
    intro s j hs hj
    set N := k - 1 - s
    set r := m - 1 - j
    have hm_le_k : 16 * m ≤ k := by
      have : 16 * m ≤ m ^ 5 := by
        calc 16 * m ≤ 256 * m := Nat.mul_le_mul_right m (by norm_num)
          _ ≤ m * m := Nat.mul_le_mul_right m hm
          _ = m ^ 2 := by ring
          _ ≤ m ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have hN_ge : (k : ℝ) / 3 ≤ ((N - r : ℕ) : ℝ) := by
      have : k ≤ 3 * (N - r) := by omega
      have : (k : ℝ) ≤ 3 * ((N - r : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hN_le : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
    have hr_ge : (m : ℝ) / 2 ≤ (r : ℝ) := by
      have : m ≤ 2 * r := by omega
      have : (m : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast this
      linarith
    have hB_lt : B + r ≤ N := by omega
    have hterm_g : ∀ g ∈ Finset.Icc A B,
        ((m : ℝ) / (2 * (k : ℝ))) * (m : ℝ) ^ (-(1 / 8 : ℝ)) * (N.choose r : ℝ) ≤
          ((N - g).choose (r - 1) : ℝ) := by
      intro g hg
      rcases Finset.mem_Icc.mp hg with ⟨hgA, hgB⟩
      have hcr := choose_ratio_lower (N := N) (r := r) (g := g) (by omega) (by omega) (by omega)
      have hrat : (m : ℝ) / (2 * (k : ℝ)) ≤ (r : ℝ) / (N : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr (by omega))]
        nlinarith
      have hgx : (g : ℝ) / ((N - r : ℕ) : ℝ) ≤ 3 * R_cut m / (m : ℝ) := by
        have hg_le : (g : ℝ) ≤ R_cut m * (k : ℝ) / (m : ℝ) := (Nat.cast_le.mpr hgB).trans hB
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) hmpos]
        have h1 : (g : ℝ) * (m : ℝ) ≤ R_cut m * (k : ℝ) := (le_div_iff₀ hmpos).mp hg_le
        have h2 : R_cut m * (k : ℝ) ≤ 3 * R_cut m * ((N - r : ℕ) : ℝ) := by
          have : 0 ≤ R_cut m := by linarith [hR_bds.1]
          nlinarith
        linarith
      have hexp_step : (m : ℝ) ^ (-(1 / 8 : ℝ)) ≤
          (1 - (g : ℝ) / ((N - r : ℕ) : ℝ)) ^ (r - 1) := by
        have h1 := one_sub_ge_exp_neg_two_mul (by positivity) (hgx.trans h3R_le)
        have h2 : Real.exp (-6 * R_cut m) ≤ Real.exp (-2 * (3 * R_cut m / (m : ℝ))) ^ (r - 1) := by
          rw [← Real.exp_nat_mul]
          apply Real.exp_le_exp.mpr
          have hrle : ((r - 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
          have hRnn : 0 ≤ R_cut m := by linarith [hR_bds.1]
          have hmul : ((r - 1 : ℕ) : ℝ) * (3 * R_cut m / (m : ℝ)) ≤ 3 * R_cut m := by
            rw [mul_div_assoc', div_le_iff₀ hmpos]
            nlinarith
          linarith
        have h3 : Real.exp (-6 * R_cut m) = (m : ℝ) ^ (-(1 / 8 : ℝ)) := by
          rw [Real.rpow_def_of_pos hmpos]
          congr 1; unfold R_cut; ring
        have h4 : Real.exp (-2 * (3 * R_cut m / (m : ℝ))) ≤
            1 - (g : ℝ) / ((N - r : ℕ) : ℝ) := by
          have ha : Real.exp (-2 * (3 * R_cut m / (m : ℝ))) ≤
              Real.exp (-2 * ((g : ℝ) / ((N - r : ℕ) : ℝ))) :=
            Real.exp_le_exp.mpr (by linarith)
          exact ha.trans h1
        rw [← h3]
        exact h2.trans (pow_le_pow_left₀ (Real.exp_nonneg _) h4 (r - 1))
      have hprod : ((m : ℝ) / (2 * (k : ℝ))) * (m : ℝ) ^ (-(1 / 8 : ℝ)) ≤
          ((r : ℝ) / (N : ℝ)) * (1 - (g : ℝ) / ((N - r : ℕ) : ℝ)) ^ (r - 1) :=
        mul_le_mul hrat hexp_step (Real.rpow_nonneg (le_of_lt hmpos) _) (by positivity)
      exact (mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg _)).trans hcr
    have hsum_ge : ((B - A + 1 : ℕ) : ℝ) * (((m : ℝ) / (2 * (k : ℝ))) *
        (m : ℝ) ^ (-(1 / 8 : ℝ)) * (N.choose r : ℝ)) ≤
        ∑ g ∈ Finset.Icc A B, ((N - g).choose (r - 1) : ℝ) := by
      have hcard : (Finset.Icc A B).card = B - A + 1 := by rw [Nat.card_Icc]; omega
      calc ((B - A + 1 : ℕ) : ℝ) * (((m : ℝ) / (2 * (k : ℝ))) *
              (m : ℝ) ^ (-(1 / 8 : ℝ)) * (N.choose r : ℝ))
          = ∑ _g ∈ Finset.Icc A B, (((m : ℝ) / (2 * (k : ℝ))) *
              (m : ℝ) ^ (-(1 / 8 : ℝ)) * (N.choose r : ℝ)) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ g ∈ Finset.Icc A B, ((N - g).choose (r - 1) : ℝ) := Finset.sum_le_sum hterm_g
    have hcoef : p ≤ ((B - A + 1 : ℕ) : ℝ) * (((m : ℝ) / (2 * (k : ℝ))) *
        (m : ℝ) ^ (-(1 / 8 : ℝ))) := by
      have hpow : (m : ℝ) ^ (-(5 / 8 : ℝ)) * (m : ℝ) ^ (-(1 / 8 : ℝ)) =
          (m : ℝ) ^ (-(3 / 4 : ℝ)) := by
        rw [← Real.rpow_add hmpos]; congr 1; norm_num
      calc p = ((1 / 4 : ℝ) * (m : ℝ) ^ (-(5 / 8 : ℝ)) * ((k : ℝ) / (m : ℝ))) *
            (((m : ℝ) / (2 * (k : ℝ))) * (m : ℝ) ^ (-(1 / 8 : ℝ))) := by
            dsimp [p]; rw [← hpow]; field_simp [ne_of_gt hmpos, ne_of_gt hkpos]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hwidth (by positivity)
    have hsub_eq : r - 1 = m - 2 - j := by omega
    rw [← hsub_eq]
    calc p * (N.choose r : ℝ)
        ≤ (((B - A + 1 : ℕ) : ℝ) * (((m : ℝ) / (2 * (k : ℝ))) * (m : ℝ) ^ (-(1 / 8 : ℝ)))) *
            (N.choose r : ℝ) := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
      _ = ((B - A + 1 : ℕ) : ℝ) * (((m : ℝ) / (2 * (k : ℝ))) *
            (m : ℝ) ^ (-(1 / 8 : ℝ)) * (N.choose r : ℝ)) := by ring
      _ ≤ _ := hsum_ge
  have hWL_le : prefWeight k m A B L ≤ (1 - p) ^ L * ((k - 1).choose (m - 1) : ℝ) := by
    have hind : ∀ j : ℕ, j ≤ L → prefWeight k m A B j ≤ (1 - p) ^ j * prefWeight k m A B 0 := by
      intro j; induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hp_le1 : 0 ≤ 1 - p := by
          have : (m : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
          dsimp [p]; linarith
        have hstep := prefWeight_step hm hkm hA1 hB4 (by omega) (fun s hs => hstep_box s j hs (by omega))
        calc prefWeight k m A B (j + 1) ≤ (1 - p) * prefWeight k m A B j := hstep
          _ ≤ (1 - p) * ((1 - p) ^ j * prefWeight k m A B 0) :=
              mul_le_mul_of_nonneg_left (ih (by omega)) hp_le1
          _ = (1 - p) ^ (j + 1) * prefWeight k m A B 0 := by rw [pow_succ']; ring
    rw [← prefWeight_zero (k := k) (m := m) (A := A) (B := B)]; exact hind L le_rfl
  have hcard_le_WL := single_box_card_le_prefWeight (A := A) (B := B) hm hkm hk
  have hc_pos : (0 : ℝ) < ((k - 1).choose (m - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by
      have : m ≤ m ^ 5 := le_self_pow₀ (by omega) (by norm_num)
      omega))
  rw [div_le_iff₀ hc_pos]
  have h1mp : (1 - p) ^ L ≤ Real.exp (-(1 / 64 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) := by
    have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    have h1nn : 0 ≤ 1 - p := by
      have : (m : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      dsimp [p]; linarith
    calc (1 - p) ^ L ≤ (Real.exp (-p)) ^ L := pow_le_pow_left₀ h1nn h1 L
      _ = Real.exp ((L : ℝ) * (-p)) := (Real.exp_nat_mul (-p) L).symm
      _ ≤ Real.exp (-(1 / 64 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hL_ge : (m : ℝ) / 8 ≤ (L : ℝ) := by
            have : m ≤ 8 * L := by omega
            have : (m : ℝ) ≤ 8 * (L : ℝ) := by exact_mod_cast this
            linarith
          have hpow : (m : ℝ) * (m : ℝ) ^ (-(3 / 4 : ℝ)) = (m : ℝ) ^ (1 / 4 : ℝ) := by
            conv_lhs => arg 1; rw [← Real.rpow_one (m : ℝ)]
            rw [← Real.rpow_add hmpos]; congr 1; norm_num
          have hmul : (1 / 64 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) ≤ (L : ℝ) * p := by
            calc (1 / 64 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)
                = ((m : ℝ) / 8) * ((1 / 8 : ℝ) * (m : ℝ) ^ (-(3 / 4 : ℝ))) := by
                  rw [← hpow]; ring
              _ ≤ (L : ℝ) * p := mul_le_mul_of_nonneg_right hL_ge (by positivity)
          linarith
  exact hcard_le_WL.trans (hWL_le.trans (mul_le_mul_of_nonneg_right h1mp (le_of_lt hc_pos)))

/-! ## Section 5: Combined Box Coverage Probability Bound -/

theorem prob_not_allBoxesHit_le :
    ∃ C_gap : ℝ, 0 < C_gap ∧
      ∀ (k m : ℕ), 256 ≤ m → m ^ 5 ≤ k →
        (((subsetsK k m).filter (fun S : Finset (Fin k) =>
          ∃ hS : S.card = m, ¬ AllBoxesHit k m S hS)).card : ℝ) / (k.choose m : ℝ) ≤
          C_gap / (m : ℝ) ^ 4 := by
  let C₁ : ℝ := 120 * 64 ^ 5
  let C₂ : ℝ := 2 * (Nat.factorial 20 : ℝ) * 64 ^ 20
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro k m hm hkm
  have hm_r : (256 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hkpos_n : 0 < k := by
    have : 1 ≤ m ^ 5 := Nat.one_le_pow 5 m (by omega); omega
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos_n
  have hkm_r : (m : ℝ) ^ 5 ≤ (k : ℝ) := by exact_mod_cast hkm
  have hmk : m ≤ k := le_trans (le_self_pow₀ (by omega) (by norm_num)) hkm
  have hR_bds := R_cut_bounds hm
  -- Bounds on N_box m and δ_box m
  have hN_ge1 : 1 ≤ N_box m := by
    unfold N_box; exact_mod_cast hR_bds.2.2.trans (Nat.le_ceil _)
  have hN_le : (N_box m : ℝ) ≤ 2 * (m : ℝ) := by
    unfold N_box
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ R_cut m * (m : ℝ) ^ (5 / 8 : ℝ) by linarith [hR_bds.2.2])
    have hprod : R_cut m * (m : ℝ) ^ (5 / 8 : ℝ) ≤ (m : ℝ) := by
      calc R_cut m * (m : ℝ) ^ (5 / 8 : ℝ)
          ≤ (m : ℝ) ^ (3 / 8 : ℝ) * (m : ℝ) ^ (5 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_right hR_bds.2.1 (by positivity)
        _ = (m : ℝ) ^ (1 : ℝ) := by rw [← Real.rpow_add hmpos]; norm_num
        _ = (m : ℝ) := Real.rpow_one _
    linarith
  have hδ_ge : (1 / 2 : ℝ) * (m : ℝ) ^ (-(5 / 8 : ℝ)) ≤ δ_box m := by
    unfold δ_box N_box
    have hNpos : (0 : ℝ) < (Nat.ceil (R_cut m * (m : ℝ) ^ (5 / 8 : ℝ)) : ℝ) :=
      Nat.cast_pos.mpr hN_ge1
    have hceil_le : (Nat.ceil (R_cut m * (m : ℝ) ^ (5 / 8 : ℝ)) : ℝ) ≤
        2 * (R_cut m * (m : ℝ) ^ (5 / 8 : ℝ)) := by
      linarith [Nat.ceil_lt_add_one (show 0 ≤ R_cut m * (m : ℝ) ^ (5 / 8 : ℝ) by linarith [hR_bds.2.2]),
        hR_bds.2.2]
    rw [le_div_iff₀ hNpos]
    have hpow : (m : ℝ) ^ (-(5 / 8 : ℝ)) * (m : ℝ) ^ (5 / 8 : ℝ) = 1 := by
      rw [← Real.rpow_add hmpos]; norm_num
    calc (1 / 2 : ℝ) * (m : ℝ) ^ (-(5 / 8 : ℝ)) *
          (Nat.ceil (R_cut m * (m : ℝ) ^ (5 / 8 : ℝ)) : ℝ)
        ≤ (1 / 2 : ℝ) * (m : ℝ) ^ (-(5 / 8 : ℝ)) * (2 * (R_cut m * (m : ℝ) ^ (5 / 8 : ℝ))) :=
          mul_le_mul_of_nonneg_left hceil_le (by positivity)
      _ = R_cut m * ((m : ℝ) ^ (-(5 / 8 : ℝ)) * (m : ℝ) ^ (5 / 8 : ℝ)) := by ring
      _ = R_cut m := by rw [hpow, mul_one]
  -- Define integer interval [A r, B r] inside box r
  let A_of (r : Fin (N_box m)) : ℕ := max 1 (Nat.ceil ((r.val : ℝ) * δ_box m * (k : ℝ) / (m : ℝ)))
  let B_of (r : Fin (N_box m)) : ℕ := Nat.floor (((r.val + 1 : ℕ) : ℝ) * δ_box m * (k : ℝ) / (m : ℝ))
  have hbox_ok : ∀ r : Fin (N_box m),
      1 ≤ A_of r ∧ A_of r ≤ B_of r ∧ (B_of r : ℝ) ≤ R_cut m * (k : ℝ) / (m : ℝ) ∧
      (1 / 4 : ℝ) * (m : ℝ) ^ (-(5 / 8 : ℝ)) * ((k : ℝ) / (m : ℝ)) ≤
        ((B_of r - A_of r + 1 : ℕ) : ℝ) := by
    intro r
    have hδnn : 0 ≤ δ_box m := by unfold δ_box; exact div_nonneg (by linarith [hR_bds.1]) (Nat.cast_nonneg _)
    have hNpos : (0 : ℝ) < (N_box m : ℝ) := Nat.cast_pos.mpr hN_ge1
    have hB_le : (B_of r : ℝ) ≤ R_cut m * (k : ℝ) / (m : ℝ) := by
      have h1 : (B_of r : ℝ) ≤ ((r.val + 1 : ℕ) : ℝ) * δ_box m * (k : ℝ) / (m : ℝ) :=
        Nat.floor_le (by positivity)
      have h2 : ((r.val + 1 : ℕ) : ℝ) * δ_box m ≤ R_cut m := by
        unfold δ_box; rw [mul_div_assoc', div_le_iff₀ hNpos]
        have hrle : ((r.val + 1 : ℕ) : ℝ) ≤ (N_box m : ℝ) := Nat.cast_le.mpr r.isLt
        rw [mul_comm (R_cut m)]
        exact mul_le_mul_of_nonneg_right hrle (by linarith [hR_bds.1])
      exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity))
        (le_of_lt hmpos))
    have hdiff_ge : (1 / 2 : ℝ) * (m : ℝ) ^ (-(5 / 8 : ℝ)) * ((k : ℝ) / (m : ℝ)) ≥ 4 := by
      have h1 : (m : ℝ) ^ (4 : ℝ) ≤ (k : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hmpos, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
        calc (m : ℝ) ^ 4 * (m : ℝ) = (m : ℝ) ^ 5 := by ring
          _ ≤ (k : ℝ) := hkm_r
      have h2 : (m : ℝ) ^ (27 / 8 : ℝ) ≤ (m : ℝ) ^ (-(5 / 8 : ℝ)) * ((k : ℝ) / (m : ℝ)) := by
        calc (m : ℝ) ^ (27 / 8 : ℝ) = (m : ℝ) ^ (-(5 / 8 : ℝ)) * (m : ℝ) ^ (4 : ℝ) := by
              rw [← Real.rpow_add hmpos]; congr 1; norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (8 : ℝ) ≤ (m : ℝ) ^ (27 / 8 : ℝ) := by
        have h1le : (1 : ℝ) ≤ (m : ℝ) := by linarith
        calc (8 : ℝ) ≤ (m : ℝ) := by linarith
          _ = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (m : ℝ) ^ (27 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1le (by norm_num)
      linarith
    have hBA_real : (1 / 4 : ℝ) * (m : ℝ) ^ (-(5 / 8 : ℝ)) * ((k : ℝ) / (m : ℝ)) ≤
        (B_of r : ℝ) - (A_of r : ℝ) + 1 := by
      have hA_le : (A_of r : ℝ) ≤ (r.val : ℝ) * δ_box m * (k : ℝ) / (m : ℝ) + 1 := by
        dsimp [A_of]; rw [Nat.cast_max, Nat.cast_one]
        apply max_le (by linarith [show 0 ≤ (r.val : ℝ) * δ_box m * (k : ℝ) / (m : ℝ) by positivity])
        linarith [Nat.ceil_lt_add_one (show 0 ≤ (r.val : ℝ) * δ_box m * (k : ℝ) / (m : ℝ) by positivity)]
      have hB_gt : ((r.val + 1 : ℕ) : ℝ) * δ_box m * (k : ℝ) / (m : ℝ) - 1 < (B_of r : ℝ) := by
        linarith [Nat.lt_floor_add_one (((r.val + 1 : ℕ) : ℝ) * δ_box m * (k : ℝ) / (m : ℝ))]
      have hstep : ((r.val + 1 : ℕ) : ℝ) * δ_box m * (k : ℝ) / (m : ℝ) -
          (r.val : ℝ) * δ_box m * (k : ℝ) / (m : ℝ) = δ_box m * ((k : ℝ) / (m : ℝ)) := by
        push_cast; field_simp [ne_of_gt hmpos]; ring
      have hδkm : (1 / 2 : ℝ) * (m : ℝ) ^ (-(5 / 8 : ℝ)) * ((k : ℝ) / (m : ℝ)) ≤
          δ_box m * ((k : ℝ) / (m : ℝ)) :=
        mul_le_mul_of_nonneg_right hδ_ge (by positivity)
      linarith
    have hAB : A_of r ≤ B_of r := by
      have : (A_of r : ℝ) ≤ (B_of r : ℝ) := by linarith
      exact_mod_cast this
    have hwidth : (1 / 4 : ℝ) * (m : ℝ) ^ (-(5 / 8 : ℝ)) * ((k : ℝ) / (m : ℝ)) ≤
        ((B_of r - A_of r + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hAB, Nat.cast_one]; exact hBA_real
    exact ⟨le_max_left _ _, hAB, hB_le, hwidth⟩
  -- Use rotation invariance on the event `∃ r, ¬ hasGapIn S (A_of r) (B_of r)`
  let BadEv (S : Finset (Fin k)) : Prop := ∃ r : Fin (N_box m), ¬ hasGapIn S (A_of r) (B_of r)
  have hBad_imp : ∀ S ∈ subsetsK k m, (∃ hS : S.card = m, ¬ AllBoxesHit k m S hS) → BadEv S := by
    intro S _ ⟨hS, hnot⟩
    unfold AllBoxesHit at hnot; push Not at hnot
    rcases hnot with ⟨r, hr⟩
    refine ⟨r, fun hgap => ?_⟩
    obtain ⟨q, hqA, hqB⟩ := (hasGapIn_iff_exists_bigGapInt (by omega) S hS (A_of r) (B_of r)).mp hgap
    have hq_lo : (r.val : ℝ) * δ_box m ≤ bVec S hS q := by
      unfold bVec
      have h1 : (r.val : ℝ) * δ_box m * (k : ℝ) / (m : ℝ) ≤ (bigGapInt S hS q : ℝ) :=
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))).trans (Nat.cast_le.mpr hqA)
      rw [le_div_iff₀ hkpos]
      have h2 := (div_le_iff₀ hmpos).mp h1
      linarith
    have hq_hi : bVec S hS q ≤ ((r.val + 1 : ℕ) : ℝ) * δ_box m := by
      unfold bVec
      have h1 : (bigGapInt S hS q : ℝ) ≤ ((r.val + 1 : ℕ) : ℝ) * δ_box m * (k : ℝ) / (m : ℝ) :=
        (Nat.cast_le.mpr hqB).trans (Nat.floor_le (by
          have : 0 ≤ δ_box m := div_nonneg (by linarith [hR_bds.1]) (Nat.cast_nonneg _)
          positivity))
      rw [div_le_iff₀ hkpos]
      have h2 := (le_div_iff₀ hmpos).mp h1
      linarith
    exact not_le_of_gt (hr q hq_lo) hq_hi
  have hrot : (((subsetsK k m).filter BadEv).card : ℝ) / (k.choose m : ℝ) =
      (((subsetsZero k m hkpos_n).filter BadEv).card : ℝ) / ((k - 1).choose (m - 1) : ℝ) :=
    prob_rotation_inv hkpos_n (by omega) hmk BadEv (fun S d => by
      simp only [BadEv, hasGapIn_shift hkpos_n])
  -- Union bound on subsetsZero: {few in first half} ∪ ⋃_r {many in first half ∧ ¬ hasGapIn S (A_of r) (B_of r)}
  have hunion : ((subsetsZero k m hkpos_n).filter BadEv).card ≤
      ((subsetsZero k m hkpos_n).filter (fun S =>
        (S.filter (fun x : Fin k => 0 < x.val ∧ x.val ≤ k / 2)).card < m / 4)).card +
      ∑ r : Fin (N_box m), ((subsetsZero k m hkpos_n).filter (fun S =>
        m / 4 ≤ (S.filter (fun x : Fin k => 0 < x.val ∧ x.val ≤ k / 2)).card ∧
        ¬ hasGapIn S (A_of r) (B_of r))).card := by
    have hsub : (subsetsZero k m hkpos_n).filter BadEv ⊆
        (subsetsZero k m hkpos_n).filter (fun S =>
          (S.filter (fun x : Fin k => 0 < x.val ∧ x.val ≤ k / 2)).card < m / 4) ∪
        Finset.univ.biUnion (fun r : Fin (N_box m) =>
          (subsetsZero k m hkpos_n).filter (fun S =>
            m / 4 ≤ (S.filter (fun x : Fin k => 0 < x.val ∧ x.val ≤ k / 2)).card ∧
            ¬ hasGapIn S (A_of r) (B_of r))) := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSz, ⟨r, hr⟩⟩
      by_cases hlt : (S.filter (fun x : Fin k => 0 < x.val ∧ x.val ≤ k / 2)).card < m / 4
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hSz, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
          Finset.mem_filter.mpr ⟨hSz, Nat.le_of_not_lt hlt, hr⟩⟩)
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  -- Numerical decay bounds for the two terms
  have hterm1 : (m : ℝ) * (3 / 4 : ℝ) ^ (m / 3 - m / 4) ≤ C₁ / (m : ℝ) ^ 4 := by
    have h34 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    have hd : (m : ℝ) / 16 ≤ ((m / 3 - m / 4 : ℕ) : ℝ) := by
      have : m ≤ 16 * (m / 3 - m / 4) := by omega
      have : (m : ℝ) ≤ 16 * ((m / 3 - m / 4 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hexp_le : (3 / 4 : ℝ) ^ (m / 3 - m / 4) ≤ Real.exp (-((m : ℝ) / 64)) := by
      calc (3 / 4 : ℝ) ^ (m / 3 - m / 4)
          ≤ (Real.exp (-(1 / 4 : ℝ))) ^ (m / 3 - m / 4) :=
            pow_le_pow_left₀ (by norm_num) h34 _
        _ = Real.exp (((m / 3 - m / 4 : ℕ) : ℝ) * (-(1 / 4 : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (-((m : ℝ) / 64)) := Real.exp_le_exp.mpr (by linarith)
    have hpoly : Real.exp (-((m : ℝ) / 64)) ≤ C₁ / (m : ℝ) ^ 5 := by
      have h5 := Real.pow_div_factorial_le_exp ((m : ℝ) / 64) (by positivity) 5
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      have hfac : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
      rw [hfac] at h5
      have h5' := (div_le_iff₀ (by norm_num : (0 : ℝ) < 120)).mp h5
      dsimp [C₁]; rw [div_pow] at h5'
      have h64 : (0 : ℝ) < 64 ^ 5 := by positivity
      have := (div_le_iff₀ h64).mp (by linarith : (m : ℝ) ^ 5 / 64 ^ 5 ≤ 120 * Real.exp ((m : ℝ) / 64))
      linarith
    calc (m : ℝ) * (3 / 4 : ℝ) ^ (m / 3 - m / 4)
        ≤ (m : ℝ) * (C₁ / (m : ℝ) ^ 5) := mul_le_mul_of_nonneg_left (hexp_le.trans hpoly) (by positivity)
      _ = C₁ / (m : ℝ) ^ 4 := by field_simp [ne_of_gt hmpos]
  have hterm2 : (N_box m : ℝ) * Real.exp (-(1 / 64 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) ≤
      C₂ / (m : ℝ) ^ 4 := by
    have hxnn : 0 ≤ (1 / 64 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) := by positivity
    have h20 := Real.pow_div_factorial_le_exp ((1 / 64 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) hxnn 20
    have hpow20 : ((m : ℝ) ^ (1 / 4 : ℝ)) ^ 20 = (m : ℝ) ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hexp_le : Real.exp (-(1 / 64 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) ≤
        ((Nat.factorial 20 : ℝ) * 64 ^ 20) / (m : ℝ) ^ 5 := by
      rw [show -(1 / 64 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) = -((1 / 64 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) by ring,
        Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      rw [mul_pow, hpow20, one_div_pow] at h20
      have hfacpos : (0 : ℝ) < (Nat.factorial 20 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 20)
      have h1 := (div_le_iff₀ hfacpos).mp h20
      have h64 : (0 : ℝ) < (64 : ℝ) ^ 20 := by positivity
      have h2 : (m : ℝ) ^ 5 / (64 : ℝ) ^ 20 ≤ Real.exp ((1 / 64 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) *
          (Nat.factorial 20 : ℝ) := by linarith
      have h3 := (div_le_iff₀ h64).mp h2
      linarith
    calc (N_box m : ℝ) * Real.exp (-(1 / 64 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ))
        ≤ (2 * (m : ℝ)) * (((Nat.factorial 20 : ℝ) * 64 ^ 20) / (m : ℝ) ^ 5) :=
          mul_le_mul hN_le hexp_le (Real.exp_nonneg _) (by positivity)
      _ = C₂ / (m : ℝ) ^ 4 := by dsimp [C₂]; field_simp [ne_of_gt hmpos]
  -- Assemble final bound
  have hsub_bad : (subsetsK k m).filter (fun S => ∃ hS : S.card = m, ¬ AllBoxesHit k m S hS) ⊆
      (subsetsK k m).filter BadEv := fun S hS =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1,
      hBad_imp S (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hS).2⟩
  have hkm2 : 2 * m ≤ k := by
    have : 2 * m ≤ m ^ 5 := by
      calc 2 * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
        _ = m ^ 2 := by ring
        _ ≤ m ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  calc (((subsetsK k m).filter (fun S =>
          ∃ hS : S.card = m, ¬ AllBoxesHit k m S hS)).card : ℝ) / (k.choose m : ℝ)
      ≤ (((subsetsK k m).filter BadEv).card : ℝ) / (k.choose m : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub_bad)) (Nat.cast_nonneg _)
    _ = (((subsetsZero k m hkpos_n).filter BadEv).card : ℝ) / ((k - 1).choose (m - 1) : ℝ) := hrot
    _ ≤ (((subsetsZero k m hkpos_n).filter (fun S =>
          (S.filter (fun x : Fin k => 0 < x.val ∧ x.val ≤ k / 2)).card < m / 4)).card : ℝ) /
          ((k - 1).choose (m - 1) : ℝ) +
        ∑ r : Fin (N_box m), (((subsetsZero k m hkpos_n).filter (fun S =>
          m / 4 ≤ (S.filter (fun x : Fin k => 0 < x.val ∧ x.val ≤ k / 2)).card ∧
          ¬ hasGapIn S (A_of r) (B_of r))).card : ℝ) / ((k - 1).choose (m - 1) : ℝ) := by
        rw [← Finset.sum_div, ← add_div]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        exact_mod_cast hunion
    _ ≤ (m : ℝ) * (3 / 4 : ℝ) ^ (m / 3 - m / 4) +
        ∑ _r : Fin (N_box m), Real.exp (-(1 / 64 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) := by
        apply add_le_add (prob_few_in_first_half_le hm hkm2)
        refine Finset.sum_le_sum fun r _ => ?_
        obtain ⟨h1, h2, h3, h4⟩ := hbox_ok r
        exact single_box_miss_prob_le hm hkm h1 h2 h3 h4
    _ = (m : ℝ) * (3 / 4 : ℝ) ^ (m / 3 - m / 4) +
        (N_box m : ℝ) * Real.exp (-(1 / 64 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ C₁ / (m : ℝ) ^ 4 + C₂ / (m : ℝ) ^ 4 := add_le_add hterm1 hterm2
    _ = (C₁ + C₂) / (m : ℝ) ^ 4 := by ring

/-! ## Section 6: Deterministic Truncated Rank-Shift `ℓ_2` Bound -/

private lemma rank_shift_bounds {m M : ℕ} {a b : Fin m → ℝ} {R : ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (haR : ∀ i, a i ≤ R)
    (hdiff : (Finset.univ.filter (fun i : Fin m => a i ≠ b i)).card ≤ M) (i : Fin m) :
    (if h : M ≤ i.val then sortAsc b ⟨i.val - M, by omega⟩ else 0) ≤ sortAsc a i ∧
    sortAsc a i ≤ (if h : i.val + M < m then sortAsc b ⟨i.val + M, h⟩ else R) := by
  have hcard_gt : ∀ (v : Fin m → ℝ) (t : ℝ),
      (Finset.univ.filter (fun j : Fin m => t < sortAsc v j)).card =
      (Finset.univ.filter (fun j : Fin m => t < v j)).card := fun v t => by
    refine Finset.card_bij (fun j _ => Tuple.sort v j)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [sortAsc] using (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h => (Tuple.sort v).injective h)
      (fun y hy => ⟨(Tuple.sort v)⁻¹ y,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [sortAsc, Equiv.Perm.inv_def] using (Finset.mem_filter.mp hy).2⟩,
        by rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]⟩)
  have hcard_lt : ∀ (v : Fin m → ℝ) (t : ℝ),
      (Finset.univ.filter (fun j : Fin m => sortAsc v j < t)).card =
      (Finset.univ.filter (fun j : Fin m => v j < t)).card := fun v t => by
    refine Finset.card_bij (fun j _ => Tuple.sort v j)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [sortAsc] using (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h => (Tuple.sort v).injective h)
      (fun y hy => ⟨(Tuple.sort v)⁻¹ y,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [sortAsc, Equiv.Perm.inv_def] using (Finset.mem_filter.mp hy).2⟩,
        by rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]⟩)
  constructor
  · split_ifs with hM
    · by_contra hlt; push Not at hlt
      set t := sortAsc b ⟨i.val - M, by omega⟩
      have h1 : i.val + 1 ≤ (Finset.univ.filter (fun j : Fin m => a j < t)).card := by
        rw [← hcard_lt a t]
        have hsub : (Finset.range (i.val + 1)).attach.image
            (fun x => (⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin m)) ⊆
            Finset.univ.filter (fun j : Fin m => sortAsc a j < t) := by
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨x, _, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hle : (⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin m) ≤ i := by
            have := Finset.mem_range.mp x.2; exact Nat.le_of_lt_succ this
          exact lt_of_le_of_lt (sortAsc_monotone a hle) hlt
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range] at hc
        exact hc
      have h2 : (Finset.univ.filter (fun j : Fin m => a j < t)).card ≤
          (Finset.univ.filter (fun j : Fin m => b j < t)).card + M := by
        have hsub : Finset.univ.filter (fun j : Fin m => a j < t) ⊆
            Finset.univ.filter (fun j : Fin m => b j < t) ∪
            Finset.univ.filter (fun j : Fin m => a j ≠ b j) := by
          intro j hj
          by_cases hab : a j = b j
          · exact Finset.mem_union_left _ (by simp [← hab, (Finset.mem_filter.mp hj).2])
          · exact Finset.mem_union_right _ (by simp [hab])
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left hdiff _))
      have h3 : (Finset.univ.filter (fun j : Fin m => b j < t)).card ≤ i.val - M := by
        rw [← hcard_lt b t]
        have hsub : (Finset.univ.filter (fun j : Fin m => sortAsc b j < t)).image Fin.val ⊆
            Finset.range (i.val - M) := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
          rw [Finset.mem_range]
          by_contra hge; push Not at hge
          have : t ≤ sortAsc b j := sortAsc_monotone b (show (⟨i.val - M, by omega⟩ : Fin m) ≤ j from hge)
          exact not_lt_of_ge this (Finset.mem_filter.mp hj).2
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at hc
        exact hc
      omega
    · exact ha0 (Tuple.sort a i)
  · split_ifs with hM
    · by_contra hgt; push Not at hgt
      set t := sortAsc b ⟨i.val + M, hM⟩
      have h1 : m - i.val ≤ (Finset.univ.filter (fun j : Fin m => t < a j)).card := by
        rw [← hcard_gt a t]
        have hsub : (Finset.Ico i.val m).attach.image
            (fun x => (⟨x.1, (Finset.mem_Ico.mp x.2).2⟩ : Fin m)) ⊆
            Finset.univ.filter (fun j : Fin m => t < sortAsc a j) := by
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨x, _, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact lt_of_lt_of_le hgt (sortAsc_monotone a (Finset.mem_Ico.mp x.2).1)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Nat.card_Ico] at hc
        exact hc
      have h2 : (Finset.univ.filter (fun j : Fin m => t < a j)).card ≤
          (Finset.univ.filter (fun j : Fin m => t < b j)).card + M := by
        have hsub : Finset.univ.filter (fun j : Fin m => t < a j) ⊆
            Finset.univ.filter (fun j : Fin m => t < b j) ∪
            Finset.univ.filter (fun j : Fin m => a j ≠ b j) := by
          intro j hj
          by_cases hab : a j = b j
          · exact Finset.mem_union_left _ (by simp [← hab, (Finset.mem_filter.mp hj).2])
          · exact Finset.mem_union_right _ (by simp [hab])
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left hdiff _))
      have h3 : (Finset.univ.filter (fun j : Fin m => t < b j)).card ≤ m - 1 - (i.val + M) := by
        rw [← hcard_gt b t]
        have hsub : (Finset.univ.filter (fun j : Fin m => t < sortAsc b j)).image Fin.val ⊆
            Finset.Ioo (i.val + M) m := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
          refine Finset.mem_Ioo.mpr ⟨?_, j.isLt⟩
          by_contra hle; push Not at hle
          have : sortAsc b j ≤ t := sortAsc_monotone b (show j ≤ ⟨i.val + M, hM⟩ from hle)
          exact not_lt_of_ge this (Finset.mem_filter.mp hj).2
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ioo] at hc
        omega
      omega
    · exact haR (Tuple.sort a i)

theorem sum_sq_trunc_sortAsc_le {m M N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R)
    {a b : Fin m → ℝ} (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i)
    (hdiff : (Finset.univ.filter (fun i : Fin m => a i ≠ b i)).card ≤ M)
    (hgrid : ∀ r : Fin N, ∃ q : Fin m,
      (r.val : ℝ) * (R / (N : ℝ)) ≤ b q ∧ b q ≤ ((r.val + 1 : ℕ) : ℝ) * (R / (N : ℝ))) :
    let a' : Fin m → ℝ := fun i => min (a i) R
    let b' : Fin m → ℝ := fun i => min (b i) R
    ∑ i : Fin m, (sortAsc a' i - sortAsc b' i) ^ 2 ≤
      (m : ℝ) * ((2 * (M : ℝ) + 1) * (R / (N : ℝ))) ^ 2 := by
  intro a' b'
  set δ := R / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hδpos : 0 < δ := div_pos hR hNpos
  have ha'0 : ∀ i, 0 ≤ a' i := fun i => le_min (ha0 i) (le_of_lt hR)
  have ha'R : ∀ i, a' i ≤ R := fun i => min_le_right _ _
  have hb'0 : ∀ i, 0 ≤ b' i := fun i => le_min (hb0 i) (le_of_lt hR)
  have hb'R : ∀ i, b' i ≤ R := fun i => min_le_right _ _
  have hdiff' : (Finset.univ.filter (fun i : Fin m => a' i ≠ b' i)).card ≤ M :=
    (Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact fun hab => hi (by simp [a', b', hab])).trans hdiff
  have hgrid' : ∀ r : Fin N, ∃ q : Fin m,
      (r.val : ℝ) * δ ≤ b' q ∧ b' q ≤ ((r.val + 1 : ℕ) : ℝ) * δ := by
    intro r
    obtain ⟨q, h1, h2⟩ := hgrid r
    have hleR : ((r.val + 1 : ℕ) : ℝ) * δ ≤ R := by
      dsimp [δ]; rw [mul_div_assoc', div_le_iff₀ hNpos, mul_comm R]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr r.isLt) (le_of_lt hR)
    have hbq : b' q = b q := min_eq_left (h2.trans hleR)
    exact ⟨q, hbq ▸ h1, hbq ▸ h2⟩
  -- Max gap of sortAsc b'
  have hfirst : sortAsc b' ⟨0, hm⟩ ≤ δ := by
    obtain ⟨q, _, hq⟩ := hgrid' ⟨0, hN⟩
    have h1 : sortAsc b' ⟨0, hm⟩ ≤ b' q := by
      have : b' q = sortAsc b' ((Tuple.sort b')⁻¹ q) := by
        simp [sortAsc, Equiv.Perm.inv_def]
      rw [this]; exact sortAsc_monotone b' (Nat.zero_le _)
    have h2 : ((0 + 1 : ℕ) : ℝ) * δ = δ := by simp
    linarith
  have hlast : R - sortAsc b' ⟨m - 1, by omega⟩ ≤ δ := by
    obtain ⟨q, hq, _⟩ := hgrid' ⟨N - 1, by omega⟩
    have h1 : b' q ≤ sortAsc b' ⟨m - 1, by omega⟩ := by
      have : b' q = sortAsc b' ((Tuple.sort b')⁻¹ q) := by
        simp [sortAsc, Equiv.Perm.inv_def]
      rw [this]; exact sortAsc_monotone b' (Nat.le_sub_one_of_lt ((Tuple.sort b')⁻¹ q).isLt)
    have h2 : ((N - 1 : ℕ) : ℝ) * δ = R - δ := by
      dsimp [δ]; rw [Nat.cast_sub hN, Nat.cast_one]; field_simp [ne_of_gt hNpos]
    linarith
  have hadj : ∀ (j : Fin m) (hj : j.val + 1 < m),
      sortAsc b' ⟨j.val + 1, hj⟩ - sortAsc b' j ≤ 2 * δ := by
    intro j hj
    by_contra hgt; push Not at hgt
    set r := Nat.floor (sortAsc b' j / δ) + 1
    have hr_lo : sortAsc b' j < (r : ℝ) * δ := by
      have := Nat.lt_floor_add_one (sortAsc b' j / δ)
      have h1 := (div_lt_iff₀ hδpos).mp this
      have hr_eq : (r : ℝ) = (Nat.floor (sortAsc b' j / δ) : ℝ) + 1 := by dsimp [r]; push_cast; rfl
      rw [hr_eq]; exact h1
    have hr_hi : ((r + 1 : ℕ) : ℝ) * δ < sortAsc b' ⟨j.val + 1, hj⟩ := by
      have h0 : 0 ≤ sortAsc b' j := hb'0 (Tuple.sort b' j)
      have h1 := Nat.floor_le (div_nonneg h0 (le_of_lt hδpos))
      have h2 := (le_div_iff₀ hδpos).mp h1
      have hr_eq : ((r + 1 : ℕ) : ℝ) = (Nat.floor (sortAsc b' j / δ) : ℝ) + 2 := by
        dsimp [r]; push_cast; ring
      rw [hr_eq]; linarith
    have hr_lt : r < N := by
      have hleR : ((r + 1 : ℕ) : ℝ) * δ < R := lt_of_lt_of_le hr_hi (hb'R _)
      have hmul : ((r + 1 : ℕ) : ℝ) < (N : ℝ) := by
        dsimp [δ] at hleR
        have := (mul_div_assoc' ((r + 1 : ℕ) : ℝ) R (N : ℝ)) ▸ hleR
        have h' := (div_lt_iff₀ hNpos).mp this
        nlinarith
      have : r + 1 < N := by exact_mod_cast hmul
      omega
    obtain ⟨q, hq1, hq2⟩ := hgrid' ⟨r, hr_lt⟩
    let idx := (Tuple.sort b')⁻¹ q
    have hq_eq : b' q = sortAsc b' idx := by simp [sortAsc, idx]
    rw [hq_eq] at hq1 hq2
    have hgt_j : j < idx := by
      by_contra hle; push Not at hle
      have : sortAsc b' idx ≤ sortAsc b' j := sortAsc_monotone b' hle; linarith
    have hlt_j1 : idx < ⟨j.val + 1, hj⟩ := by
      by_contra hge; push Not at hge
      have : sortAsc b' ⟨j.val + 1, hj⟩ ≤ sortAsc b' idx := sortAsc_monotone b' hge; linarith
    have : j.val < idx.val := hgt_j
    have : idx.val < j.val + 1 := hlt_j1
    omega
  have htele : ∀ (i₁ i₂ : Fin m), i₁ ≤ i₂ →
      sortAsc b' i₂ - sortAsc b' i₁ ≤ 2 * ((i₂.val - i₁.val : ℕ) : ℝ) * δ := by
    intro i₁ i₂ hle
    have hind : ∀ d : ℕ, ∀ (hd : i₁.val + d < m),
        sortAsc b' ⟨i₁.val + d, hd⟩ - sortAsc b' i₁ ≤ 2 * (d : ℝ) * δ := by
      intro d; induction d with
      | zero => intro hd; simp
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have h2 := hadj ⟨i₁.val + d, by omega⟩ (by omega)
        have heq' : (⟨(⟨i₁.val + d, by omega⟩ : Fin m).val + 1, by omega⟩ : Fin m) =
            ⟨i₁.val + (d + 1), hd⟩ := Fin.ext (by simp; omega)
        rw [heq'] at h2
        push_cast; linarith
    have hres := hind (i₂.val - i₁.val) (by omega)
    have heq : (⟨i₁.val + (i₂.val - i₁.val), by omega⟩ : Fin m) = i₂ :=
      Fin.ext (Nat.add_sub_of_le hle)
    rwa [heq] at hres
  have hpt : ∀ i : Fin m, |sortAsc a' i - sortAsc b' i| ≤ (2 * (M : ℝ) + 1) * δ := by
    intro i
    obtain ⟨hlo, hhi⟩ := rank_shift_bounds ha'0 ha'R hdiff' i
    rw [abs_sub_le_iff]
    constructor
    · by_cases hM : i.val + M < m
      · simp only [hM, ↓reduceDIte] at hhi
        have ht := htele i ⟨i.val + M, hM⟩ (Nat.le_add_right i.val M)
        have hsub : i.val + M - i.val = M := by omega
        rw [hsub] at ht; linarith
      · simp only [hM, ↓reduceDIte] at hhi
        have ht := htele i ⟨m - 1, by omega⟩ (Nat.le_sub_one_of_lt i.isLt)
        have hsub : ((m - 1 - i.val : ℕ) : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast (show m - 1 - i.val ≤ M by omega)
        nlinarith
    · by_cases hM : M ≤ i.val
      · simp only [hM, ↓reduceDIte] at hlo
        have ht := htele ⟨i.val - M, by omega⟩ i (Nat.sub_le i.val M)
        have hsub : i.val - (i.val - M) = M := by omega
        rw [hsub] at ht; linarith
      · simp only [hM, ↓reduceDIte] at hlo
        have ht := htele ⟨0, hm⟩ i (Nat.zero_le _)
        have hsub : ((i.val - 0 : ℕ) : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast (show i.val - 0 ≤ M by omega)
        nlinarith
  calc ∑ i : Fin m, (sortAsc a' i - sortAsc b' i) ^ 2
      = ∑ i : Fin m, |sortAsc a' i - sortAsc b' i| ^ 2 := by simp_rw [sq_abs]
    _ ≤ ∑ _i : Fin m, ((2 * (M : ℝ) + 1) * δ) ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hpt i) 2
    _ = (m : ℝ) * ((2 * (M : ℝ) + 1) * δ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymSplitMergeGaps

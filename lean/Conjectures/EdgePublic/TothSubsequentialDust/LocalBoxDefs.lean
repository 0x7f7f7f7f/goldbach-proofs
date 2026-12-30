import Mathlib
import Conjectures.EdgePublic.TothSubsequentialDust.BaseAvg
import Conjectures.EdgePublic.TothSubsequentialDust.SimplexPoisson
import Conjectures.EdgePublic.TothSubsequentialDust.TorusLift
import Conjectures.EdgePublic.TothSubsequentialDust.RanksWeakLimit

open scoped BigOperators Classical
open MeasureTheory Filter Topology Set

namespace TothSubDust

/-!
# Half 1: Local Box Coupling & Subsequential Dust Lower Bound (`1 - η ≤ dust` a.s.)

Proves that for any `d ≥ 1`, `β > 0`, infinite-volume stirring system `(Ω, μ, bells, π)`
with `η = μ {ω | free ω 0}`, and any subsequential weak limit `(Y, ν)` of `ranks (l n) σ`:
`ν {θ | 1 - η ≤ 1 - ∑' i, Y θ i} = 1`.
-/

section LatticeBoxAndSlotTrajectory

/-- Infinite lattice vertex type `ℤ^d`. -/
abbrev XZ (d : ℕ) := Fin d → ℤ

/-- Infinite lattice undirected nearest-neighbor edge type `ℤ^d × Fin d`. -/
abbrev EZ (d : ℕ) := XZ d × Fin d

/-- Upper endpoint of a lattice edge `e : EZ d`. -/
def tipZ {d : ℕ} (e : EZ d) : XZ d :=
  fun j => e.1 j + if j = e.2 then 1 else 0

/-- Incidence predicate between a lattice edge `e` and vertex `x`. -/
def touchesZ {d : ℕ} (e : EZ d) (x : XZ d) : Prop :=
  x = e.1 ∨ x = tipZ e

/-- Nearest-neighbor transposition on `ℤ^d`. -/
def stepZ {d : ℕ} (e : EZ d) : Equiv.Perm (XZ d) :=
  Equiv.swap e.1 (tipZ e)

lemma tipZ_ne {d : ℕ} (e : EZ d) : tipZ e ≠ e.1 := by
  intro h
  have hj := congrFun h e.2
  simp [tipZ] at hj

lemma stepZ_apply_of_not_touches {d : ℕ} {e : EZ d} {x : XZ d} (h : ¬ touchesZ e x) :
    stepZ e x = x := by
  unfold touchesZ at h; push Not at h
  exact Equiv.swap_apply_of_ne_of_ne h.1 h.2

/-- Finite `ℓ^∞` box `[-R, R]^d` in `ℤ^d`. -/
def boxZ (d R : ℕ) : Finset (XZ d) :=
  Fintype.piFinset fun _ : Fin d => Finset.Icc (-(R : ℤ)) (R : ℤ)

lemma mem_boxZ_iff {d R : ℕ} {x : XZ d} :
    x ∈ boxZ d R ↔ ∀ j : Fin d, -(R : ℤ) ≤ x j ∧ x j ≤ (R : ℤ) := by
  simp [boxZ]

lemma zero_mem_boxZ (d R : ℕ) : (0 : XZ d) ∈ boxZ d R := by
  rw [mem_boxZ_iff]; intro j; simp

lemma boxZ_mono {d R₁ R₂ : ℕ} (h : R₁ ≤ R₂) : boxZ d R₁ ⊆ boxZ d R₂ := by
  intro x hx; rw [mem_boxZ_iff] at hx ⊢; intro j; specialize hx j; omega

/-- Finite set of all lattice edges touching `boxZ d R`. -/
def touchBoxZ (d R : ℕ) : Finset (EZ d) :=
  (boxZ d (R + 1) ×ˢ (Finset.univ : Finset (Fin d))).filter fun e =>
    e.1 ∈ boxZ d R ∨ tipZ e ∈ boxZ d R

lemma mem_touchBoxZ_iff {d R : ℕ} {e : EZ d} :
    e ∈ touchBoxZ d R ↔ e.1 ∈ boxZ d R ∨ tipZ e ∈ boxZ d R := by
  simp only [touchBoxZ, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
    and_iff_right_iff_imp]
  rintro (h1 | h2)
  · exact boxZ_mono (Nat.le_succ R) h1
  · rw [mem_boxZ_iff] at h2 ⊢
    intro j
    specialize h2 j
    dsimp only [tipZ] at h2
    split_ifs at h2 <;> omega

lemma touchBoxZ_mono {d R₁ R₂ : ℕ} (h : R₁ ≤ R₂) : touchBoxZ d R₁ ⊆ touchBoxZ d R₂ := by
  intro e he
  rw [mem_touchBoxZ_iff] at he ⊢
  rcases he with h1 | h2
  · exact Or.inl (boxZ_mono h h1)
  · exact Or.inr (boxZ_mono h h2)

lemma touchesZ_mem_touchBoxZ {d R : ℕ} {e : EZ d} {x : XZ d}
    (hx : x ∈ boxZ d R) (ht : touchesZ e x) : e ∈ touchBoxZ d R := by
  rw [mem_touchBoxZ_iff]
  rcases ht with rfl | rfl
  · exact Or.inl hx
  · exact Or.inr hx

/-- Simple-slot condition: at most one ring across all of `touchBoxZ d R` in each time slot. -/
def isSimpleSlot {d R N : ℕ} (c : touchBoxZ d R → Fin N → ℕ) : Prop :=
  ∀ j : Fin N, (∑ e : touchBoxZ d R, c e j) ≤ 1

/-- Single-slot deterministic permutation on `ℤ^d` determined by slot counts `c`. -/
noncomputable def slotPerm {d R N : ℕ} (c : touchBoxZ d R → Fin N → ℕ) (j : Fin N) :
    Equiv.Perm (XZ d) :=
  if h : ∃ e : touchBoxZ d R, c e j = 1 then stepZ (Classical.choose h).1 else 1

lemma slotPerm_eq_stepZ_of_simple {d R N : ℕ} {c : touchBoxZ d R → Fin N → ℕ}
    (hs : isSimpleSlot c) {j : Fin N} {e : touchBoxZ d R} (he : c e j = 1) :
    slotPerm c j = stepZ e.1 := by
  have hex : ∃ e' : touchBoxZ d R, c e' j = 1 := ⟨e, he⟩
  unfold slotPerm
  rw [dif_pos hex]
  have huniq : Classical.choose hex = e := by
    by_contra hne
    have h1 := Classical.choose_spec hex
    have h2 : c (Classical.choose hex) j + c e j ≤ ∑ e' : touchBoxZ d R, c e' j := by
      have hsub : ({Classical.choose hex, e} : Finset (touchBoxZ d R)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset (f := fun e' => c e' j) hsub
      rwa [Finset.sum_pair hne] at hle
    have h3 := hs j
    omega
  rw [huniq]

lemma slotPerm_eq_one_of_zero {d R N : ℕ} {c : touchBoxZ d R → Fin N → ℕ}
    {j : Fin N} (hz : ∀ e : touchBoxZ d R, c e j = 0) :
    slotPerm c j = 1 := by
  unfold slotPerm
  rw [dif_neg]
  rintro ⟨e, he⟩
  have := hz e; omega

/-- Step-by-step slot trajectory of `x` across one period `j = 0, ..., N`. -/
noncomputable def trajSlot {d R N : ℕ} (c : touchBoxZ d R → Fin N → ℕ) (x : XZ d) : ℕ → XZ d
  | 0 => x
  | j + 1 => if hj : j < N then slotPerm c ⟨j, hj⟩ (trajSlot c x j) else trajSlot c x j

/-- One-period deterministic permutation `boxPerm c` (product of `slotPerm c j` in time order). -/
noncomputable def boxPerm {d R N : ℕ} (c : touchBoxZ d R → Fin N → ℕ) : Equiv.Perm (XZ d) :=
  ((List.finRange N).reverse.map (slotPerm c)).prod

lemma trajSlot_last_eq_boxPerm {d R N : ℕ} (c : touchBoxZ d R → Fin N → ℕ) (x : XZ d) :
    trajSlot c x N = boxPerm c x := by
  have hpref : ∀ k (hk : k ≤ N),
      trajSlot c x k = (((List.finRange N).take k).reverse.map (slotPerm c)).prod x := by
    intro k; induction k with
    | zero => intro _; simp [trajSlot]
    | succ k ih =>
      intro hk
      have hlt : k < N := by omega
      have htake : (List.finRange N).take (k + 1) = (List.finRange N).take k ++ [⟨k, hlt⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hlt])]
        simp
      rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ← ih (by omega)]
      simp [trajSlot, hlt]
  have hN := hpref N le_rfl
  rwa [List.take_of_length_le (by simp)] at hN

/-- Purely combinatorial predicate on slot counts `c`: simple slots + confined cycle of length `≤ B`. -/
def isConfinedCounts {d : ℕ} (B R N : ℕ) (c : touchBoxZ d R → Fin N → ℕ) : Prop :=
  isSimpleSlot c ∧
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ B ∧ (boxPerm c)^[k] 0 = 0 ∧
    ∀ m < k, ∀ j ≤ N, trajSlot c ((boxPerm c)^[m] 0) j ∈ boxZ d R

/-- Slot counts on `Ω` for `touchBoxZ d R` with `N` equal slots in `(0, β]`. -/
noncomputable def countsZ {d : ℕ} {Ω : Type} (bells : EZ d → Ω → Finset ℝ) (β : ℝ) (R N : ℕ)
    (ω : Ω) (e : touchBoxZ d R) (j : Fin N) : ℕ :=
  ((bells e.1 ω).filter fun u =>
    (j.val : ℝ) * β / (N : ℝ) < u ∧ u ≤ ((j.val + 1 : ℕ) : ℝ) * β / (N : ℝ)).card

lemma isConfinedCounts_mono_B {d B₁ B₂ R N : ℕ} (hB : B₁ ≤ B₂)
    {c : touchBoxZ d R → Fin N → ℕ} (h : isConfinedCounts B₁ R N c) :
    isConfinedCounts B₂ R N c := by
  rcases h with ⟨hs, k, hk1, hkB, hret, hbox⟩
  exact ⟨hs, k, hk1, hkB.trans hB, hret, hbox⟩

/-- Refining `N` slots to `2 * N` slots preserves `isSimpleSlot` and the trajectory on `countsZ`. -/
lemma isConfinedCounts_dyadic_succ {d : ℕ} {Ω : Type} (bells : EZ d → Ω → Finset ℝ)
    {β : ℝ} (hβ : 0 < β) (ω : Ω) {B R N : ℕ} (hN : 1 ≤ N)
    (hconf : isConfinedCounts B R N (countsZ bells β R N ω)) :
    isConfinedCounts B R (2 * N) (countsZ bells β R (2 * N) ω) := by
  set c₁ := countsZ bells β R N ω
  set c₂ := countsZ bells β R (2 * N) ω
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsplit_count (e : touchBoxZ d R) (j : Fin N) :
      c₁ e j = c₂ e ⟨2 * j.val, by omega⟩ + c₂ e ⟨2 * j.val + 1, by omega⟩ := by
    dsimp only [c₁, c₂, countsZ]
    set a : ℝ := (j.val : ℝ) * β / (N : ℝ)
    set mid : ℝ := ((2 * j.val + 1 : ℕ) : ℝ) * β / ((2 * N : ℕ) : ℝ)
    set b : ℝ := ((j.val + 1 : ℕ) : ℝ) * β / (N : ℝ)
    have ha_eq : ((2 * j.val : ℕ) : ℝ) * β / ((2 * N : ℕ) : ℝ) = a := by
      dsimp only [a]; push_cast; field_simp [hNpos.ne']
    have hb_eq : ((2 * j.val + 1 + 1 : ℕ) : ℝ) * β / ((2 * N : ℕ) : ℝ) = b := by
      dsimp only [b]; push_cast; field_simp [hNpos.ne']; ring
    have ham : a < mid := by
      dsimp only [a, mid]; push_cast; rw [div_lt_div_iff₀ hNpos (by positivity)]; nlinarith
    have hmb : mid < b := by
      dsimp only [mid, b]; push_cast; rw [div_lt_div_iff₀ (by positivity) hNpos]; nlinarith
    rw [ha_eq, hb_eq]
    have hdisj : Disjoint ((bells e.1 ω).filter fun u => a < u ∧ u ≤ mid)
        ((bells e.1 ω).filter fun u => mid < u ∧ u ≤ b) :=
      Finset.disjoint_left.mpr fun u hu1 hu2 => by
        simp only [Finset.mem_filter] at hu1 hu2; linarith
    have hunion : ((bells e.1 ω).filter fun u => a < u ∧ u ≤ b) =
        ((bells e.1 ω).filter fun u => a < u ∧ u ≤ mid) ∪
        ((bells e.1 ω).filter fun u => mid < u ∧ u ≤ b) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hu, hau, hub⟩
        rcases le_or_gt u mid with hle | hgt
        · exact Or.inl ⟨hu, hau, hle⟩
        · exact Or.inr ⟨hu, hgt, hub⟩
      · rintro (⟨hu, hau, hle⟩ | ⟨hu, hgt, hub⟩)
        · exact ⟨hu, hau, hle.trans hmb.le⟩
        · exact ⟨hu, ham.trans hgt, hub⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hs₁ : isSimpleSlot c₁ := hconf.1
  have hs₂ : isSimpleSlot c₂ := by
    intro r
    let j : Fin N := ⟨r.val / 2, by omega⟩
    have hsum_le : (∑ e : touchBoxZ d R, c₂ e r) ≤ ∑ e : touchBoxZ d R, c₁ e j := by
      refine Finset.sum_le_sum fun e _ => ?_
      have hsp := hsplit_count e j
      rcases Nat.even_or_odd' r.val with ⟨q, hq | hq⟩
      · have hqj : q = j.val := by dsimp only [j]; omega
        have hr_eq : r = ⟨2 * j.val, by omega⟩ := Fin.ext (by dsimp only [j] at hqj ⊢; omega)
        rw [hr_eq]; omega
      · have hqj : q = j.val := by dsimp only [j]; omega
        have hr_eq : r = ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by dsimp only [j] at hqj ⊢; omega)
        rw [hr_eq]; omega
    exact hsum_le.trans (hs₁ j)
  -- Each coarse slot `j` splits into two fine slots whose product equals `slotPerm c₁ j`!
  have hslot2 (j : Fin N) :
      slotPerm c₂ ⟨2 * j.val + 1, by omega⟩ * slotPerm c₂ ⟨2 * j.val, by omega⟩ = slotPerm c₁ j := by
    by_cases hex : ∃ e : touchBoxZ d R, c₁ e j = 1
    · rcases hex with ⟨e, he⟩
      rw [slotPerm_eq_stepZ_of_simple hs₁ he]
      have hsp := hsplit_count e j
      have hother (e' : touchBoxZ d R) (hne : e' ≠ e) : c₁ e' j = 0 := by
        have hsum := hs₁ j
        have h2 : c₁ e j + c₁ e' j ≤ ∑ f : touchBoxZ d R, c₁ f j := by
          have := Finset.sum_le_sum_of_subset (f := fun f => c₁ f j) (Finset.subset_univ ({e, e'} : Finset _))
          rwa [Finset.sum_pair (Ne.symm hne)] at this
        omega
      have hc01 : (c₂ e ⟨2 * j.val, by omega⟩ = 1 ∧ c₂ e ⟨2 * j.val + 1, by omega⟩ = 0) ∨
          (c₂ e ⟨2 * j.val, by omega⟩ = 0 ∧ c₂ e ⟨2 * j.val + 1, by omega⟩ = 1) := by omega
      rcases hc01 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hz1 : ∀ e' : touchBoxZ d R, c₂ e' ⟨2 * j.val + 1, by omega⟩ = 0 := by
          intro e'; by_cases h : e' = e
          · subst h; exact hb
          · have := hother e' h; have := hsplit_count e' j; omega
        rw [slotPerm_eq_one_of_zero hz1, one_mul, slotPerm_eq_stepZ_of_simple hs₂ ha]
      · have hz0 : ∀ e' : touchBoxZ d R, c₂ e' ⟨2 * j.val, by omega⟩ = 0 := by
          intro e'; by_cases h : e' = e
          · subst h; exact ha
          · have := hother e' h; have := hsplit_count e' j; omega
        rw [slotPerm_eq_one_of_zero hz0, mul_one, slotPerm_eq_stepZ_of_simple hs₂ hb]
    · push Not at hex
      have hz₁ : ∀ e : touchBoxZ d R, c₁ e j = 0 := fun e => by
        have hle : c₁ e j ≤ ∑ f : touchBoxZ d R, c₁ f j :=
          Finset.single_le_sum (f := fun f => c₁ f j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
        have := hs₁ j; have := hex e; omega
      have hz2a : ∀ e : touchBoxZ d R, c₂ e ⟨2 * j.val, by omega⟩ = 0 := fun e => by
        have := hz₁ e; have := hsplit_count e j; omega
      have hz2b : ∀ e : touchBoxZ d R, c₂ e ⟨2 * j.val + 1, by omega⟩ = 0 := fun e => by
        have := hz₁ e; have := hsplit_count e j; omega
      rw [slotPerm_eq_one_of_zero hz₁, slotPerm_eq_one_of_zero hz2a, slotPerm_eq_one_of_zero hz2b, mul_one]
  -- Track `trajSlot c₂ x (2 * j) = trajSlot c₁ x j` and intermediate `2 * j + 1` stays in `{trajSlot c₁ x j, trajSlot c₁ x (j+1)}`!
  have htraj_even (x : XZ d) : ∀ j ≤ N, trajSlot c₂ x (2 * j) = trajSlot c₁ x j := by
    intro j; induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hlt : j < N := by omega
      have h1 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
      rw [h1]
      simp only [trajSlot, show 2 * j + 1 < 2 * N by omega, show 2 * j < 2 * N by omega,
        hlt, ↓reduceDIte]
      rw [ih (by omega), ← Equiv.Perm.mul_apply, hslot2 ⟨j, hlt⟩]
  have hbox_eq : boxPerm c₂ = boxPerm c₁ := by
    apply Equiv.ext; intro x
    rw [← trajSlot_last_eq_boxPerm, ← trajSlot_last_eq_boxPerm]
    exact htraj_even x N le_rfl
  rcases hconf.2 with ⟨k, hk1, hkB, hret, hbox⟩
  refine ⟨hs₂, k, hk1, hkB, by rwa [hbox_eq], fun m hm r hr => ?_⟩
  rw [hbox_eq]
  rcases Nat.even_or_odd' r with ⟨j, rfl | rfl⟩
  · rw [htraj_even _ j (by omega)]; exact hbox m hm j (by omega)
  · have hlt : j < N := by omega
    have h2j : trajSlot c₂ ((boxPerm c₁)^[m] 0) (2 * j + 1) =
        slotPerm c₂ ⟨2 * j, by omega⟩ (trajSlot c₁ ((boxPerm c₁)^[m] 0) j) := by
      simp only [trajSlot, show 2 * j < 2 * N by omega, ↓reduceDIte]
      rw [htraj_even _ j (by omega)]
    rw [h2j]
    by_cases h1 : slotPerm c₂ ⟨2 * j, by omega⟩ = 1
    · rw [h1, Equiv.Perm.one_apply]; exact hbox m hm j (by omega)
    · -- Then slot `2*j` had the unique ring, so slot `2*j+1` is identity, so `2*j+1` equals `2*(j+1) = trajSlot c₁ (j+1)`!
      have h2 : slotPerm c₂ ⟨2 * j + 1, by omega⟩ = 1 := by
        by_contra hne
        have hex1 : ∃ e₁ : touchBoxZ d R, c₂ e₁ ⟨2 * j, by omega⟩ = 1 := by
          by_contra hno; push Not at hno
          apply h1; refine slotPerm_eq_one_of_zero fun e => ?_
          have hle : c₂ e ⟨2 * j, by omega⟩ ≤ 1 :=
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)).trans (hs₂ _)
          have := hno e; omega
        have hex2 : ∃ e₂ : touchBoxZ d R, c₂ e₂ ⟨2 * j + 1, by omega⟩ = 1 := by
          by_contra hno; push Not at hno
          apply hne; refine slotPerm_eq_one_of_zero fun e => ?_
          have hle : c₂ e ⟨2 * j + 1, by omega⟩ ≤ 1 :=
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)).trans (hs₂ _)
          have := hno e; omega
        rcases hex1 with ⟨e₁, he₁⟩
        rcases hex2 with ⟨e₂, he₂⟩
        have hsum_ge2 : 2 ≤ ∑ e : touchBoxZ d R, c₁ e ⟨j, hlt⟩ := by
          by_cases heq : e₁ = e₂
          · subst heq
            have hle : c₁ e₁ ⟨j, hlt⟩ ≤ ∑ e : touchBoxZ d R, c₁ e ⟨j, hlt⟩ :=
              Finset.single_le_sum (f := fun e => c₁ e ⟨j, hlt⟩) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e₁)
            have hsp := hsplit_count e₁ ⟨j, hlt⟩
            dsimp only at hsp; omega
          · have hle : c₁ e₁ ⟨j, hlt⟩ + c₁ e₂ ⟨j, hlt⟩ ≤ ∑ e : touchBoxZ d R, c₁ e ⟨j, hlt⟩ := by
              have := Finset.sum_le_sum_of_subset (f := fun e => c₁ e ⟨j, hlt⟩)
                (Finset.subset_univ ({e₁, e₂} : Finset _))
              rwa [Finset.sum_pair heq] at this
            have hsp1 := hsplit_count e₁ ⟨j, hlt⟩
            have hsp2 := hsplit_count e₂ ⟨j, hlt⟩
            dsimp only at hsp1 hsp2; omega
        have := hs₁ ⟨j, hlt⟩; omega
      have heq_next : slotPerm c₂ ⟨2 * j, by omega⟩ = slotPerm c₁ ⟨j, hlt⟩ := by
        have hmul := hslot2 ⟨j, hlt⟩
        rwa [h2, one_mul] at hmul
      rw [heq_next]
      have hstep : slotPerm c₁ ⟨j, hlt⟩ (trajSlot c₁ ((boxPerm c₁)^[m] 0) j) =
          trajSlot c₁ ((boxPerm c₁)^[m] 0) (j + 1) := by
        simp [trajSlot, hlt]
      rw [hstep]
      exact hbox m hm (j + 1) (by omega)

/-- Monotonicity in `R` (when `isSimpleSlot` holds at the larger radius `R₂` and same `N`). -/
lemma isConfinedCounts_mono_R_aux {d B R₁ R₂ N : ℕ} (hR : R₁ ≤ R₂)
    {c₁ : touchBoxZ d R₁ → Fin N → ℕ} {c₂ : touchBoxZ d R₂ → Fin N → ℕ}
    (hagree : ∀ (e : touchBoxZ d R₁) (j : Fin N), c₁ e j = c₂ ⟨e.1, touchBoxZ_mono hR e.2⟩ j)
    (hconf : isConfinedCounts B R₁ N c₁) (hs₂ : isSimpleSlot c₂) :
    isConfinedCounts B R₂ N c₂ := by
  have hstep_match (x : XZ d) (hx : x ∈ boxZ d R₁) (j : Fin N) :
      slotPerm c₂ j x = slotPerm c₁ j x := by
    by_cases hex : ∃ e : touchBoxZ d R₁, c₁ e j = 1
    · rcases hex with ⟨e, he⟩
      let e₂ : touchBoxZ d R₂ := ⟨e.1, touchBoxZ_mono hR e.2⟩
      have he₂ : c₂ e₂ j = 1 := (hagree e j).symm.trans he
      rw [slotPerm_eq_stepZ_of_simple hconf.1 he, slotPerm_eq_stepZ_of_simple hs₂ he₂]
    · push Not at hex
      have hz₁ : ∀ e : touchBoxZ d R₁, c₁ e j = 0 := fun e => by
        have hle : c₁ e j ≤ 1 :=
          (Finset.single_le_sum (f := fun f => c₁ f j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)).trans (hconf.1 j)
        have := hex e; omega
      rw [slotPerm_eq_one_of_zero hz₁, Equiv.Perm.one_apply]
      by_cases hex₂ : ∃ e₂ : touchBoxZ d R₂, c₂ e₂ j = 1
      · rcases hex₂ with ⟨e₂, he₂⟩
        rw [slotPerm_eq_stepZ_of_simple hs₂ he₂]
        refine stepZ_apply_of_not_touches fun ht => ?_
        have hmem1 : e₂.1 ∈ touchBoxZ d R₁ := touchesZ_mem_touchBoxZ hx ht
        have h0 : c₁ ⟨e₂.1, hmem1⟩ j = 0 := hz₁ ⟨e₂.1, hmem1⟩
        have heq12 : c₁ ⟨e₂.1, hmem1⟩ j = c₂ e₂ j := hagree ⟨e₂.1, hmem1⟩ j
        omega
      · push Not at hex₂
        have hz₂ : ∀ e₂ : touchBoxZ d R₂, c₂ e₂ j = 0 := fun e₂ => by
          have hle : c₂ e₂ j ≤ 1 :=
            (Finset.single_le_sum (f := fun f => c₂ f j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e₂)).trans (hs₂ j)
          have := hex₂ e₂; omega
        rw [slotPerm_eq_one_of_zero hz₂, Equiv.Perm.one_apply]
  have htraj_eq (x : XZ d) (hbox : ∀ j ≤ N, trajSlot c₁ x j ∈ boxZ d R₁) :
      ∀ j ≤ N, trajSlot c₂ x j = trajSlot c₁ x j := by
    intro j; induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hlt : j < N := by omega
      simp only [trajSlot, hlt, ↓reduceDIte]
      rw [ih (by omega)]
      exact hstep_match _ (hbox j (by omega)) ⟨j, hlt⟩
  rcases hconf.2 with ⟨k, hk1, hkB, hret, hbox⟩
  have hiter_eq : ∀ m ≤ k, (boxPerm c₂)^[m] 0 = (boxPerm c₁)^[m] 0 := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega),
        ← trajSlot_last_eq_boxPerm, ← trajSlot_last_eq_boxPerm]
      exact htraj_eq _ (hbox m (by omega)) N le_rfl
  refine ⟨hs₂, k, hk1, hkB, by rw [hiter_eq k le_rfl, hret], fun m hm j hj => ?_⟩
  rw [hiter_eq m (by omega), htraj_eq _ (hbox m hm) j hj]
  exact boxZ_mono hR (hbox m hm j hj)

lemma isConfinedCounts_mono_R {d : ℕ} {Ω : Type} (bells : EZ d → Ω → Finset ℝ)
    {β : ℝ} (ω : Ω) {B R₁ R₂ N : ℕ} (hR : R₁ ≤ R₂)
    (hconf : isConfinedCounts B R₁ N (countsZ bells β R₁ N ω))
    (hs₂ : isSimpleSlot (countsZ bells β R₂ N ω)) :
    isConfinedCounts B R₂ N (countsZ bells β R₂ N ω) :=
  isConfinedCounts_mono_R_aux hR (fun _ _ => rfl) hconf hs₂

/-- **Bridge 1 (on `Ω`)**: any continuous-time `ReflTransGen (stepZ ω)` path starting at `(0, x)`
and confined to `boxZ d R` with quiet tail to `β` matches `trajSlot` when `isSimpleSlot` holds! -/
lemma trajSlot_eq_of_reflTransGen {d : ℕ} {Ω : Type} (bells : EZ d → Ω → Finset ℝ)
    {β : ℝ} (hβ : 0 < β) (ω : Ω)
    (hbells : ∀ e, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    {R N : ℕ} (hN : 1 ≤ N)
    (hsimple : isSimpleSlot (countsZ bells β R N ω))
    {x y : XZ d} {a : ℝ} (hx : x ∈ boxZ d R) (ha : a ≤ β)
    (hchain : Relation.ReflTransGen (fun p r : ℝ × XZ d =>
      p.1 < r.1 ∧
      (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
      (∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) ∧
      p.2 ∈ boxZ d R ∧ r.2 ∈ boxZ d R) (0, x) (a, y))
    (hquiet_end : ∀ e, touchesZ e y → ∀ u ∈ bells e ω, u ≤ β → u ≤ a) :
    (∀ j ≤ N, trajSlot (countsZ bells β R N ω) x j ∈ boxZ d R) ∧
    boxPerm (countsZ bells β R N ω) x = y := by
  set c := countsZ bells β R N ω
  -- Represent the `ReflTransGen` chain as an explicit finite sequence `pts : ℕ → ℝ × XZ d` of length `s`
  let stepRel : (ℝ × XZ d) → (ℝ × XZ d) → Prop := fun p r =>
    p.1 < r.1 ∧
    (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
    (∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) ∧
    p.2 ∈ boxZ d R ∧ r.2 ∈ boxZ d R
  have hex_seq_gen : ∀ {p₀ p₁ : ℝ × XZ d}, p₀.2 ∈ boxZ d R → Relation.ReflTransGen stepRel p₀ p₁ →
      ∃ (s : ℕ) (pts : ℕ → ℝ × XZ d),
        pts 0 = p₀ ∧ pts s = p₁ ∧
        (∀ i ≤ s, (pts i).2 ∈ boxZ d R) ∧
        (∀ i < s, (pts i).1 < (pts (i + 1)).1 ∧
          (∀ e, touchesZ e (pts i).2 → ∀ u ∈ bells e ω, (pts i).1 < u → u < (pts (i + 1)).1 → False) ∧
          (∃ e, (pts (i + 1)).1 ∈ bells e ω ∧
            ((pts i).2 = e.1 ∧ (pts (i + 1)).2 = tipZ e ∨ (pts i).2 = tipZ e ∧ (pts (i + 1)).2 = e.1))) := by
    intro p₀ p₁ hp₀ hrel
    induction hrel with
    | refl => exact ⟨0, fun _ => p₀, rfl, rfl, fun _ _ => hp₀, fun i hi => by omega⟩
    | @tail p_m p_n _ hstep ih =>
      rcases ih with ⟨s, pts, h0, hs, hbox, hst⟩
      refine ⟨s + 1, fun i => if i ≤ s then pts i else p_n, by simp [h0], by simp, ?_, ?_⟩
      · intro i hi
        dsimp only
        by_cases hle : i ≤ s
        · rw [ite_eq_left hle]; exact hbox i hle
        · rw [ite_eq_right hle]; exact hstep.2.2.2.2
      · intro i hi
        dsimp only
        by_cases hlt : i < s
        · rw [ite_eq_left hlt.le, ite_eq_left (by omega : i + 1 ≤ s)]; exact hst i hlt
        · have his : i = s := by omega
          rw [his, ite_eq_left le_rfl, ite_eq_right (by omega : ¬ s + 1 ≤ s), hs]
          exact ⟨hstep.1, hstep.2.1, hstep.2.2.1⟩
  have hex_seq := hex_seq_gen hx hchain
  rcases hex_seq with ⟨s, pts, hpts0, hptss, hpts_box, hpts_step⟩
  have hpts_mono : ∀ {i₁ i₂ : ℕ}, i₁ < i₂ → i₂ ≤ s → (pts i₁).1 < (pts i₂).1 := by
    intro i₁ i₂ hlt hle
    induction i₂ with
    | zero => omega
    | succ i₂ ih =>
      by_cases heq : i₁ = i₂
      · subst heq; exact (hpts_step i₁ (by omega)).1
      · exact (ih (by omega) (by omega)).trans (hpts_step i₂ (by omega)).1
  have hpts_le : ∀ {i₁ i₂ : ℕ}, i₁ ≤ i₂ → i₂ ≤ s → (pts i₁).1 ≤ (pts i₂).1 := by
    intro i₁ i₂ hle hs
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (hpts_mono hlt hs).le
  set τ : ℕ → ℝ := fun j => (j : ℝ) * β / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτN : τ N = β := by dsimp only [τ]; field_simp [hNpos.ne']
  -- Prove by induction on `j ≤ N`: there exists `r ≤ s` with `(pts r).1 ≤ τ j`,
  -- `(r < s → τ j < (pts (r + 1)).1)`, and `trajSlot c x j = (pts r).2`!
  have hind : ∀ j ≤ N, ∃ r ≤ s, (pts r).1 ≤ τ j ∧ (r < s → τ j < (pts (r + 1)).1) ∧
      trajSlot c x j = (pts r).2 := by
    intro j; induction j with
    | zero =>
      intro _
      refine ⟨0, Nat.zero_le s, by rw [hpts0, hτ0], fun hs0 => ?_, by rw [hpts0]; rfl⟩
      rw [hτ0]
      rcases (hpts_step 0 hs0).2.2 with ⟨e, he, _⟩
      exact (hbells e _ he).1
    | succ j ih =>
      intro hj
      have hltN : j < N := by omega
      rcases ih (by omega) with ⟨r, hrs, hr_le, hr_next, htraj_r⟩
      have hτ_le_β : τ (j + 1) ≤ β := by
        dsimp only [τ]; rw [div_le_iff₀ hNpos]
        have : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
        nlinarith
      -- Helper: any ring `(u, e)` on `touchBoxZ d R` in `(τ j, τ (j + 1)]` forces `c e ⟨j, hltN⟩ = 1`
      have hring_in_slot {e : EZ d} {u : ℝ} (he_box : e ∈ touchBoxZ d R) (hu : u ∈ bells e ω)
          (h1 : τ j < u) (h2 : u ≤ τ (j + 1)) : c ⟨e, he_box⟩ ⟨j, hltN⟩ = 1 := by
        have hpos : 0 < c ⟨e, he_box⟩ ⟨j, hltN⟩ :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, h1, h2⟩⟩
        have hle1 : c ⟨e, he_box⟩ ⟨j, hltN⟩ ≤ 1 :=
          (Finset.single_le_sum (f := fun f => c f ⟨j, hltN⟩) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ (⟨e, he_box⟩ : touchBoxZ d R))).trans (hsimple ⟨j, hltN⟩)
        omega
      have hno_jump_if_no_ring (hno : ∀ e : touchBoxZ d R, touchesZ e.1 (pts r).2 → c e ⟨j, hltN⟩ = 0) :
          r < s → τ (j + 1) < (pts (r + 1)).1 := by
        intro hrlt
        by_contra hle; push Not at hle
        rcases (hpts_step r hrlt).2.2 with ⟨e, he_ring, hswap⟩
        have htouch : touchesZ e (pts r).2 := by rcases hswap with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact Or.inl h1; exact Or.inr h1]
        have hmem : e ∈ touchBoxZ d R := touchesZ_mem_touchBoxZ (hpts_box r hrs) htouch
        have hc1 := hring_in_slot hmem he_ring (hr_next hrlt) hle
        have hc0 := hno ⟨e, hmem⟩ htouch
        omega
      by_cases hex : ∃ e : touchBoxZ d R, c e ⟨j, hltN⟩ = 1
      · rcases hex with ⟨e, he⟩
        have hslot : slotPerm c ⟨j, hltN⟩ = stepZ e.1 := slotPerm_eq_stepZ_of_simple hsimple he
        have huniq_ring : ∃ u ∈ bells e.1 ω, τ j < u ∧ u ≤ τ (j + 1) ∧
            ∀ (e' : touchBoxZ d R) (u' : ℝ), u' ∈ bells e'.1 ω → τ j < u' → u' ≤ τ (j + 1) →
              e' = e ∧ u' = u := by
          obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < c e ⟨j, hltN⟩ by omega)
          rcases Finset.mem_filter.mp hu with ⟨hu_bell, hu1, hu2⟩
          refine ⟨u, hu_bell, hu1, hu2, fun e' u' hu'_bell hu'1 hu'2 => ?_⟩
          have he'_eq : e' = e := by
            by_contra hne
            have hc1' : c e' ⟨j, hltN⟩ = 1 := hring_in_slot e'.2 hu'_bell hu'1 hu'2
            have hsum_ge2 : 2 ≤ ∑ f : touchBoxZ d R, c f ⟨j, hltN⟩ := by
              have hle2 := Finset.sum_le_sum_of_subset (f := fun f => c f ⟨j, hltN⟩)
                (Finset.subset_univ ({e, e'} : Finset _))
              rw [Finset.sum_pair (Ne.symm hne)] at hle2; omega
            have := hsimple ⟨j, hltN⟩; omega
          refine ⟨he'_eq, ?_⟩
          have hu'_bell' : u' ∈ bells e.1 ω := by rw [← he'_eq]; exact hu'_bell
          have hcard1 : ((bells e.1 ω).filter fun v => τ j < v ∧ v ≤ τ (j + 1)).card = 1 := he
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
          have h1 : u ∈ ({w} : Finset ℝ) := hw ▸ Finset.mem_filter.mpr ⟨hu_bell, hu1, hu2⟩
          have h2 : u' ∈ ({w} : Finset ℝ) := hw ▸ Finset.mem_filter.mpr ⟨hu'_bell', hu'1, hu'2⟩
          simp only [Finset.mem_singleton] at h1 h2
          exact h2.trans h1.symm
        rcases huniq_ring with ⟨u, hu_bell, hu1, hu2, huniq⟩
        by_cases htouch : touchesZ e.1 (pts r).2
        · -- `e` touches `(pts r).2`: chain MUST jump at `u` from `r` to `r + 1`, and cannot jump again in `(u, τ (j+1)]`!
          have hrlt : r < s := by
            by_contra hge
            have hrs_eq : r = s := by omega
            subst hrs_eq
            have hy_eq : pts r = (a, y) := hptss
            rw [hy_eq] at htouch hr_le
            have hu_le_a := hquiet_end e.1 htouch u hu_bell (hu2.trans hτ_le_β)
            dsimp only at hr_le; linarith
          have ht1_le_u : (pts (r + 1)).1 ≤ u := by
            by_contra hgt; push Not at hgt
            exact (hpts_step r hrlt).2.1 e.1 htouch u hu_bell (lt_of_le_of_lt hr_le hu1) hgt
          rcases (hpts_step r hrlt).2.2 with ⟨e', he'_ring, hswap'⟩
          have htouch' : touchesZ e' (pts r).2 := by
            rcases hswap' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact Or.inl h1; exact Or.inr h1]
          have hmem' : e' ∈ touchBoxZ d R := touchesZ_mem_touchBoxZ (hpts_box r hrs) htouch'
          have ⟨heq_e, heq_t⟩ := huniq ⟨e', hmem'⟩ (pts (r + 1)).1 he'_ring (hr_next hrlt) (ht1_le_u.trans hu2)
          have he'_eq_e : e' = e.1 := congrArg Subtype.val heq_e
          have hnext_pos : (pts (r + 1)).2 = stepZ e.1 (pts r).2 := by
            rw [he'_eq_e] at hswap'
            rcases hswap' with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2, stepZ, Equiv.swap_apply_left]
            · rw [h1, h2, stepZ, Equiv.swap_apply_right]
          refine ⟨r + 1, by omega, by rw [heq_t]; exact hu2, fun hr1lt => ?_, ?_⟩
          · by_contra hle; push Not at hle
            rcases (hpts_step (r + 1) hr1lt).2.2 with ⟨e'', he''_ring, hswap''⟩
            have htouch'' : touchesZ e'' (pts (r + 1)).2 := by
              rcases hswap'' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact Or.inl h1; exact Or.inr h1]
            have hmem'' : e'' ∈ touchBoxZ d R := touchesZ_mem_touchBoxZ (hpts_box (r + 1) (by omega)) htouch''
            have hgt_u : u < (pts (r + 2)).1 := by rw [← heq_t]; exact (hpts_step (r + 1) hr1lt).1
            have ⟨_, heq_u2⟩ := huniq ⟨e'', hmem''⟩ (pts (r + 2)).1 he''_ring (hu1.trans hgt_u) hle
            linarith
          · simp only [trajSlot, hltN, ↓reduceDIte]
            rw [htraj_r, hslot, hnext_pos]
        · -- `e` does NOT touch `(pts r).2`: no ring touching `(pts r).2` occurs in this slot!
          refine ⟨r, hrs, hr_le.trans (hu1.le.trans hu2), hno_jump_if_no_ring (fun e' ht' => ?_), ?_⟩
          · by_contra hne0
            have hle1 : c e' ⟨j, hltN⟩ ≤ 1 :=
              (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e')).trans (hsimple ⟨j, hltN⟩)
            have h1 : c e' ⟨j, hltN⟩ = 1 := by omega
            have heq_e : e' = e := by
              by_contra hne
              have hsum_ge2 : 2 ≤ ∑ f : touchBoxZ d R, c f ⟨j, hltN⟩ := by
                have := Finset.sum_le_sum_of_subset (f := fun f => c f ⟨j, hltN⟩)
                  (Finset.subset_univ ({e, e'} : Finset _))
                rw [Finset.sum_pair (Ne.symm hne)] at this; omega
              have := hsimple ⟨j, hltN⟩; omega
            subst heq_e; exact htouch ht'
          · simp only [trajSlot, hltN, ↓reduceDIte]
            rw [htraj_r, hslot, stepZ_apply_of_not_touches htouch]
      · -- No ring at all in slot `j`!
        push Not at hex
        have hz : ∀ e : touchBoxZ d R, c e ⟨j, hltN⟩ = 0 := fun e => by
          have hle1 : c e ⟨j, hltN⟩ ≤ 1 :=
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)).trans (hsimple ⟨j, hltN⟩)
          have := hex e; omega
        have hτ_le : τ j ≤ τ (j + 1) := by
          dsimp only [τ]; refine div_le_div_of_nonneg_right ?_ hNpos.le
          have : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
          nlinarith
        refine ⟨r, hrs, hr_le.trans hτ_le, hno_jump_if_no_ring (fun e _ => hz e), ?_⟩
        simp only [trajSlot, hltN, ↓reduceDIte]
        rw [htraj_r, slotPerm_eq_one_of_zero hz, Equiv.Perm.one_apply]
  refine ⟨fun j hj => ?_, ?_⟩
  · rcases hind j hj with ⟨r, hrs, _, _, htr⟩
    rw [htr]; exact hpts_box r hrs
  · rw [← trajSlot_last_eq_boxPerm]
    rcases hind N le_rfl with ⟨r, hrs, _, hr_next, htr⟩
    have hrs_eq : r = s := by
      by_contra hne
      have hlt : r < s := by omega
      have hgt := hr_next hlt
      rw [hτN] at hgt
      have hle := hpts_le (show r + 1 ≤ s by omega) le_rfl
      rw [hptss] at hle
      dsimp only at hle; linarith
    rw [htr, hrs_eq, hptss]

end LatticeBoxAndSlotTrajectory

section TorusPoissonSlotLaw

/-- Relabel edges of a `TimedConf` along an equivalence `e : F₁ ≃ F₂`. -/
def mapConfEquiv {F₁ F₂ : Type*} (e : F₁ ≃ F₂) (ω : TimedConf F₁) : TimedConf F₂ :=
  ⟨ω.1, (ω.2.1, fun i => e (ω.2.2 i))⟩

lemma measurable_mapConfEquiv {F₁ F₂ : Type*} [MeasurableSpace F₁] [MeasurableSpace F₂]
    [DiscreteMeasurableSpace F₁] [DiscreteMeasurableSpace F₂] (e : F₁ ≃ F₂) :
    Measurable (mapConfEquiv e) := by
  refine measurable_from_sigma' fun n => ?_
  refine (measurable_sigmaMk' n).comp ?_
  refine measurable_fst.prodMk ?_
  exact Measurable.of_eval fun i =>
    (show Measurable (e : F₁ → F₂) from fun _ _ => MeasurableSet.of_discrete).comp
      ((measurable_pi_apply i).comp measurable_snd)

lemma measurePreserving_mapConfEquiv_pois {F₁ F₂ : Type*} [Fintype F₁] [Fintype F₂]
    [MeasurableSpace F₁] [MeasurableSpace F₂]
    [DiscreteMeasurableSpace F₁] [DiscreteMeasurableSpace F₂]
    (e : F₁ ≃ F₂) {T : ℝ} (_hT : 0 ≤ T) :
    MeasurePreserving (mapConfEquiv e) (poisMeasure F₁ T) (poisMeasure F₂ T) := by
  refine ⟨measurable_mapConfEquiv e, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_mapConfEquiv e) hs]
  simp only [poisMeasure, smul_apply, smul_eq_mul, Fintype.card_congr e]
  congr 1
  have h1 : rawPoisMeasure F₁ T (mapConfEquiv e ⁻¹' s) =
      ∫⁻ ω, (mapConfEquiv e ⁻¹' s).indicator (fun _ => (1 : ENNReal)) ω ∂(rawPoisMeasure F₁ T) :=
    (lintegral_indicator_one ((measurable_mapConfEquiv e) hs)).symm
  have h2 : rawPoisMeasure F₂ T s =
      ∫⁻ ω, s.indicator (fun _ => (1 : ENNReal)) ω ∂(rawPoisMeasure F₂ T) :=
    (lintegral_indicator_one hs).symm
  rw [h1, h2,
      lintegral_rawPoisMeasure (F := F₁) T (measurable_const.indicator ((measurable_mapConfEquiv e) hs)),
      lintegral_rawPoisMeasure (F := F₂) T (measurable_const.indicator hs)]
  refine tsum_congr fun n => ?_
  let hbij : (Fin n → F₁) ≃ (Fin n → F₂) := Equiv.arrowCongr (Equiv.refl (Fin n)) e
  rw [← Equiv.sum_comp hbij]
  refine Finset.sum_congr rfl fun e₁ _ => ?_
  refine setLIntegral_congr_fun (measurableSet_simplex n T) fun t _ => ?_
  simp only [Set.indicator, Set.mem_preimage, mapConfEquiv, hbij]
  rfl

/-- Count of rings of `ω : TimedConf F` on edge `f : F` in the half-open interval `(a, b]`. -/
noncomputable def confCount {F : Type*} (ω : TimedConf F) (f : F) (a b : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin ω.1 => ω.2.2 i = f ∧ a < ω.2.1 i ∧ ω.2.1 i ≤ b).card

lemma measurable_confCount {F : Type*} [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (f : F) (a b : ℝ) : Measurable (fun ω : TimedConf F => confCount ω f a b) := by
  refine measurable_from_sigma' fun n => ?_
  have heq : (fun p : (Fin n → ℝ) × (Fin n → F) => confCount ⟨n, p⟩ f a b) =
      fun p => ∑ i : Fin n, if p.2 i = f ∧ a < p.1 i ∧ p.1 i ≤ b then 1 else 0 := by
    funext p; unfold confCount
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun i _ => ?_
  have h1 : MeasurableSet {p : (Fin n → ℝ) × (Fin n → F) | p.2 i = f} := by
    have hpre : {p : (Fin n → ℝ) × (Fin n → F) | p.2 i = f} =
        ((fun g : Fin n → F => g i) ∘ Prod.snd) ⁻¹' {f} := rfl
    rw [hpre]; exact ((measurable_pi_apply i).comp measurable_snd) (MeasurableSet.of_discrete (s := {f}))
  have h2 : MeasurableSet {p : (Fin n → ℝ) × (Fin n → F) | a < p.1 i} :=
    measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_fst)
  have h3 : MeasurableSet {p : (Fin n → ℝ) × (Fin n → F) | p.1 i ≤ b} :=
    measurableSet_le ((measurable_pi_apply i).comp measurable_fst) measurable_const
  exact Measurable.ite (h1.inter (h2.inter h3)) measurable_const measurable_const

/-- Single-edge (`Unit`) total-count Poisson law under `poisMeasure Unit h`. -/
private lemma poisMeasure_unit_card {h : ℝ} (hh : 0 ≤ h) (k : ℕ) :
    (poisMeasure Unit h {ω : TimedConf Unit | ω.1 = k}).toReal =
      Real.exp (-h) * h ^ k / (k.factorial : ℝ) := by
  have hm : MeasurableSet {ω : TimedConf Unit | ω.1 = k} :=
    (measurable_from_sigma' (f := fun ω : TimedConf Unit => ω.1) (fun _ => measurable_const))
      (MeasurableSet.of_discrete (s := {k}))
  have hraw : rawPoisMeasure Unit h {ω : TimedConf Unit | ω.1 = k} =
      ENNReal.ofReal (h ^ k / (k.factorial : ℝ)) := by
    have h1 : rawPoisMeasure Unit h {ω : TimedConf Unit | ω.1 = k} =
        ∫⁻ ω, ({ω : TimedConf Unit | ω.1 = k}).indicator (fun _ => (1 : ENNReal)) ω ∂(rawPoisMeasure Unit h) :=
      (lintegral_indicator_one hm).symm
    rw [h1, lintegral_rawPoisMeasure (F := Unit) h (measurable_const.indicator hm)]
    rw [tsum_eq_single k]
    · simp only [Fintype.sum_unique, Set.indicator_of_mem (show (⟨k, _⟩ : TimedConf Unit) ∈ {ω : TimedConf Unit | ω.1 = k} from rfl)]
      rw [setLIntegral_const, volume_simplex k hh, one_mul]
    · intro n hn
      refine Finset.sum_eq_zero fun e _ => ?_
      have h0 : ∀ t, ({ω : TimedConf Unit | ω.1 = k}).indicator (fun _ => (1 : ENNReal)) ⟨n, (t, e)⟩ = 0 :=
        fun t => Set.indicator_of_notMem hn _
      simp only [h0, lintegral_zero]
  have h1 : (poisMeasure Unit h {ω : TimedConf Unit | ω.1 = k}).toReal =
      (ENNReal.ofReal (Real.exp (-h) * h ^ k / (k.factorial : ℝ))).toReal := by
    simp only [poisMeasure, smul_apply, smul_eq_mul, Fintype.card_unique, Nat.cast_one, one_mul,
      hraw, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 2; ring
  rw [h1, ENNReal.toReal_ofReal (by positivity)]

/-- Single-edge (`Unit`) `m`-slot independent Poisson law under `poisMeasure Unit (m * h)`. -/
private lemma poisMeasure_unit_slots {h : ℝ} (hh : 0 < h) :
    ∀ (m : ℕ) (k : Fin m → ℕ),
      (poisMeasure Unit ((m : ℝ) * h)
        {ω : TimedConf Unit | ∀ j : Fin m, confCount ω () ((j.val : ℝ) * h) (((j.val + 1 : ℕ) : ℝ) * h) = k j}).toReal =
      ∏ j : Fin m, Real.exp (-h) * h ^ (k j) / ((k j).factorial : ℝ) := by
  intro m; induction m with
  | zero =>
    intro k
    have : IsProbabilityMeasure (poisMeasure Unit ((0 : ℕ) * h)) :=
      isProbabilityMeasure_poisMeasure (by positivity)
    have huniv : {ω : TimedConf Unit | ∀ j : Fin 0, confCount ω () ((j.val : ℝ) * h) (((j.val + 1 : ℕ) : ℝ) * h) = k j} = Set.univ := by
      ext ω; simp
    rw [huniv, measure_univ, ENNReal.toReal_one]
    simp
  | succ m ih =>
    intro k
    let u : ℝ := (m : ℝ) * h
    let T : ℝ := ((m + 1 : ℕ) : ℝ) * h
    have hu0 : 0 ≤ u := by positivity
    have huT : u ≤ T := by dsimp only [u, T]; push_cast; nlinarith
    have hTsub : T - u = h := by dsimp only [u, T]; push_cast; ring
    have hmp := measurePreserving_concatTime_pois (F := Unit) hu0 huT
    rw [hTsub] at hmp
    set S : Set (TimedConf Unit) :=
      {ω | ∀ j : Fin (m + 1), confCount ω () ((j.val : ℝ) * h) (((j.val + 1 : ℕ) : ℝ) * h) = k j}
    have hS_meas : MeasurableSet S := by
      rw [show S = ⋂ j : Fin (m + 1), {ω : TimedConf Unit |
        confCount ω () ((j.val : ℝ) * h) (((j.val + 1 : ℕ) : ℝ) * h) = k j} by ext ω; simp [S]]
      exact MeasurableSet.iInter fun j => (measurable_confCount () _ _) (MeasurableSet.of_discrete (s := {k j}))
    set S₁ : Set (TimedConf Unit) :=
      {ω | ∀ j : Fin m, confCount ω () ((j.val : ℝ) * h) (((j.val + 1 : ℕ) : ℝ) * h) = k j.castSucc}
    set S₂ : Set (TimedConf Unit) := {ω | ω.1 = k (Fin.last m)}
    have hS₁_meas : MeasurableSet S₁ := by
      rw [show S₁ = ⋂ j : Fin m, {ω : TimedConf Unit |
        confCount ω () ((j.val : ℝ) * h) (((j.val + 1 : ℕ) : ℝ) * h) = k j.castSucc} by ext ω; simp [S₁]]
      exact MeasurableSet.iInter fun j => (measurable_confCount () _ _) (MeasurableSet.of_discrete (s := {k j.castSucc}))
    have hS₂_meas : MeasurableSet S₂ :=
      (measurable_from_sigma' (f := fun ω : TimedConf Unit => ω.1) (fun _ => measurable_const))
        (MeasurableSet.of_discrete (s := {k (Fin.last m)}))
    have : IsProbabilityMeasure (poisMeasure Unit u) := isProbabilityMeasure_poisMeasure hu0
    have : IsProbabilityMeasure (poisMeasure Unit h) := isProbabilityMeasure_poisMeasure hh.le
    -- On `simplex u × simplex h` (full measure!), `concatTime u (ω₁, ω₂) ∈ S ↔ ω₁ ∈ S₁ ∧ ω₂ ∈ S₂`!
    have hae_eq : concatTime u ⁻¹' S =ᵐ[(poisMeasure Unit u).prod (poisMeasure Unit h)] S₁ ×ˢ S₂ := by
      have hae1 : ∀ᵐ ω₁ ∂(poisMeasure Unit u), ω₁.2.1 ∈ simplex ω₁.1 u := simplex_ae_pois hu0
      have hae2 : ∀ᵐ ω₂ ∂(poisMeasure Unit h), ω₂.2.1 ∈ simplex ω₂.1 h := simplex_ae_pois hh.le
      have hae_prod : ∀ᵐ p ∂((poisMeasure Unit u).prod (poisMeasure Unit h)),
          p.1.2.1 ∈ simplex p.1.1 u ∧ p.2.2.1 ∈ simplex p.2.1 h :=
        (Measure.quasiMeasurePreserving_fst.ae hae1).and (Measure.quasiMeasurePreserving_snd.ae hae2)
      filter_upwards [hae_prod] with ⟨ω₁, ω₂⟩ ⟨h1, h2⟩
      simp only [Set.mem_preimage, Set.mem_prod, S, S₁, S₂, Set.mem_ofPred_eq]
      have hcnt_lt (j : Fin m) :
          confCount (concatTime u (ω₁, ω₂)) () ((j.val : ℝ) * h) (((j.val + 1 : ℕ) : ℝ) * h) =
          confCount ω₁ () ((j.val : ℝ) * h) (((j.val + 1 : ℕ) : ℝ) * h) := by
        symm
        unfold confCount concatTime; dsimp only
        refine Finset.card_bij (fun (a : Fin ω₁.1) _ => Fin.castAdd ω₂.1 a) ?_ ?_ ?_
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.append_left] at ha ⊢
          exact ha
        · intro a₁ _ a₂ _ h; exact Fin.castAdd_injective ω₁.1 ω₂.1 h
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hlt : i.val < ω₁.1 := by
            by_contra hge; push Not at hge
            let j2 : Fin ω₂.1 := ⟨i.val - ω₁.1, by have := i.isLt; omega⟩
            have hadd : i = Fin.natAdd ω₁.1 j2 := by ext; simp [j2]; omega
            rw [hadd, Fin.append_right] at hi
            have hpos := (h2.2 j2).1
            have hju : ((j.val + 1 : ℕ) : ℝ) * h ≤ u := by
              dsimp only [u]; have : ((j.val + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast j.isLt
              nlinarith
            linarith [hi.2]
          have hcast : i = Fin.castAdd ω₂.1 ⟨i.val, hlt⟩ := by ext; rfl
          rw [hcast, Fin.append_left] at hi
          refine ⟨⟨i.val, hlt⟩, ?_, hcast.symm⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hi
      have hcnt_last : confCount (concatTime u (ω₁, ω₂)) () u T = ω₂.1 := by
        unfold confCount concatTime; dsimp only
        conv_rhs => rw [← Fintype.card_fin ω₂.1, ← Finset.card_univ]
        symm
        refine Finset.card_bij (fun (b : Fin ω₂.1) _ => Fin.natAdd ω₁.1 b) ?_ ?_ ?_
        · intro b _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.append_right]
          exact ⟨by linarith [(h2.2 b).1], by linarith [(h2.2 b).2, hTsub]⟩
        · intro b₁ _ b₂ _ h; exact Fin.natAdd_injective ω₂.1 ω₁.1 h
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hge : ω₁.1 ≤ i.val := by
            by_contra hlt; push Not at hlt
            have hcast : i = Fin.castAdd ω₂.1 ⟨i.val, hlt⟩ := by ext; rfl
            rw [hcast, Fin.append_left] at hi
            linarith [(h1.2 ⟨i.val, hlt⟩).2, hi.1]
          refine ⟨⟨i.val - ω₁.1, by have := i.isLt; omega⟩, Finset.mem_univ _, ?_⟩
          ext; simp; omega
      constructor
      · intro hall
        refine ⟨fun j => ?_, ?_⟩
        · have hj := hall j.castSucc
          simp only [Fin.val_castSucc] at hj
          rwa [hcnt_lt j] at hj
        · have hlast := hall (Fin.last m)
          simp only [Fin.val_last] at hlast
          have h1 : confCount (concatTime u (ω₁, ω₂)) () u T = k (Fin.last m) := hlast
          rwa [hcnt_last] at h1
      · rintro ⟨h1s, h2s⟩ j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp only [Fin.val_last]
          change confCount (concatTime u (ω₁, ω₂)) () u T = k (Fin.last m)
          rw [hcnt_last]; exact h2s
        · simp only [Fin.val_castSucc]
          rw [hcnt_lt j']; exact h1s j'
    have hmeas_eq : poisMeasure Unit T S = (poisMeasure Unit u S₁) * (poisMeasure Unit h S₂) := by
      rw [← hmp.measure_preimage hS_meas.nullMeasurableSet, measure_congr hae_eq, Measure.prod_prod]
    rw [hmeas_eq, ENNReal.toReal_mul, ih (fun j => k j.castSucc), poisMeasure_unit_card hh.le (k (Fin.last m)),
      Fin.prod_univ_castSucc]

/-- **Multi-edge independent slot-count Poisson law** under `poisMeasure F β`. -/
theorem poisMeasure_finset_slots {F : Type} [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 1 ≤ N) (S : Finset F) (c : S → Fin N → ℕ) :
    (poisMeasure F β
      {ω : TimedConf F | ∀ (e : S) (j : Fin N),
        confCount ω e.1 ((j.val : ℝ) * β / (N : ℝ)) (((j.val + 1 : ℕ) : ℝ) * β / (N : ℝ)) = c e j}).toReal =
      ∏ e : S, ∏ j : Fin N, Real.exp (-(β / (N : ℝ))) * (β / (N : ℝ)) ^ (c e j) / ((c e j).factorial : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set h : ℝ := β / (N : ℝ)
  have hh_pos : 0 < h := div_pos hβ hNpos
  have hNh : (N : ℝ) * h = β := by dsimp only [h]; field_simp [hNpos.ne']
  -- Induct on `S.card` via `Finset.induction_on`, splitting off one edge at a time with `unmergeConf`!
  suffices hgen : ∀ (n : ℕ) {F' : Type} [Fintype F'] [MeasurableSpace F'] [DiscreteMeasurableSpace F']
      (S' : Finset F'), S'.card = n → ∀ (c' : S' → Fin N → ℕ),
      (poisMeasure F' β
        {ω : TimedConf F' | ∀ (e : S') (j : Fin N),
          confCount ω e.1 ((j.val : ℝ) * h) (((j.val + 1 : ℕ) : ℝ) * h) = c' e j}).toReal =
        ∏ e : S', ∏ j : Fin N, Real.exp (-h) * h ^ (c' e j) / ((c' e j).factorial : ℝ) by
    have hres := hgen S.card S rfl c
    have hrew : ∀ (j : Fin N), (j.val : ℝ) * β / (N : ℝ) = (j.val : ℝ) * h ∧
        ((j.val + 1 : ℕ) : ℝ) * β / (N : ℝ) = ((j.val + 1 : ℕ) : ℝ) * h :=
      fun j => ⟨by dsimp only [h]; ring, by dsimp only [h]; ring⟩
    simpa only [hrew] using hres
  intro n; induction n with
  | zero =>
    intro F' _ _ _ S' hcard c'
    have hSe : S' = ∅ := Finset.card_eq_zero.mp hcard
    subst hSe
    have : IsProbabilityMeasure (poisMeasure F' β) := isProbabilityMeasure_poisMeasure hβ.le
    have huniv : {ω : TimedConf F' | ∀ (e : (∅ : Finset F')) (j : Fin N),
        confCount ω e.1 ((j.val : ℝ) * h) (((j.val + 1 : ℕ) : ℝ) * h) = c' e j} = Set.univ := by
      ext ω; simp
    rw [huniv, measure_univ, ENNReal.toReal_one]
    simp
  | succ n ih =>
    intro F' _ _ _ S' hcard c'
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (show 0 < S'.card by omega)
    let S₁ : Finset F' := S'.erase e₀
    have hS₁_card : S₁.card = n := by rw [Finset.card_erase_of_mem he₀]; omega
    let Frest := {f : F' // f ≠ e₀}
    let equivSplit : F' ≃ Unit ⊕ Frest :=
      { toFun := fun f => if hf : f = e₀ then Sum.inl () else Sum.inr ⟨f, hf⟩
        invFun := fun s => match s with | Sum.inl () => e₀ | Sum.inr x => x.1
        left_inv := fun f => by by_cases hf : f = e₀ <;> simp [hf]
        right_inv := fun s => by cases s with | inl u => cases u; simp | inr x => simp [x.2] }
    have : DiscreteMeasurableSpace Frest := ⟨fun _ => MeasurableSet.of_discrete⟩
    have : DiscreteMeasurableSpace (Unit ⊕ Frest) := ⟨fun s => by
      rw [measurableSet_sum_iff]; exact ⟨MeasurableSet.of_discrete, MeasurableSet.of_discrete⟩⟩
    have hmp1 := measurePreserving_mapConfEquiv_pois equivSplit hβ.le
    have hmp2 := measurePreserving_unmergeConf_pois (F₁ := Unit) (F₂ := Frest) hβ.le
    have hmp := hmp2.comp hmp1
    let S_rest : Finset Frest := Finset.univ.filter fun x : Frest => x.1 ∈ S₁
    have hSrest_card : S_rest.card = n := by
      have hbij : S_rest.card = S₁.card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx; exact (Finset.mem_filter.mp hx).2
        · intro x₁ _ x₂ _ h; exact Subtype.ext h
        · intro f hf
          have hne : f ≠ e₀ := (Finset.mem_erase.mp hf).1
          exact ⟨⟨f, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, rfl⟩
      rw [hbij, hS₁_card]
    let A₀ : Set (TimedConf Unit) :=
      {ω₁ | ∀ j : Fin N, confCount ω₁ () ((j.val : ℝ) * h) (((j.val + 1 : ℕ) : ℝ) * h) = c' ⟨e₀, he₀⟩ j}
    let c_rest : S_rest → Fin N → ℕ :=
      fun x j => c' ⟨x.1.1, Finset.mem_of_mem_erase (Finset.mem_filter.mp x.2).2⟩ j
    let A_rest : Set (TimedConf Frest) :=
      {ω₂ | ∀ (x : S_rest) (j : Fin N),
        confCount ω₂ x.1 ((j.val : ℝ) * h) (((j.val + 1 : ℕ) : ℝ) * h) = c_rest x j}
    have hA₀_meas : MeasurableSet A₀ := by
      rw [show A₀ = ⋂ j : Fin N, {ω₁ : TimedConf Unit |
        confCount ω₁ () ((j.val : ℝ) * h) (((j.val + 1 : ℕ) : ℝ) * h) = c' ⟨e₀, he₀⟩ j} by ext ω₁; simp [A₀]]
      exact MeasurableSet.iInter fun j => (measurable_confCount () _ _) (MeasurableSet.of_discrete (s := {c' ⟨e₀, he₀⟩ j}))
    have hArest_meas : MeasurableSet A_rest := by
      rw [show A_rest = ⋂ x : S_rest, ⋂ j : Fin N, {ω₂ : TimedConf Frest |
        confCount ω₂ x.1 ((j.val : ℝ) * h) (((j.val + 1 : ℕ) : ℝ) * h) = c_rest x j} by ext ω₂; simp [A_rest]]
      exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun j =>
        (measurable_confCount x.1 _ _) (MeasurableSet.of_discrete (s := {c_rest x j}))
    -- Preimage of `A₀ ×ˢ A_rest` under `unmergeConf ∘ mapConfEquiv equivSplit` is EXACTLY our event!
    have hpre : (unmergeConf ∘ mapConfEquiv equivSplit) ⁻¹' (A₀ ×ˢ A_rest) =
        {ω : TimedConf F' | ∀ (e : S') (j : Fin N),
          confCount ω e.1 ((j.val : ℝ) * h) (((j.val + 1 : ℕ) : ℝ) * h) = c' e j} := by
      ext ω
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_prod, A₀, A_rest, Set.mem_ofPred_eq]
      have hcnt_left (j : Fin N) :
          confCount (unmergeConf (mapConfEquiv equivSplit ω)).1 () ((j.val : ℝ) * h) (((j.val + 1 : ℕ) : ℝ) * h) =
          confCount ω e₀ ((j.val : ℝ) * h) (((j.val + 1 : ℕ) : ℝ) * h) := by
        unfold confCount unmergeConf mapConfEquiv; dsimp only
        set sL := Finset.univ.filter (fun i : Fin ω.1 => (equivSplit (ω.2.2 i)).isLeft)
        refine Finset.card_bij (fun k _ => sL.orderEmbOfFin rfl k) ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          have hmemL : sL.orderEmbOfFin rfl k ∈ sL := Finset.orderEmbOfFin_mem sL rfl k
          have hisL : (equivSplit (ω.2.2 (sL.orderEmbOfFin rfl k))).isLeft := (Finset.mem_filter.mp hmemL).2
          have heq0 : ω.2.2 (sL.orderEmbOfFin rfl k) = e₀ := by
            by_contra hne
            simp [equivSplit, hne] at hisL
          exact ⟨heq0, hk⟩
        · intro k₁ _ k₂ _ h; exact (sL.orderEmbOfFin rfl).injective h
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hmemL : i ∈ sL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [equivSplit, hi.1]⟩
          rcases Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin sL rfl]; exact hmemL) with ⟨k, hk⟩
          refine ⟨k, ?_, hk⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hk]; exact hi.2
      have hcnt_right (x : Frest) (j : Fin N) :
          confCount (unmergeConf (mapConfEquiv equivSplit ω)).2 x ((j.val : ℝ) * h) (((j.val + 1 : ℕ) : ℝ) * h) =
          confCount ω x.1 ((j.val : ℝ) * h) (((j.val + 1 : ℕ) : ℝ) * h) := by
        unfold confCount unmergeConf mapConfEquiv; dsimp only
        set sR := (Finset.univ.filter (fun i : Fin ω.1 => (equivSplit (ω.2.2 i)).isLeft))ᶜ
        refine Finset.card_bij (fun k _ => sR.orderEmbOfFin rfl k) ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          have hmemR : sR.orderEmbOfFin rfl k ∈ sR := Finset.orderEmbOfFin_mem sR rfl k
          have hnotL : ¬ (equivSplit (ω.2.2 (sR.orderEmbOfFin rfl k))).isLeft := by
            have := Finset.mem_compl.mp hmemR
            simpa [Finset.mem_filter] using this
          have hne0 : ω.2.2 (sR.orderEmbOfFin rfl k) ≠ e₀ := by
            intro heq; simp [equivSplit, heq] at hnotL
          have hx_eq : ω.2.2 (sR.orderEmbOfFin rfl k) = x.1 := by
            have hget := hk.1
            have hsp : equivSplit (ω.2.2 (sR.orderEmbOfFin rfl k)) = Sum.inr ⟨ω.2.2 (sR.orderEmbOfFin rfl k), hne0⟩ := by
              simp [equivSplit, hne0]
            split at hget
            · rename_i b hb
              have heq := hsp.symm.trans hb
              have hb' : ⟨ω.2.2 (sR.orderEmbOfFin rfl k), hne0⟩ = b := Sum.inr.inj heq
              exact congrArg Subtype.val (hb'.trans hget)
            · rename_i v hv
              exact absurd (hsp.symm.trans hv) (by simp)
          exact ⟨hx_eq, hk.2⟩
        · intro k₁ _ k₂ _ h; exact (sR.orderEmbOfFin rfl).injective h
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hmemR : i ∈ sR := Finset.mem_compl.mpr (by simp [Finset.mem_filter, equivSplit, hi.1, x.2])
          rcases Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin sR rfl]; exact hmemR) with ⟨k, hk⟩
          refine ⟨k, ?_, hk⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, by rw [hk]; exact hi.2⟩
          have hsp : equivSplit (ω.2.2 (sR.orderEmbOfFin rfl k)) = Sum.inr x := by
            rw [hk]; simp [equivSplit, hi.1, x.2]
          split
          · rename_i b hb
            exact Sum.inr.inj (hb.symm.trans hsp)
          · rename_i v hv
            exact absurd (hv.symm.trans hsp) (by simp)
      constructor
      · rintro ⟨h0, hR⟩ e j
        by_cases he : e.1 = e₀
        · have he_sub : e = ⟨e₀, he₀⟩ := Subtype.ext he
          rw [he_sub, ← hcnt_left j]; exact h0 j
        · let x : S_rest := ⟨⟨e.1, he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨he, e.2⟩⟩⟩
          have hx := hR x j
          rw [hcnt_right x.1 j] at hx
          exact hx
      · intro hall
        refine ⟨fun j => ?_, fun x j => ?_⟩
        · rw [hcnt_left j]; exact hall ⟨e₀, he₀⟩ j
        · rw [hcnt_right x.1 j]; exact hall ⟨x.1.1, Finset.mem_of_mem_erase (Finset.mem_filter.mp x.2).2⟩ j
    have : IsProbabilityMeasure (poisMeasure Frest β) := isProbabilityMeasure_poisMeasure hβ.le
    have hprob_eq : poisMeasure F' β {ω : TimedConf F' | ∀ (e : S') (j : Fin N),
          confCount ω e.1 ((j.val : ℝ) * h) (((j.val + 1 : ℕ) : ℝ) * h) = c' e j} =
        poisMeasure Unit β A₀ * poisMeasure Frest β A_rest := by
      rw [← hpre, hmp.measure_preimage (hA₀_meas.prod hArest_meas).nullMeasurableSet, Measure.prod_prod]
    rw [hprob_eq, ENNReal.toReal_mul]
    have hA₀_val : (poisMeasure Unit β A₀).toReal =
        ∏ j : Fin N, Real.exp (-h) * h ^ (c' ⟨e₀, he₀⟩ j) / ((c' ⟨e₀, he₀⟩ j).factorial : ℝ) := by
      have := poisMeasure_unit_slots hh_pos N (fun j => c' ⟨e₀, he₀⟩ j)
      rwa [hNh] at this
    have hArest_val := ih S_rest hSrest_card c_rest
    rw [hA₀_val, hArest_val]
    -- Recombine the product over `{e₀}` and `S_rest` into `∏ e : S'`
    have hprod_S : (∏ e : S', ∏ j : Fin N, Real.exp (-h) * h ^ (c' e j) / ((c' e j).factorial : ℝ)) =
        (∏ j : Fin N, Real.exp (-h) * h ^ (c' ⟨e₀, he₀⟩ j) / ((c' ⟨e₀, he₀⟩ j).factorial : ℝ)) *
        (∏ x : S_rest, ∏ j : Fin N, Real.exp (-h) * h ^ (c_rest x j) / ((c_rest x j).factorial : ℝ)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨e₀, he₀⟩ : S'))]
      congr 1
      refine Finset.prod_bij (fun e he =>
        (⟨⟨e.1, fun h => (Finset.mem_erase.mp he).1 (Subtype.ext h)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp he).1 (Subtype.ext h), e.2⟩⟩⟩ : S_rest))
        ?_ ?_ ?_ ?_
      · intro e _; exact Finset.mem_univ _
      · intro e₁ _ e₂ _ h; exact Subtype.ext (congrArg (fun z : S_rest => z.1.1) h)
      · intro x _
        refine ⟨⟨x.1.1, Finset.mem_of_mem_erase (Finset.mem_filter.mp x.2).2⟩, ?_, ?_⟩
        · exact Finset.mem_erase.mpr ⟨fun h => x.1.2 (congrArg Subtype.val h), Finset.mem_univ _⟩
        · ext; rfl
      · intro e _; rfl
    exact hprod_S.symm

/-- Disjoint edge-set independence under `poisMeasure F β` for binary-count predicates. -/
lemma poisMeasure_disjoint_counts_indep {F : Type} [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 1 ≤ N)
    {S₁ S₂ : Finset F} (hdisj : Disjoint S₁ S₂)
    (P₁ : (S₁ → Fin N → ℕ) → Prop) (P₂ : (S₂ → Fin N → ℕ) → Prop)
    (hfin₁ : ∀ c, P₁ c → ∀ e j, c e j ≤ 1) (hfin₂ : ∀ c, P₂ c → ∀ e j, c e j ≤ 1) :
    let cnt (S : Finset F) (ω : TimedConf F) (e : S) (j : Fin N) : ℕ :=
      confCount ω e.1 ((j.val : ℝ) * β / (N : ℝ)) (((j.val + 1 : ℕ) : ℝ) * β / (N : ℝ))
    (poisMeasure F β {ω | P₁ (cnt S₁ ω) ∧ P₂ (cnt S₂ ω)}).toReal =
      (poisMeasure F β {ω | P₁ (cnt S₁ ω)}).toReal * (poisMeasure F β {ω | P₂ (cnt S₂ ω)}).toReal := by
  intro cnt
  let toNat (S : Finset F) (b : S → Fin N → Fin 2) : S → Fin N → ℕ := fun e j => (b e j).val
  let G₁ : Finset (S₁ → Fin N → Fin 2) := Finset.univ.filter fun b => P₁ (toNat S₁ b)
  let G₂ : Finset (S₂ → Fin N → Fin 2) := Finset.univ.filter fun b => P₂ (toNat S₂ b)
  have hP_sum (S : Finset F) (P : (S → Fin N → ℕ) → Prop) (hfin : ∀ c, P c → ∀ e j, c e j ≤ 1) :
      (poisMeasure F β {ω | P (cnt S ω)}).toReal =
      ∑ b ∈ Finset.univ.filter (fun b : S → Fin N → Fin 2 => P (toNat S b)),
        ∏ e : S, ∏ j : Fin N, Real.exp (-(β / (N : ℝ))) * (β / (N : ℝ)) ^ (toNat S b e j) / ((toNat S b e j).factorial : ℝ) := by
    let G := Finset.univ.filter (fun b : S → Fin N → Fin 2 => P (toNat S b))
    have heq : {ω : TimedConf F | P (cnt S ω)} = ⋃ b ∈ G, {ω | cnt S ω = toNat S b} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, G, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hP
        let b : S → Fin N → Fin 2 := fun e j => ⟨cnt S ω e j, Nat.lt_succ_of_le (hfin _ hP e j)⟩
        have hbn : toNat S b = cnt S ω := by funext e j; rfl
        exact ⟨b, by rwa [hbn], hbn.symm⟩
      · rintro ⟨b, hPb, hcb⟩; rwa [hcb]
    have hdisj_G : Set.PairwiseDisjoint (G : Set (S → Fin N → Fin 2)) (fun b => {ω | cnt S ω = toNat S b}) := by
      intro b₁ _ b₂ _ hne
      refine Set.disjoint_left.mpr fun ω h1 h2 => hne ?_
      have h3 : toNat S b₁ = toNat S b₂ := h1.symm.trans h2
      funext e j; exact Fin.ext (congrFun (congrFun h3 e) j)
    have hmeas_b (b : S → Fin N → Fin 2) : MeasurableSet {ω : TimedConf F | cnt S ω = toNat S b} := by
      have heq_b : {ω : TimedConf F | cnt S ω = toNat S b} =
          ⋂ e : S, ⋂ j : Fin N, {ω | cnt S ω e j = toNat S b e j} := by
        ext ω; simp [funext_iff]
      rw [heq_b]
      exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun j =>
        (measurable_confCount e.1 _ _) (MeasurableSet.of_discrete (s := {toNat S b e j}))
    have : IsProbabilityMeasure (poisMeasure F β) := isProbabilityMeasure_poisMeasure hβ.le
    rw [heq, measure_biUnion_finset hdisj_G (fun b _ => hmeas_b b),
      ENNReal.toReal_sum (fun b _ => measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun b _ => ?_
    have heq_set : {ω : TimedConf F | cnt S ω = toNat S b} =
        {ω : TimedConf F | ∀ (e : S) (j : Fin N), cnt S ω e j = toNat S b e j} := by
      ext ω; simp [funext_iff]
    rw [heq_set]
    exact poisMeasure_finset_slots hβ hN S (toNat S b)
  -- Express `{P₁ ∧ P₂}` over `S₁ ∪ S₂` using the exact same formula!
  let S₁₂ : Finset F := S₁ ∪ S₂
  let P₁₂ : (S₁₂ → Fin N → ℕ) → Prop := fun c =>
    P₁ (fun e j => c ⟨e.1, Finset.mem_union_left S₂ e.2⟩ j) ∧
    P₂ (fun e j => c ⟨e.1, Finset.mem_union_right S₁ e.2⟩ j)
  have hfin₁₂ : ∀ c, P₁₂ c → ∀ e j, c e j ≤ 1 := by
    rintro c ⟨h1, h2⟩ ⟨f, hf⟩ j
    rcases Finset.mem_union.mp hf with hf1 | hf2
    · exact hfin₁ _ h1 ⟨f, hf1⟩ j
    · exact hfin₂ _ h2 ⟨f, hf2⟩ j
  have h12_eq : {ω : TimedConf F | P₁ (cnt S₁ ω) ∧ P₂ (cnt S₂ ω)} =
      {ω : TimedConf F | P₁₂ (cnt S₁₂ ω)} := rfl
  rw [h12_eq, hP_sum S₁₂ P₁₂ hfin₁₂, hP_sum S₁ P₁ hfin₁, hP_sum S₂ P₂ hfin₂, Finset.sum_mul_sum,
    ← Finset.sum_product']
  -- Biject `G₁₂` with `G₁ ×ˢ G₂`!
  let eU : S₁₂ ≃ S₁ ⊕ S₂ :=
    { toFun := fun x => if hx : x.1 ∈ S₁ then Sum.inl ⟨x.1, hx⟩
        else Sum.inr ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩
      invFun := fun s => match s with
        | Sum.inl x => ⟨x.1, Finset.mem_union_left S₂ x.2⟩
        | Sum.inr x => ⟨x.1, Finset.mem_union_right S₁ x.2⟩
      left_inv := fun x => by by_cases hx : x.1 ∈ S₁ <;> simp [hx]
      right_inv := fun s => by
        rcases s with x | x
        · simp [x.2]
        · have hnot : x.1 ∉ S₁ := Finset.disjoint_right.mp hdisj x.2
          simp [hnot] }
  let pairToU (p : (S₁ → Fin N → Fin 2) × (S₂ → Fin N → Fin 2)) : S₁₂ → Fin N → Fin 2 :=
    fun x j => match eU x with | Sum.inl a => p.1 a j | Sum.inr b => p.2 b j
  refine (Finset.sum_bij (fun (p : (S₁ → Fin N → Fin 2) × (S₂ → Fin N → Fin 2)) _ => pairToU p)
    ?_ ?_ ?_ ?_).symm
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨?_, ?_⟩
    · convert hp.1 using 1; funext e j; simp [toNat, pairToU, eU, e.2]
    · convert hp.2 using 1; funext e j
      have hnot : e.1 ∉ S₁ := Finset.disjoint_right.mp hdisj e.2
      simp [toNat, pairToU, eU, hnot]
  · intro p₁ _ p₂ _ h
    apply Prod.ext
    · funext e j
      have := congrFun (congrFun h ⟨e.1, Finset.mem_union_left S₂ e.2⟩) j
      simpa [pairToU, eU, e.2] using this
    · funext e j
      have hnot : e.1 ∉ S₁ := Finset.disjoint_right.mp hdisj e.2
      have := congrFun (congrFun h ⟨e.1, Finset.mem_union_right S₁ e.2⟩) j
      simpa [pairToU, eU, hnot] using this
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P₁₂] at hb
    refine ⟨(fun e j => b ⟨e.1, Finset.mem_union_left S₂ e.2⟩ j,
             fun e j => b ⟨e.1, Finset.mem_union_right S₁ e.2⟩ j), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hb
    · funext x j
      by_cases hx : x.1 ∈ S₁ <;> simp [pairToU, eU, hx]
  · intro p _
    let wt (k : Fin 2) : ℝ :=
      Real.exp (-(β / (N : ℝ))) * (β / (N : ℝ)) ^ k.val / ((k.val).factorial : ℝ)
    let g (x : F) : ℝ :=
      if hx1 : x ∈ S₁ then ∏ j : Fin N, wt (p.1 ⟨x, hx1⟩ j)
      else if hx2 : x ∈ S₂ then ∏ j : Fin N, wt (p.2 ⟨x, hx2⟩ j)
      else 1
    have hS₁ : (∏ e : S₁, ∏ j : Fin N, wt (p.1 e j)) = ∏ x ∈ S₁, g x := by
      rw [← Finset.prod_attach S₁ g]
      refine Finset.prod_congr rfl fun e _ => ?_
      dsimp only [g]; rw [dite_eq_left e.2]
    have hS₂ : (∏ e : S₂, ∏ j : Fin N, wt (p.2 e j)) = ∏ x ∈ S₂, g x := by
      rw [← Finset.prod_attach S₂ g]
      refine Finset.prod_congr rfl fun e _ => ?_
      have hnot : e.1 ∉ S₁ := Finset.disjoint_right.mp hdisj e.2
      dsimp only [g]; rw [dite_eq_right hnot, dite_eq_left e.2]
    have hS₁₂ : (∏ e : S₁₂, ∏ j : Fin N, wt (pairToU p e j)) = ∏ x ∈ S₁ ∪ S₂, g x := by
      rw [← Finset.prod_attach (S₁ ∪ S₂) g]
      refine Finset.prod_congr rfl fun e _ => ?_
      dsimp only [g, pairToU, eU, Equiv.coe_fn_mk]
      by_cases hx1 : e.1 ∈ S₁
      · simp only [dite_eq_left hx1]
      · have hx2 : e.1 ∈ S₂ := (Finset.mem_union.mp e.2).resolve_left hx1
        simp only [dite_eq_right hx1, dite_eq_left hx2]
    change (∏ e : S₁, ∏ j : Fin N, wt (p.1 e j)) * (∏ e : S₂, ∏ j : Fin N, wt (p.2 e j)) =
      ∏ e : S₁₂, ∏ j : Fin N, wt (pairToU p e j)
    rw [hS₁, hS₂, hS₁₂, Finset.prod_union hdisj]

end TorusPoissonSlotLaw

section TorusEmbeddingAndBridge

/-- Vertex embedding `x ↦ z₀ + redZ d l x` from `ℤ^d` to `X d l`. -/
def embV (d l : ℕ) (z₀ : X d l) (x : XZ d) : X d l :=
  z₀ + redZ d l x

/-- Edge embedding `e ↦ (z₀ + redZ d l e.1, e.2)` from `EZ d` to `E d l`. -/
def embE (d l : ℕ) (z₀ : X d l) (e : EZ d) : E d l :=
  (embV d l z₀ e.1, e.2)

lemma tip_embE (d l : ℕ) (z₀ : X d l) (e : EZ d) :
    tip (embE d l z₀ e) = embV d l z₀ (tipZ e) := by
  funext j
  simp only [tip, embE, embV, tipZ, redZ, Pi.add_apply]
  by_cases hj : j = e.2 <;> simp [hj, add_assoc]

lemma embV_injOn_boxZ {d l R : ℕ} (hL : 2 * R + 4 < l + 3) (z₀ : X d l) :
    Set.InjOn (embV d l z₀) (boxZ d (R + 1) : Set (XZ d)) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe, mem_boxZ_iff] at hx hy
  have hred : redZ d l x = redZ d l y := add_left_cancel hxy
  funext j
  have hj := congrFun hred j
  change ((x j : ZMod (l + 3)) = (y j : ZMod (l + 3))) at hj
  have hdvd : ((l + 3 : ℕ) : ℤ) ∣ (x j - y j) := by
    have hsub : ((x j - y j : ℤ) : ZMod (l + 3)) = 0 := by push_cast; rw [hj, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub
  rcases hdvd with ⟨q, hq⟩
  have hx' := hx j; have hy' := hy j
  have hlt : |x j - y j| < ((l + 3 : ℕ) : ℤ) := by
    rw [abs_lt]; constructor <;> omega
  have hq0 : q = 0 := by
    by_contra hne
    have h1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hne
    have h2 : ((l + 3 : ℕ) : ℤ) ≤ |x j - y j| := by
      rw [hq, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ ((l + 3 : ℕ) : ℤ))]
      nlinarith
    linarith
  rw [hq0, mul_zero] at hq
  omega

lemma embE_injOn_touchBoxZ {d l R : ℕ} (hL : 2 * R + 4 < l + 3) (z₀ : X d l) :
    Set.InjOn (embE d l z₀) (touchBoxZ d R : Set (EZ d)) := by
  intro e₁ he₁ e₂ he₂ heq
  have h1 : e₁.1 ∈ boxZ d (R + 1) := (Finset.mem_product.mp (Finset.mem_filter.mp he₁).1).1
  have h2 : e₂.1 ∈ boxZ d (R + 1) := (Finset.mem_product.mp (Finset.mem_filter.mp he₂).1).1
  have hv := embV_injOn_boxZ hL z₀ h1 h2 (congrArg Prod.fst heq)
  exact Prod.ext hv (show e₁.2 = e₂.2 from congrArg (Prod.snd : E d l → Fin d) heq)

lemma rhoT_embV_le {d l R : ℕ} (z₀ : X d l) {x : XZ d} (hx : x ∈ boxZ d (R + 1)) :
    rhoT d l (embV d l z₀ x) z₀ ≤ ((R + 1 : ℕ) : ℝ) := by
  have h1 : rhoT d l (embV d l z₀ x) z₀ = rhoT d l (redZ d l x) (redZ d l 0) := by
    rw [rhoT_eq_circDist, rhoT_eq_circDist]
    congr 1; funext j; congr 1
    rw [circDist_eq_val_diff, circDist_eq_val_diff]
    have hsub : embV d l z₀ x j - z₀ j = redZ d l x j - redZ d l 0 j := by
      simp [embV, redZ]
    rw [hsub]
  rw [h1]
  refine (rhoT_redZ_le_rhoZ d l x 0).trans ?_
  unfold rhoZ
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  rw [Real.norm_eq_abs]
  have hxj := mem_boxZ_iff.mp hx j
  simp only [Pi.zero_apply, Int.cast_zero, sub_zero, abs_le]
  exact ⟨by exact_mod_cast hxj.1, by exact_mod_cast hxj.2⟩

lemma disjoint_embE_of_rhoT_gt {d l R : ℕ} (z₁ z₂ : X d l)
    (hsep : (2 * (R + 1) : ℝ) < rhoT d l z₁ z₂) :
    Disjoint ((touchBoxZ d R).image (embE d l z₁)) ((touchBoxZ d R).image (embE d l z₂)) := by
  refine Finset.disjoint_left.mpr fun eT h1 h2 => ?_
  rcases Finset.mem_image.mp h1 with ⟨e₁, he₁, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨e₂, he₂, heq⟩
  have hbox1 : e₁.1 ∈ boxZ d (R + 1) := (Finset.mem_product.mp (Finset.mem_filter.mp he₁).1).1
  have hbox2 : e₂.1 ∈ boxZ d (R + 1) := (Finset.mem_product.mp (Finset.mem_filter.mp he₂).1).1
  have hv_eq : embV d l z₁ e₁.1 = embV d l z₂ e₂.1 := (congrArg Prod.fst heq).symm
  have hd1 := rhoT_embV_le z₁ hbox1
  have hd2 := rhoT_embV_le z₂ hbox2
  have htri := rhoT_triangle d l z₁ (embV d l z₁ e₁.1) z₂
  rw [rhoT_symm d l z₁ (embV d l z₁ e₁.1)] at htri
  have hd2' : rhoT d l (embV d l z₁ e₁.1) z₂ ≤ ((R + 1 : ℕ) : ℝ) := by rw [hv_eq]; exact hd2
  have hle : rhoT d l z₁ z₂ ≤ 2 * ((R + 1 : ℕ) : ℝ) := by linarith only [htri, hd1, hd2']
  push_cast at hsep hle; linarith only [hsep, hle]

/-- Slot counts on the torus around center `z₀`. -/
noncomputable def countsT {d l : ℕ} (β : ℝ) (R N : ℕ) (z₀ : X d l) (ωc : TimedConf (E d l))
    (e : touchBoxZ d R) (j : Fin N) : ℕ :=
  confCount ωc (embE d l z₀ e.1) ((j.val : ℝ) * β / (N : ℝ)) (((j.val + 1 : ℕ) : ℝ) * β / (N : ℝ))

/-- **Bridge 2 (on the torus)**: if `ωc ∈ simplex` and `isConfinedCounts B R N (countsT β R N z₀ ωc)`,
then `len d l (confPerm ωc) z₀ ≤ B`. -/
lemma len_le_of_isConfinedCounts_torus {d l B R N : ℕ} {β : ℝ} (hβ : 0 < β)
    (hN : 1 ≤ N) (hL : 2 * R + 4 < l + 3) (z₀ : X d l)
    {ωc : TimedConf (E d l)} (hsim : ωc.2.1 ∈ simplex ωc.1 β)
    (hconf : isConfinedCounts B R N (countsT β R N z₀ ωc)) :
    len d l (confPerm ωc) z₀ ≤ B := by
  set c := countsT β R N z₀ ωc
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set τ : ℕ → ℝ := fun j => (j : ℝ) * β / (N : ℝ)
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτN : τ N = β := by dsimp only [τ]; field_simp [hNpos.ne']
  -- Prefix permutation of all rings with time `≤ t`
  let prefP (t : ℝ) : Equiv.Perm (X d l) :=
    (((List.finRange ωc.1).filter fun i => decide (ωc.2.1 i ≤ t)).reverse.map
      fun i => step d l (ωc.2.2 i)).prod
  have hpref0 : prefP 0 = 1 := by
    have hnil : (List.finRange ωc.1).filter (fun i => decide (ωc.2.1 i ≤ 0)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro i _; simp; linarith [(hsim.2 i).1]
    simp [prefP, hnil]
  have hprefβ : prefP β = confPerm ωc := by
    have hall : (List.finRange ωc.1).filter (fun i => decide (ωc.2.1 i ≤ β)) = List.finRange ωc.1 := by
      rw [List.filter_eq_self]
      intro i _; simp [(hsim.2 i).2.le]
    dsimp only [prefP]
    rw [hall, list_reverse_finRange, List.map_map]
    rfl
  -- Splitting `prefP t₂ = (slot rings in (t₁, t₂]) * prefP t₁` for `t₁ ≤ t₂`
  have hpref_split {t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂) :
      prefP t₂ =
        ((((List.finRange ωc.1).filter fun i => decide (t₁ < ωc.2.1 i ∧ ωc.2.1 i ≤ t₂)).reverse.map
          fun i => step d l (ωc.2.2 i)).prod) * prefP t₁ := by
    have hfilt : (List.finRange ωc.1).filter (fun i => decide (ωc.2.1 i ≤ t₂)) =
        (List.finRange ωc.1).filter (fun i => decide (ωc.2.1 i ≤ t₁)) ++
        (List.finRange ωc.1).filter (fun i => decide (t₁ < ωc.2.1 i ∧ ωc.2.1 i ≤ t₂)) := by
      have hgen : ∀ (L : List (Fin ωc.1)), L.Pairwise (· < ·) →
          L.filter (fun i => decide (ωc.2.1 i ≤ t₂)) =
          L.filter (fun i => decide (ωc.2.1 i ≤ t₁)) ++
          L.filter (fun i => decide (t₁ < ωc.2.1 i ∧ ωc.2.1 i ≤ t₂)) := by
        intro L hpw; induction L with
        | nil => simp
        | cons a tl ih =>
          rcases List.pairwise_cons.mp hpw with ⟨hhead, htl⟩
          by_cases ha1 : ωc.2.1 a ≤ t₁
          · have ha2 : ωc.2.1 a ≤ t₂ := ha1.trans h12
            simp only [List.filter_cons, decide_eq_true_eq, ha1, ha2, not_lt.mpr ha1, false_and,
              decide_false, Bool.false_eq_true, ↓reduceIte, List.cons_append]
            congr 1; exact ih htl
          · have htail_gt : ∀ b ∈ tl, ¬ (ωc.2.1 b ≤ t₁) := fun b hb => by
              have hlt := hsim.1 (hhead b hb); linarith
            have hnil1 : tl.filter (fun i => decide (ωc.2.1 i ≤ t₁)) = [] := by
              rw [List.filter_eq_nil_iff]; intro b hb; simp [htail_gt b hb]
            by_cases ha2 : ωc.2.1 a ≤ t₂
            · have ha1' : t₁ < ωc.2.1 a := lt_of_not_ge ha1
              simp only [List.filter_cons, decide_eq_true_eq, ha1, ha2, ha1', and_self,
                ↓reduceIte, hnil1, List.nil_append]
              have hih := ih htl
              rw [hnil1, List.nil_append] at hih
              rw [hih]
            · simp only [List.filter_cons, decide_eq_true_eq, ha1, ha2, and_false,
                ↓reduceIte, hnil1, List.nil_append]
              have hih := ih htl
              rw [hnil1, List.nil_append] at hih
              exact hih
      exact hgen (List.finRange ωc.1) (List.pairwise_lt_finRange ωc.1)
    dsimp only [prefP]
    rw [hfilt, List.reverse_append, List.map_append, List.prod_append]
  -- Key touching-edge property on torus: if `v ∈ boxZ d R` and `step d l eT (embV z₀ v) ≠ embV z₀ v`,
  -- then `eT = embE z₀ e` for some `e ∈ touchBoxZ d R`!
  have hstep_ne_imp_embE {v : XZ d} (hv : v ∈ boxZ d R) {eT : E d l}
      (hne : step d l eT (embV d l z₀ v) ≠ embV d l z₀ v) :
      ∃ e : touchBoxZ d R, eT = embE d l z₀ e.1 := by
    have hmem : embV d l z₀ v = eT.1 ∨ embV d l z₀ v = tip eT := by
      by_contra hnot; push Not at hnot
      exact hne (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2)
    rcases hmem with h1 | h2
    · refine ⟨⟨(v, eT.2), mem_touchBoxZ_iff.mpr (Or.inl hv)⟩, ?_⟩
      exact Prod.ext h1.symm rfl
    · let u : XZ d := Function.update v eT.2 (v eT.2 - 1)
      have htipu : tipZ (u, eT.2) = v := by
        funext j; by_cases hj : j = eT.2 <;> simp [tipZ, u, hj]
      have hu_mem : (u, eT.2) ∈ touchBoxZ d R := mem_touchBoxZ_iff.mpr (Or.inr (by rwa [htipu]))
      refine ⟨⟨(u, eT.2), hu_mem⟩, Prod.ext ?_ rfl⟩
      funext j
      have htj := congrFun h2 j
      simp only [embV, embE, tip, redZ, Pi.add_apply] at htj ⊢
      by_cases hj : j = eT.2
      · subst hj; simp only [↓reduceIte, u, Function.update_self, Int.cast_sub, Int.cast_one] at htj ⊢
        linear_combination -htj
      · simp only [hj, ↓reduceIte, add_zero, u, Function.update_of_ne hj] at htj ⊢
        exact htj.symm
  have hstep_embE {v : XZ d} (hv : v ∈ boxZ d R) (e : touchBoxZ d R) :
      step d l (embE d l z₀ e.1) (embV d l z₀ v) = embV d l z₀ (stepZ e.1 v) := by
    have hbox_v : v ∈ boxZ d (R + 1) := boxZ_mono (Nat.le_succ R) hv
    have hbox_e1 : e.1.1 ∈ boxZ d (R + 1) := (Finset.mem_product.mp (Finset.mem_filter.mp e.2).1).1
    have hbox_e2 : tipZ e.1 ∈ boxZ d (R + 1) := by
      have he := mem_touchBoxZ_iff.mp e.2
      rcases he with h1 | h2
      · rw [mem_boxZ_iff] at h1 ⊢; intro j; specialize h1 j; dsimp only [tipZ]; split_ifs <;> omega
      · exact boxZ_mono (Nat.le_succ R) h2
    have hinj := embV_injOn_boxZ hL z₀
    unfold step stepZ
    rw [tip_embE]
    change Equiv.swap (embV d l z₀ e.1.1) (embV d l z₀ (tipZ e.1)) (embV d l z₀ v) =
      embV d l z₀ (Equiv.swap e.1.1 (tipZ e.1) v)
    by_cases h1 : v = e.1.1
    · subst h1; simp [Equiv.swap_apply_left]
    · by_cases h2 : v = tipZ e.1
      · subst h2; simp [Equiv.swap_apply_right]
      · have h1' : embV d l z₀ v ≠ embV d l z₀ e.1.1 := fun h => h1 (hinj hbox_v hbox_e1 h)
        have h2' : embV d l z₀ v ≠ embV d l z₀ (tipZ e.1) := fun h => h2 (hinj hbox_v hbox_e2 h)
        rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]
  -- Track `prefP (τ j) (embV z₀ x) = embV z₀ (trajSlot c x j)` whenever `trajSlot c x` stays in `boxZ d R`!
  have htraj_torus (x : XZ d) (hbox : ∀ j ≤ N, trajSlot c x j ∈ boxZ d R) :
      ∀ j ≤ N, prefP (τ j) (embV d l z₀ x) = embV d l z₀ (trajSlot c x j) := by
    intro j; induction j with
    | zero => intro _; rw [hτ0, hpref0, Equiv.Perm.one_apply]; rfl
    | succ j ih =>
      intro hj
      have hltN : j < N := by omega
      have hτ_le : τ j ≤ τ (j + 1) := by
        dsimp only [τ]; refine div_le_div_of_nonneg_right ?_ hNpos.le
        have : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
        nlinarith
      rw [hpref_split hτ_le, Equiv.Perm.mul_apply, ih (by omega)]
      set v := trajSlot c x j
      have hv_box : v ∈ boxZ d R := hbox j (by omega)
      set Lslot : List (Fin ωc.1) :=
        ((List.finRange ωc.1).filter fun i => decide (τ j < ωc.2.1 i ∧ ωc.2.1 i ≤ τ (j + 1))).reverse
      have hfix_list (w : XZ d) (hw_box : w ∈ boxZ d R) (xs : List (Fin ωc.1))
          (hnone : ∀ i ∈ xs, ∀ e : touchBoxZ d R, ωc.2.2 i ≠ embE d l z₀ e.1) :
          (xs.map fun i => step d l (ωc.2.2 i)).prod (embV d l z₀ w) = embV d l z₀ w := by
        induction xs with
        | nil => simp
        | cons a tl ihx =>
          rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply,
            ihx (fun i hi => hnone i (List.mem_cons_of_mem a hi))]
          by_contra hne
          rcases hstep_ne_imp_embE hw_box hne with ⟨e, he⟩
          exact hnone a List.mem_cons_self e he
      have hstep_eq : (Lslot.map fun i => step d l (ωc.2.2 i)).prod (embV d l z₀ v) =
          embV d l z₀ (slotPerm c ⟨j, hltN⟩ v) := by
        let flt (f : touchBoxZ d R) : Finset (Fin ωc.1) :=
          Finset.univ.filter fun i : Fin ωc.1 => ωc.2.2 i = embE d l z₀ f.1 ∧ τ j < ωc.2.1 i ∧ ωc.2.1 i ≤ τ (j + 1)
        have hflt_card (f : touchBoxZ d R) : (flt f).card = c f ⟨j, hltN⟩ := by
          dsimp only [flt, c, countsT, confCount, τ]
          congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hex : ∃ e : touchBoxZ d R, c e ⟨j, hltN⟩ = 1
        · rcases hex with ⟨e, he⟩
          rw [slotPerm_eq_stepZ_of_simple hconf.1 he]
          have hpos0 : 0 < (flt e).card := by rw [hflt_card e]; omega
          obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos0
          rcases Finset.mem_filter.mp hi₀ with ⟨_, hi₀_e, hi₀_1, hi₀_2⟩
          have hi₀_mem : i₀ ∈ Lslot := by
            simp only [Lslot, List.mem_reverse, List.mem_filter, List.mem_finRange, true_and,
              decide_eq_true_eq]
            exact ⟨hi₀_1, hi₀_2⟩
          have hi₀_uniq : ∀ i ∈ Lslot, ∀ e' : touchBoxZ d R, ωc.2.2 i = embE d l z₀ e'.1 → i = i₀ := by
            intro i hi e' he'
            simp only [Lslot, List.mem_reverse, List.mem_filter, List.mem_finRange, true_and,
              decide_eq_true_eq] at hi
            have hc1' : c e' ⟨j, hltN⟩ = 1 := by
              have hpos : 0 < c e' ⟨j, hltN⟩ := by
                rw [← hflt_card e']
                exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he', hi⟩⟩
              have hle1 : c e' ⟨j, hltN⟩ ≤ 1 :=
                (Finset.single_le_sum (f := fun f => c f ⟨j, hltN⟩) (fun _ _ => Nat.zero_le _)
                  (Finset.mem_univ e')).trans (hconf.1 ⟨j, hltN⟩)
              omega
            have he'_eq : e' = e := by
              by_contra hne
              have hsum_ge2 : 2 ≤ ∑ f : touchBoxZ d R, c f ⟨j, hltN⟩ := by
                have := Finset.sum_le_sum_of_subset (f := fun f => c f ⟨j, hltN⟩)
                  (Finset.subset_univ ({e, e'} : Finset _))
                rw [Finset.sum_pair (Ne.symm hne)] at this; omega
              have := hconf.1 ⟨j, hltN⟩; omega
            rw [he'_eq] at he'
            have hcard1 : (flt e).card = 1 := by rw [hflt_card e]; exact he
            obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
            have h1 : i ∈ ({w} : Finset (Fin ωc.1)) := hw ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, he', hi⟩
            have h2 : i₀ ∈ ({w} : Finset (Fin ωc.1)) := hw ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_e, hi₀_1, hi₀_2⟩
            simp only [Finset.mem_singleton] at h1 h2
            exact h1.trans h2.symm
          obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hi₀_mem
          have hnd : Lslot.Nodup := List.nodup_reverse.mpr ((List.nodup_finRange ωc.1).filter _)
          rw [hsplit] at hnd
          have hnot1 : i₀ ∉ l₁ := fun h => by
            have := (List.nodup_append.mp hnd).2.2 i₀ h i₀ List.mem_cons_self; exact this rfl
          have hnot2 : i₀ ∉ l₂ := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
          rw [hsplit, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
            Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
          have hfix2 : (l₂.map fun i => step d l (ωc.2.2 i)).prod (embV d l z₀ v) = embV d l z₀ v :=
            hfix_list v hv_box l₂ fun i hi e' he' => hnot2 (hi₀_uniq i (by rw [hsplit]; simp [hi]) e' he' ▸ hi)
          rw [hfix2, hi₀_e, hstep_embE hv_box e]
          have hv1_box : stepZ e.1 v ∈ boxZ d R := by
            have h1 := hbox (j + 1) hj
            simp only [trajSlot, hltN, ↓reduceDIte] at h1
            rwa [slotPerm_eq_stepZ_of_simple hconf.1 he] at h1
          exact hfix_list (stepZ e.1 v) hv1_box l₁ fun i hi e' he' =>
            hnot1 (hi₀_uniq i (by rw [hsplit]; simp [hi]) e' he' ▸ hi)
        · push Not at hex
          have hz : ∀ e : touchBoxZ d R, c e ⟨j, hltN⟩ = 0 := fun e => by
            have hle1 : c e ⟨j, hltN⟩ ≤ 1 :=
              (Finset.single_le_sum (f := fun f => c f ⟨j, hltN⟩) (fun _ _ => Nat.zero_le _)
                (Finset.mem_univ e)).trans (hconf.1 ⟨j, hltN⟩)
            have := hex e; omega
          rw [slotPerm_eq_one_of_zero hz, Equiv.Perm.one_apply]
          exact hfix_list v hv_box Lslot fun i hi e' he' => by
            simp only [Lslot, List.mem_reverse, List.mem_filter, List.mem_finRange, true_and,
              decide_eq_true_eq] at hi
            have hpos : 0 < c e' ⟨j, hltN⟩ := by
              rw [← hflt_card e']
              exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, he', hi.1, hi.2⟩⟩
            have := hz e'; omega
      rw [hstep_eq]
      simp [trajSlot, hltN, v]
  rcases hconf.2 with ⟨k, hk1, hkB, hret, hbox⟩
  have hred0 : redZ d l 0 = 0 := by funext j; simp [redZ]
  have hiter : ∀ m ≤ k, (confPerm ωc : X d l → X d l)^[m] z₀ = embV d l z₀ ((boxPerm c)^[m] 0) := by
    intro m; induction m with
    | zero => intro _; simp [embV, hred0]
    | succ m ih =>
      intro hm
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega),
        ← hprefβ, ← hτN, htraj_torus _ (hbox m (by omega)) N le_rfl, trajSlot_last_eq_boxPerm]
  have hret_torus : (confPerm ωc : X d l → X d l)^[k] z₀ = z₀ := by
    rw [hiter k le_rfl, hret]; simp [embV, hred0]
  have hmin := (len_spec d l (confPerm ωc) z₀).2.2.2
  by_contra hgt; push Not at hgt
  exact hmin k hk1 (lt_of_le_of_lt hkB hgt) hret_torus

end TorusEmbeddingAndBridge


end TothSubDust

import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.SignsAndInfluence
-- SPDX-License-Identifier: Apache-2.0

/-! Removing partners of influential primes and solving the bounded weight problem. -/

section
namespace HeckeShadow

open Module Finset

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def forbidden (n : ℕ) (P U : Finset ℕ) := P.filter fun i => n-i ∈ U ∨ i = n-i

theorem card_forbidden {n : ℕ} {P U : Finset ℕ} (hp : ∀ i ∈ P, i ≤ n) :
    (forbidden n P U).card ≤ U.card + 1 := by
  have hs : forbidden n P U ⊆ insert (n/2) (U.image (fun j => n-j)) := by
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    rcases he with h | h
    · exact mem_insert_of_mem (mem_image.mpr ⟨n-i,h,Nat.sub_sub_self (hp i hi)⟩)
    exact mem_insert.mpr (Or.inl (by omega))
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))
end
end HeckeShadow
end
section
namespace HeckeShadow

open Module Finset

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def Exact (n : ℕ) (P : Finset ℕ) (v : ℕ → V) : Prop :=
  ∃ h : ℕ → ℝ, (∀ i, 0 ≤ h i ∧ h i ≤ 3) ∧ (∀ i, i ∉ P → h i = 0) ∧
    (∀ i ∈ P, h i * h (n-i) = 0) ∧ moment P v h = moment P v (fun _ => 1)
end
end HeckeShadow
end
section
/-! A dual criterion for an exact correction with the given cap. -/

namespace HeckeShadow.Balance

open Module Finset

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def posMass (P : Finset ℕ) (v : ℕ → V) (f : Dual ℝ V) : ℝ :=
  ∑ i ∈ P, max (f (v i)) 0

theorem pos_le_mass (P : Finset ℕ) (v : ℕ → V) (f : Dual ℝ V) :
    posMass P v f ≤ mass P v f :=
  sum_le_sum fun _ _ => max_le (le_abs_self _) (abs_nonneg _)

theorem pos_identity (P : Finset ℕ) (v : ℕ → V) (f : Dual ℝ V) :
    2 * posMass P v f - mass P v f = ∑ i ∈ P, f (v i) := by
  rw [posMass,mass,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rcases le_total 0 (f (v i)) with h|h
  · rw [max_eq_left h,abs_of_nonneg h]; ring
  rw [max_eq_right h,abs_of_nonpos h]; ring

variable {P U : Finset ℕ} {v : ℕ → V}

theorem pos_norm (h : ∀ f : Dual ℝ V, mass P v f = 1 →
    posMass P v f ≤ 2 * posMass U v f + 1/3) (f : Dual ℝ V) :
    (∑ i ∈ P, f (v i)) ≤ 3 * posMass U v f := by
  by_cases hh : mass P v f ≤ 0
  · have hu : 0 ≤ posMass U v f := sum_nonneg fun _ _ => le_max_right _ _
    have ht := pos_le_mass P v f
    linarith [pos_identity P v f]
  let a := (mass P v f)⁻¹
  have hm : 0 < mass P v f := lt_of_not_ge hh
  have ha : 0 < a := inv_pos.mpr hm
  have he : mass P v (a • f) = 1 := by
    rw [mass]
    simp only [LinearMap.smul_apply,smul_eq_mul,abs_mul,abs_of_pos ha,← mul_sum]
    exact inv_mul_cancel₀ hm.ne'
  have h₁ := h _ he
  have h₂ := (pos_le_mass P v _).trans_eq he
  have h₃ : (∑ i ∈ P, (a • f) (v i)) ≤ 3 * posMass U v (a • f) := by
    linarith only [he,h₁,h₂,pos_identity P v (a • f)]
  have he' : posMass U v (a • f) = a * posMass U v f := by
    rw [posMass,posMass,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    simp [mul_max_of_nonneg _ _ ha.le]
  rw [he'] at h₃
  simp only [LinearMap.smul_apply,smul_eq_mul,← mul_sum] at h₃
  exact le_of_mul_le_mul_left (by linarith only [h₃] : a * _ ≤ a * _) ha

def linMoment (P : Finset ℕ) (v : ℕ → V) : (ℕ → ℝ) →ₗ[ℝ] V where
  toFun := moment P v
  map_add' := moment_sum
  map_smul' a b := by simp [moment,smul_sum,mul_smul]

theorem box_criterion (hu : U ⊆ P) (h : ∀ f : Dual ℝ V,
    (∑ i ∈ P, f (v i)) ≤ 3 * posMass U v f) :
    ∃ w : ℕ → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 3) ∧ (∀ i ∉ U, w i = 0) ∧
      moment P v w = moment P v (fun _ => 1) := by
  let z := fun i => if i ∈ U then (3:ℝ) else 0
  let T := linMoment P v
  let B := Set.Icc (0 : ℕ → ℝ) z
  have hc : Convex ℝ (T '' B) := (convex_Icc 0 z).linear_image T
  have ht : Continuous T := by
    change Continuous (fun w : ℕ → ℝ => ∑ i ∈ P, w i • v i)
    fun_prop
  have hk : IsCompact (T '' B) := isCompact_Icc.image ht
  have he : moment P v (fun _ => 1) ∈ T '' B := by
    by_contra hn
    obtain ⟨F,t,hb,ht⟩ := geometric_hahn_banach_closed_point hc hk.isClosed hn
    let f := F.toLinearMap
    let w i := if i ∈ U ∧ 0 ≤ f (v i) then (3:ℝ) else 0
    have hw : w ∈ B := by
      constructor
      · intro i; simp [w]; split <;> norm_num
      intro i
      simp only [w,z]
      split_ifs <;> norm_num; tauto
    have hlt : f (moment P v w) < f (moment P v (fun _ => 1)) :=
      (hb _ ⟨w,hw,rfl⟩).trans ht
    have hs : f (moment P v w) = 3*posMass U v f := by
      rw [moment_support hu (fun i _ hi => by simp [w,hi]),moment,map_sum,posMass,mul_sum]
      refine sum_congr rfl fun i hi => ?_
      simp only [map_smul,smul_eq_mul,w,hi,true_and]
      split_ifs with hf
      · rw [max_eq_left hf]
      rw [max_eq_right (not_le.mp hf).le]; ring
    rw [hs,moment,map_sum] at hlt
    simp only [one_smul] at hlt
    exact (h f).not_gt hlt
  obtain ⟨w,hw,he⟩ := he
  refine ⟨w,fun i => ⟨hw.1 i,(hw.2 i).trans ?_⟩,?_,he⟩
  · unfold z; split <;> norm_num
  intro i hi
  exact le_antisymm ((hw.2 i).trans_eq (ite_eq_right hi)) (hw.1 i)

theorem box_exists (hu : U ⊆ P) (h : ∀ f : Dual ℝ V, mass P v f = 1 →
    posMass P v f ≤ 2 * posMass U v f + 1/3) :
    ∃ w : ℕ → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 3) ∧ (∀ i ∉ U, w i = 0) ∧
      moment P v w = moment P v (fun _ => 1) :=
  box_criterion hu (pos_norm h)

theorem box_exact {n : ℕ} (hu : U ⊆ P) (hp : ∀ i ∈ U, n-i ∉ U)
    (h : ∀ f : Dual ℝ V, mass P v f = 1 →
      posMass P v f ≤ 2 * posMass U v f + 1/3) : Exact n P v := by
  obtain ⟨w,hw,hz,he⟩ := box_exists hu h
  refine ⟨w,hw,fun i hi => hz i (fun h => hi (hu h)),?_,he⟩
  intro i _
  by_cases hi : i ∈ U
  · rw [hz _ (hp i hi),mul_zero]
  rw [hz _ hi,zero_mul]

end

end HeckeShadow.Balance
end
section
/-! Only the partners of influential samples and the midpoint need a mass bound. -/

namespace HeckeShadow.Balance

open Finset Module

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P D F A : Finset ℕ} {n K : ℕ} {v : ℕ → V}

def keep (n : ℕ) (S F : Finset ℕ) := F.filter fun i => pick n S i = -1

theorem pos_balance (n : ℕ) (S F : Finset ℕ) (v : ℕ → V) (f : Dual ℝ V) :
    posMass F v f - 2 * posMass (keep n S F) v f =
      ∑ i ∈ F, pick n S i * max (f (v i)) 0 := by
  rw [posMass,posMass,keep,sum_filter,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have h : pick n S i = -1 ∨ pick n S i = 1 := by
    unfold pick ε; split_ifs <;> norm_num
  rcases h with h|h <;> norm_num [h]; ring

theorem pos_sum (v : ℕ → V) (f : Dual ℝ V) (h : Disjoint A F) :
    posMass (A ∪ F) v f = posMass A v f + posMass F v f := sum_union h

theorem cover_pos (hD : D ⊆ P) (ha : A ⊆ P \ D)
    (hF : F = (P \ D) \ A) (S : Finset ℕ) (v : ℕ → V) (f : Dual ℝ V)
    (hm : mass D v f ≤ 1/12)
    (h : ∑ i ∈ F, pick n S i * max (f (v i)) 0 ≤ 1/4) :
    posMass P v f ≤ 2 * posMass (A ∪ keep n S F) v f + 1/3 := by
  have h₁ : posMass (P \ D) v f + posMass D v f = posMass P v f := sum_sdiff hD
  have h₂ : posMass F v f + posMass A v f = posMass (P \ D) v f := hF ▸ sum_sdiff ha
  have hd : Disjoint A (keep n S F) := disjoint_left.mpr fun i hi hj => by
    have hu : i ∈ F := (mem_filter.mp hj).1
    rw [hF] at hu
    exact (mem_sdiff.mp hu).2 hi
  have hn : 0 ≤ posMass A v f := sum_nonneg fun _ _ => le_max_right _ _
  rw [pos_sum v f hd]
  linarith only [h₁,h₂,hn,(pos_le_mass D v f).trans hm,(pos_balance n S F v f).trans_le h]

theorem keep_safe (hp : ∀ i ∈ P, i ≤ n) (ha : A ⊆ P \ D)
    (hd : ∀ i ∈ P \ D, n-i ∉ A) (hne : ∀ i ∈ P \ D, i ≠ n-i)
    (hF : F = (P \ D) \ A) (S : Finset ℕ) :
    A ∪ keep n S F ⊆ P ∧ ∀ i ∈ A ∪ keep n S F, n-i ∉ A ∪ keep n S F := by
  have ht : A ∪ keep n S F ⊆ P \ D := union_subset ha
    ((show keep n S F ⊆ F from filter_subset _ _).trans (by rw [hF]; exact sdiff_subset))
  refine ⟨ht.trans sdiff_subset,fun i hi hj => ?_⟩
  have hip := (mem_sdiff.mp (ht hi)).1
  have hni := hd i (ht hi)
  have hnj := hd (n-i) (ht hj)
  rw [Nat.sub_sub_self (hp i hip)] at hnj
  have hi' := (mem_filter.mp ((mem_union.mp hi).resolve_left hnj)).2
  have hj' := (mem_filter.mp ((mem_union.mp hj).resolve_left hni)).2
  have he := hne _ (ht hi)
  rw [pick_opp (hp _ hip) he,hi'] at hj'
  norm_num at hj'

theorem small_partners [FiniteDimensional ℝ V] (hp : ∀ i ∈ P, i ≤ n) (hK : 0 < K)
    (hr : 64 * finrank ℝ V ≤ K)
    (hm : ∀ f : Dual ℝ V, mass P v f = 1 →
      mass (forbidden n P (influential P v K)) v f ≤ 1/12) : Exact n P v := by
  let B := influential P v K
  let D := forbidden n P B
  let A := B \ D
  let F := (P \ D) \ A
  have hD : D ⊆ P := filter_subset _ _
  have ha : A ⊆ P \ D := sdiff_subset_sdiff inf_sub (Subset.refl _)
  have hs : F ⊆ P := sdiff_subset.trans sdiff_subset
  have hd (i) (hi : i ∈ P \ D) : n-i ∉ B ∧ i ≠ n-i := by
    obtain ⟨hi,h⟩ := mem_sdiff.mp hi
    exact not_or.mp fun he => h (mem_filter.mpr ⟨hi,he⟩)
  have hl (i) (hi : i ∈ F) : i ∉ B :=
    fun h => (mem_sdiff.mp hi).2 (mem_sdiff.mpr ⟨h,(mem_sdiff.mp (mem_sdiff.mp hi).1).2⟩)
  obtain ⟨S,hS⟩ := select hK hr (fun i hi => hp i (hs hi))
    (fun i hi => (hd _ (mem_sdiff.mp hi).1).2) hs hl
  obtain ⟨hu,hu'⟩ := keep_safe hp ha
    (fun i hi => fun h => (hd i hi).1 (mem_sdiff.mp h).1) (fun i hi => (hd i hi).2)
    (show F = _ from rfl) S
  exact box_exact hu hu' fun f hf => cover_pos hD ha rfl S v f (hm f hf) (hS f hf)

end

end HeckeShadow.Balance
end

import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.OverlapCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from BoxControl in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


section

/-!
A quantitative shell bound, uniform over the residue classes of a fixed rational modulus.
-/

open Finset Filter NumberField
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace NineCM.Supply

open Residue Cell Real NineCM.Field
open scoped Topology

def bulk (m T : ℕ) (x : Residue.Ring m) := part (res m) (box3 T) x

def padCost (m T D : ℕ) : ℝ := 75000 * (T:ℝ)^5 * ((D:ℝ)+m)

lemma padCost_nonneg (m T D : ℕ) : 0 ≤ padCost m T D := by unfold padCost; positivity

lemma res_period (m : ℕ) (g : Residue.Ring m) : m • g = 0 := by
  have h : (m : Residue.Ring m) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (modulus m))]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [nsmul_eq_mul,h,zero_mul]

lemma bulk_error {m : ℕ} [NeZero m] (T : ℕ) (x : Residue.Ring m) :
    |((bulk m T x).card:ℝ) - share m T| ≤ 24 * (2*(T:ℝ)+1)^5 * m := by
  let _ : Finite (Residue.Ring m) := Residue.finite m
  let _ : Fintype (Residue.Ring m) := Fintype.ofFinite _
  let f := fun y : Residue.Ring m => if y=x then (1:ℝ) else 0
  have hf (y) : |f y| ≤ 1 := by unfold f; split <;> norm_num
  have h := Sieve.box_period_mean (res m) (res_onto _) (NeZero.pos m) (res_period m) T f hf
  have e : (∑ y ∈ box3 T, f (res m y)) = ((bulk m T x).card:ℝ) := by
    have h' : ((bulk m T x).card:ℝ) = ∑ _ ∈ bulk m T x, (1:ℝ) := by simp
    rw [h',bulk,part,sum_filter]
  have k : (𝔼 g, f g) = 1/(m:ℝ)^6 := by
    rw [expect_eq_sum_div_card,card_univ,← Nat.card_eq_fintype_card,ring_card,Nat.cast_pow]
    simp [f]
  rw [e,k,mul_one,← mul_div_assoc,mul_one] at h
  exact h

lemma bulk_dif {m T D : ℕ} (hT : 0 < T) (hD : D ≤ T) (x : Residue.Ring m) :
    ((bulk m (T+D) x).card:ℝ) - (bulk m (T-D) x).card ≤ 75000 * (T:ℝ)^5 * D := by
  have hb : box3 ((T-D:ℕ):ℝ) ⊆ box3 ((T+D:ℕ):ℝ) := cube_subset (by omega)
  have he : bulk m (T-D) x ⊆ bulk m (T+D) x := filter_subset_filter _ hb
  have he' : bulk m (T+D) x \ bulk m (T-D) x ⊆
      box3 ((T+D:ℕ):ℝ) \ box3 ((T-D:ℕ):ℝ) := by
    intro y hy
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hy
    obtain ⟨hc,hd⟩ := mem_filter.mp ha
    exact mem_sdiff.mpr ⟨hc,fun hx => hb (mem_filter.mpr ⟨hx,hd⟩)⟩
  have h := Nat.cast_le (α := ℝ) |>.mpr (card_le_card he')
  rw [card_sdiff_of_subset he,card_sdiff_of_subset hb,
    Nat.cast_sub (card_le_card he), Nat.cast_sub (card_le_card hb)] at h
  have hl := cube_loss (T+D) (2*D)
  rw [show T+D-2*D = T-D by omega] at hl
  have bd := h.trans hl
  refine bd.trans ?_
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have h1 : 1 ≤ (T:ℝ) := by exact_mod_cast hT
  have h2 : (D:ℝ) ≤ T := by exact_mod_cast hD
  have hk := pow_le_pow_left₀ (show 0 ≤ 2*((T:ℝ)+D)+1 by positivity)
    (show 2*((T:ℝ)+D)+1 ≤ 5*T by linarith) 5
  linarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) D)]

theorem bulk_upper {m T D : ℕ} [NeZero m] (hT : 0 < T) (hD : D ≤ T) (x : Residue.Ring m) :
    ((bulk m (T+D) x).card:ℝ) ≤ share m T + padCost m T D := by
  have h := bulk_dif hT hD x
  have hs : bulk m (T-D) x ⊆ bulk m T x := filter_subset_filter _ (cube_subset (Nat.sub_le _ _))
  have h₁ := (le_abs_self _).trans (bulk_error T x)
  have ht : 1 ≤ (T:ℝ) := by exact_mod_cast hT
  have hk := pow_le_pow_left₀ (show 0 ≤ 2*(T:ℝ)+1 by positivity)
    (show 2*(T:ℝ)+1 ≤ 5*T by linarith) 5
  have he : ((bulk m (T-D) x).card:ℝ) ≤ (bulk m T x).card := Nat.cast_le.mpr (card_le_card hs)
  unfold padCost
  linarith only [h,h₁,he,mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) m)]

end NineCM.Supply

end
end

section

/-!
The boundary for the enlarged cube is negligible on the scale of a pair of primes.
-/

open Finset Filter NumberField
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace NineCM.Supply

open Real Asymptotics
open scoped Topology

def pad (η : ℝ) (T : ℕ) : ℕ := ⌈(T:ℝ)^(1-2*η)⌉₊

theorem pad_le {η : ℝ} (hη : 0 < η) {T : ℕ} (ht : 0 < T) : pad η T ≤ T := by
  apply Nat.ceil_le.mpr
  have ht' : 1 ≤ (T:ℝ) := by exact_mod_cast ht
  exact (rpow_le_rpow_of_exponent_le ht' (show 1-2*η ≤ 1 by linarith)).trans_eq (rpow_one _)

lemma pad_log {η : ℝ} (hη : 0 < η) (m : ℕ) :
    Tendsto (fun T : ℕ => ((pad η T:ℝ)+m) * (log T)^2 / T) atTop (𝓝 0) := by
  have hf := tendsto_natCast_atTop_atTop (R := ℝ)
  have ha := ((isLittleO_log_rpow_rpow_atTop (2:ℝ) (show 0 < 2*η by positivity)).tendsto_div_nhds_zero).comp hf
  have hb := ((Real.isLittleO_pow_log_id_atTop (n:=2)).tendsto_div_nhds_zero.comp hf).const_mul (1+(m:ℝ))
  have hu := ha.add hb
  rw [mul_zero,add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards with T
    positivity
  filter_upwards [eventually_gt_atTop 1] with T ht
  have ht' : 0 < (T:ℝ) := by positivity
  have hc : (pad η T:ℝ) < (T:ℝ) / (T:ℝ)^(2*η) + 1 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ (T:ℝ)^(1-2*η) by positivity)
    rw [pad,rpow_sub ht',rpow_one]
    rw [rpow_sub ht', rpow_one] at h
    exact h
  simp only [Function.comp_apply,id_eq,rpow_two]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add_left hc.le (m:ℝ)) (sq_nonneg (log T))) ht'.le).trans_eq ?_
  field_simp
  ring

lemma rate_zero (m : ℕ) : Tendsto (fun T : ℕ => rate m T) atTop (𝓝 0) :=
  (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop _

lemma budget_limit {m : ℕ} (hm : 0 < m) :
    Tendsto (fun T : ℕ => budget m T * log T ^ 2 / (T:ℝ)^6) atTop
      (𝓝 (constant m ^ 2 * (64 / (m:ℝ)^6))) := by
  have h := (scale_volume.div_const ((m:ℝ)^6)).const_mul (constant m ^ 2)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with T ht
  have hl := log_pos (show 1 < (T:ℝ) by exact_mod_cast ht)
  unfold budget share rate
  field_simp

theorem boundary_limit {η : ℝ} (hη : 0 < η) {m : ℕ} (hm : 0 < m) :
    Tendsto (fun T : ℕ => 2 * (rate m T ^ 2 + 1) * padCost m T (pad η T) / budget m T)
      atTop (𝓝 0) := by
  have hg := (((rate_zero m).pow 2).add_const 1).const_mul 2
  have hp : 0 < constant m ^ 2 * (64 / (m:ℝ)^6) := by
    have := constant_pos hm
    positivity
  have h := (hg.mul ((pad_log hη m).const_mul 75000)).div (budget_limit hm) hp.ne'
  rw [mul_zero, mul_zero, zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with T ht
  have hl := log_pos (show 1 < (T:ℝ) by exact_mod_cast ht)
  have hb := budget_pos hm ht
  simp only [Pi.div_apply]
  unfold padCost
  field_simp

end NineCM.Supply

end
end

section

/-!
The prime and reference samples and their comparison on every invertible residue class.
-/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace NineCM.Supply

open Fejer Net Residue Cell Edge
open scoped Topology

variable {m N T : ℕ} {H : Type} [CommGroup H] {t η : ℝ}

def supportSet (m : ℕ) [Fintype (Residue.Ring m)] := univ.filter (IsUnit : Residue.Ring m → Prop)

lemma in_support [Fintype (Residue.Ring m)] {x : Residue.Ring m} :
    x ∈ supportSet m ↔ IsUnit x := by simp [supportSet]

def outer (m R : ℕ) := (box3 R).filter fun y => IsUnit (res m y)

lemma outer_mem {R : ℕ} {y : Triple} :
    y ∈ outer m R ↔ ‖y‖ ≤ (R:ℝ) ∧ IsUnit (res m y) := by
  simp only [outer,mem_filter,box_mem]

lemma outer_part [DecidableEq (Residue.Ring m)] (R : ℕ) {x : Residue.Ring m} (hx : IsUnit x) :
    Cell.part (res m) (outer m R) x = bulk m R x := by
  ext y
  simp only [bulk,Cell.part,mem_filter,outer]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hx⟩,h.2⟩⟩

variable [NeZero N]

def actual (t η : ℝ) (z : Triple) (q : Expo →* H) (T : ℕ) (hn : m ∣ N) :
    Trial (Residue.Ring m) H N where
  P := primeBox T
  J := outer m (T+pad η T)
  U := pool3 t η T
  z := z
  c := rate m T
  label := poolLabel q
  π := Residue.project hn

lemma actual_r (z : Triple) (q : Expo →* H) (hn : m ∣ N) :
    (actual t η z q T hn).r = res m := project_comp hn

variable [NeZero m] [Fintype (Residue.Ring m)] [DecidableEq (Residue.Ring m)]

omit [Fintype (Residue.Ring m)] in
lemma per_class {a v : ℝ} (ha : 0 < a) (hv : 0 < v) {x : Residue.Ring m} (hx : IsUnit x) :
    ∀ᶠ T : ℕ in atTop,
      (1-a/3)*budget m T ≤ rate m T * (Cell.part (res m) (primeBox T) x).card ∧
      rate m T^2 * (Cell.part (res m) (primeBox T) x).card ≤ v*budget m T := by
  have hm := NeZero.pos m
  have hr := cut_relative hm hx
  have he : ∀ T, ((Cell.part (res m) (primeBox T) x).card:ℝ) /
      (rate m T * share m T) = ((@Cell.part _ (Classical.typeDecidableEq _) (res m) (primeBox T) x).card:ℝ) /
        (rate m T * share m T) := by
    intro T
    exact congrArg (fun d : DecidableEq (Residue.Ring m) =>
      ((@Cell.part _ d (res m) (primeBox T) x).card:ℝ) / (rate m T * share m T))
      (Subsingleton.elim _ _)
  have hr : Tendsto (fun T : ℕ => ((Cell.part (res m) (primeBox T) x).card:ℝ) /
      (rate m T * share m T)) atTop (𝓝 1) := hr.congr (fun T => (he T).symm)
  filter_upwards [eventually_gt_atTop 1, hr.eventually (lt_mem_nhds (show 1-a/3 < 1 by linarith)),
    hr.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)),
    (rate_zero m).eventually (gt_mem_nhds (show 0 < v/2 by positivity))] with T ht h1 h2 hv'
  have hp := rate_pos hm ht
  have hs := share_pos hm T
  have h := (lt_div_iff₀ (mul_pos hp hs)).mp h1
  have j := (div_lt_iff₀ (mul_pos hp hs)).mp h2
  change rate m T < v/2 at hv'
  unfold budget
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h.le hp.le]
  · have hj : ((Cell.part (res m) (primeBox T) x).card:ℝ) ≤ v * share m T := by
      linarith only [j, mul_le_mul_of_nonneg_right hv'.le hs.le]
    linarith only [mul_le_mul_of_nonneg_left hj (sq_nonneg (rate m T))]

theorem actual_counts (hη : 0 < η) {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (hva : v ≤ a/3)
    (t : ℝ) (z : Triple) (q : Expo →* H) :
    ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N] (hn : m ∣ N),
      Counts (actual t η z q T hn) (supportSet m) a (budget m T) v (padCost m T (pad η T)) := by
  have hm := NeZero.pos m
  have hh := (supportSet m).eventually_all.mpr fun _ hx => per_class ha hv (in_support.mp hx)
  filter_upwards [hh,eventually_gt_atTop 1,(boundary_limit hη hm).eventually
    (gt_mem_nhds hv)] with T hp ht h N _ hn
  have hc := budget_pos hm ht
  have hb := (div_lt_iff₀ hc).mp h
  have hδ := padCost_nonneg m T (pad η T)
  constructor
  · rw [actual_r]
    exact fun x hx => (hp x hx).1
  · rw [actual_r]
    intro x hx
    change rate m T ^ 2 * (Cell.part (res m) (outer m (T+pad η T)) x).card ≤ _
    rw [outer_part _ (in_support.mp hx)]
    have ht' : 0 < T := by omega
    have hbul := bulk_upper ht' (pad_le hη ht') x
    unfold budget at hc hb ⊢
    linarith only [mul_le_mul_of_nonneg_left hbul (sq_nonneg (rate m T)), hb, hδ,
      mul_nonneg (sq_nonneg (rate m T)) hδ, mul_le_mul_of_nonneg_right hva hc.le]
  · rw [actual_r]
    exact fun x hx => (hp x hx).2
  · exact hb.le
  · exact hδ

end NineCM.Supply

end
end

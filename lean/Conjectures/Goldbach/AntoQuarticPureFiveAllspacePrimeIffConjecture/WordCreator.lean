import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.WordLengths
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.LowPowers
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-!
Vector-valued row creation and annihilation. We use the row conventions of
Seven.Part004 (@zhengjieji, Apache-2.0), with an arbitrary real Hilbert
space on every row, and work with the unnormalized operators.
-/

namespace Quartic5.Creation
open Finset Function Seven
open scoped Classical BigOperators InnerProductSpace
noncomputable section

variable {P E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (F : P → Type*) [∀ p, AddCommGroup (F p)] [Fintype P] [∀ p, Fintype (F p)]

abbrev Rows (F : P → Type*) [∀ p, AddCommGroup (F p)] (E : Type*) :=
  PiLp 2 (fun _ : SieveRow F => E)

abbrev Letter (p : P) := {χ : AddChar (F p) ℂ // χ ≠ 0}

def Height (u : Rows F E) (n : ℕ) : Prop := ∀ y, u y ≠ 0 → (rowActive F y).card ≤ n

def atBase (p : P) (u : Rows F E) : Rows F E :=
  WithLp.toLp 2 fun y => u (update y p 0)

def atMean (p : P) (u : Rows F E) : Rows F E :=
  WithLp.toLp 2 fun y => (Fintype.card (F p):ℝ)⁻¹ •
    ∑ χ : AddChar (F p) ℂ, u (update y p χ)

def up (p : P) : Rows F E →ₗ[ℝ] Rows F E where
  toFun u := WithLp.toLp 2 fun y => if y p = 0 then 0 else
    (-sieveW F p) • u (update y p 0)
  map_add' u v := by
    apply PiLp.ext; intro y
    simp only [PiLp.add_apply]
    split <;> simp [smul_add]
  map_smul' r u := by
    apply PiLp.ext; intro y
    simp only [PiLp.smul_apply,RingHom.id_apply]
    split <;> simp [smul_comm r]

def down (p : P) : Rows F E →ₗ[ℝ] Rows F E where
  toFun u := WithLp.toLp 2 fun y => if y p = 0 then
    (-sieveW F p) • ∑ χ : Letter F p, u (update y p χ.val) else 0
  map_add' u v := by
    apply PiLp.ext; intro y
    simp only [PiLp.add_apply]
    split <;> simp [sum_add_distrib,smul_add]
  map_smul' r u := by
    apply PiLp.ext; intro y
    simp only [PiLp.smul_apply,RingHom.id_apply]
    split <;> simp [← smul_sum,smul_comm r (sieveW F p)]

def create : Rows F E →ₗ[ℝ] Rows F E := ∑ p, up F p
def lower : Rows F E →ₗ[ℝ] Rows F E := ∑ p, down F p

variable {u v : Rows F E} {n m : ℕ}

omit [Fintype P] [∀ p, Fintype (F p)] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem base_apply (p : P) (u : Rows F E) (y : SieveRow F) :
    atBase F p u y = u (update y p 0) := rfl

omit [Fintype P] in
theorem mean_apply (p : P) (u : Rows F E) (y : SieveRow F) :
    atMean F p u y = (Fintype.card (F p):ℝ)⁻¹ •
      ∑ χ : AddChar (F p) ℂ, u (update y p χ) := rfl

omit [Fintype P] in
theorem up_apply (p : P) (u : Rows F E) (y : SieveRow F) :
    up F p u y = if y p = 0 then 0 else (-sieveW F p) • u (update y p 0) := rfl

omit [Fintype P] in
theorem down_apply (p : P) (u : Rows F E) (y : SieveRow F) :
    down F p u y = if y p = 0 then
      (-sieveW F p) • ∑ χ : Letter F p, u (update y p χ.val) else 0 := rfl

theorem create_at (u : Rows F E) : create F u = ∑ p, up F p u := by
  rw [create,LinearMap.sum_apply]

theorem lower_at (u : Rows F E) : lower F u = ∑ p, down F p u := by
  rw [lower,LinearMap.sum_apply]

theorem create_apply (u : Rows F E) (y : SieveRow F) :
    create F u y = ∑ p ∈ rowActive F y, (-sieveW F p) • u (update y p 0) := by
  rw [create_at,WithLp.ofLp_sum,Finset.sum_apply,rowActive,sum_filter]
  exact sum_congr rfl fun p _ => by simp [up_apply]

theorem swap_active (p : P) (f : SieveRow F → ℝ) :
    (∑ y, if y p = 0 then 0 else f y) =
      ∑ y, if y p = 0 then ∑ χ : Letter F p, f (update y p χ.val) else 0 := by
  have hh := row_sum_swap F p (fun y χ => if χ = 0 then if y p = 0 then 0 else f y else 0)
  simp only [update_self,Finset.sum_ite_eq',mem_univ,ite_true] at hh
  rw [← hh]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : y p = 0
  · simp only [hy,ite_true]
    rw [← sum_subtype (p := fun χ : AddChar (F p) ℂ => χ ≠ 0)
      (F:=inferInstance) (univ.erase 0) (by simp) (fun χ => f (update y p χ))]
    rw [show univ.erase (0:AddChar (F p) ℂ) = univ.filter (fun χ => χ ≠ 0) by ext; simp,
      sum_filter]
    simp
  · simp [hy]

theorem adjoint_at (p : P) (u v : Rows F E) :
    ⟪up F p u,v⟫_ℝ = ⟪u,down F p v⟫_ℝ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  have hh := swap_active F p (fun y => -sieveW F p * ⟪u (update y p 0),v y⟫_ℝ)
  apply Eq.trans _ (hh.trans _)
  · refine sum_congr rfl fun y _ => ?_
    rw [up_apply]
    split <;> simp [real_inner_smul_left]
  · refine sum_congr rfl fun y _ => ?_
    rw [down_apply]
    by_cases hy : y p = 0
    · simp only [hy,ite_true,real_inner_smul_right,inner_sum,mul_sum,update_idem]
      rw [show update y p 0 = y by rw [← hy,update_eq_self]]
    · simp [hy]

theorem adjoint (u v : Rows F E) : ⟪create F u,v⟫_ℝ = ⟪u,lower F v⟫_ℝ := by
  rw [create_at,lower_at,sum_inner,inner_sum]
  exact sum_congr rfl fun p _ => adjoint_at F p u v

omit [Fintype P] in
theorem commute {p q : P} (hp : p ≠ q) (u : Rows F E) :
    down F p (up F q u) = up F q (down F p u) := by
  apply PiLp.ext; intro y
  simp only [down_apply,up_apply,update_of_ne hp,update_of_ne hp.symm]
  by_cases hy : y p = 0 <;> by_cases hz : y q = 0 <;>
    simp [hy,hz,update_comm hp,← smul_sum,smul_comm (sieveW F p) (sieveW F q)]


omit [Fintype P] [∀ p, Fintype (F p)] in
theorem restore (p : P) {y : SieveRow F} (h : y p = 0) : update y p 0 = y :=
  by rw [← h,update_eq_self]

omit [∀ p, Fintype (F p)] in
theorem base_active {p : P} (y : SieveRow F) (h : y p ≠ 0) :
    (rowActive F y).card = (rowActive F (update y p 0)).card + 1 := by
  have he : rowActive F y = insert p (rowActive F (update y p 0)) := by
    ext q
    by_cases hq : q = p
    · subst q; simp [mem_active,h]
    · simp [mem_active,hq]
  rw [he,card_insert_of_notMem (by simp [mem_active])]

omit [∀ p, Fintype (F p)] [InnerProductSpace ℝ E] in
theorem Height.mono {u : Rows F E} (hu : Height F u n) (hn : n ≤ m) : Height F u m :=
  fun y hy => (hu y hy).trans hn

omit [∀ p, Fintype (F p)] [InnerProductSpace ℝ E] in
theorem Height.sub (hu : Height F u n) (hv : Height F v n) : Height F (u-v) n := by
  intro y hy
  by_cases h : u y = 0
  · by_cases h' : v y = 0
    · simp [h,h'] at hy
    exact hv y h'
  exact hu y h

omit [∀ p, Fintype (F p)] in
theorem Height.smul (hu : Height F u n) (a : ℝ) : Height F (a • u) n := by
  intro y hy
  exact hu y (fun h => hy (by simp [h]))

theorem height_create (hu : Height F u n) : Height F (create F u) (n+1) := by
  intro y hy
  rw [create_apply] at hy
  by_contra! he
  refine hy (sum_eq_zero fun p hp => ?_)
  have ha := base_active F y ((mem_active F _ p).mp hp)
  have hz : u (update y p 0) = 0 := by
    by_contra hn
    have hh := hu _ hn
    omega
  rw [hz,smul_zero]

theorem height_lower (hu : Height F u n) : Height F (lower F u) n := by
  intro y hy
  rw [lower_at,WithLp.ofLp_sum,Finset.sum_apply] at hy
  by_contra! he
  refine hy (sum_eq_zero fun p _ => ?_)
  rw [down_apply]
  by_cases h : y p = 0
  · simp only [h,ite_true]
    suffices ∀ χ : Letter F p, u (update y p χ.val) = 0 by simp [this]
    intro χ
    by_contra hχ
    have hh := hu _ hχ
    have ha := base_active F (p:=p) (update y p χ.val) (by simp [χ.property])
    rw [update_idem,restore F p h] at ha
    omega
  · simp [h]

variable [∀ p, Nontrivial (F p)]

omit [Fintype P] in
theorem down_up_apply (p : P) (u : Rows F E) (y : SieveRow F) :
    down F p (up F p u) y = if y p = 0 then sieveW F p • u y else 0 := by
  rw [down_apply]
  split
  · rename_i hy
    simp only [up_apply,update_self,show ∀ χ : Letter F p, χ.val ≠ 0 from fun χ => χ.property,ite_false,update_idem,restore F p hy,
      sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,sieve_card,smul_smul]
    rw [show -sieveW F p * (((Fintype.card (F p):ℝ)-1) * -sieveW F p) =
      sieveW F p by linarith only [sieve_weight_id F p]]
  · rfl

def used (u : Rows F E) : Rows F E := WithLp.toLp 2 fun y => usedMass F y • u y

def defect (u : Rows F E) : Rows F E := used F u + ∑ p, up F p (down F p u)

omit [∀ p, Nontrivial (F p)] in
theorem used_apply (u : Rows F E) (y : SieveRow F) : used F u y = usedMass F y • u y :=
  rfl

omit [∀ p, Nontrivial (F p)] in
theorem diagonal (u : Rows F E) :
    lower F (create F u) - create F (lower F u) =
      ∑ p, (down F p (up F p u) - up F p (down F p u)) := by
  rw [lower_at,lower_at,create_at,map_sum,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [map_sum,create_at,← sum_sub_distrib,sum_eq_single p]
  · exact fun q _ hq => sub_eq_zero.mpr (commute F hq.symm u)
  · simp

theorem commutator (u : Rows F E) :
    lower F (create F u) = create F (lower F u) + sieveB F • u - defect F u := by
  have hh : ∑ p, down F p (up F p u) = sieveB F • u - used F u := by
    apply PiLp.ext; intro y
    simp only [WithLp.ofLp_sum,Finset.sum_apply,down_up_apply,PiLp.sub_apply,PiLp.smul_apply,
      used_apply,sieveB,usedMass,rowActive,sum_filter,Finset.sum_smul,←sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    by_cases hy : y p = 0 <;> simp [hy]
  have he := diagonal F u
  rw [sum_sub_distrib,hh] at he
  rw [← sub_add_cancel (lower F (create F u)) (create F (lower F u)),he,defect]
  abel

omit [∀ p, Nontrivial (F p)] in
theorem creation_defect (u : Rows F E) :
    sieveB F • u = create F u + used F u + ∑ p, sieveW F p • atBase F p u := by
  apply PiLp.ext; intro y
  simp only [WithLp.ofLp_sum,Finset.sum_apply,PiLp.add_apply,PiLp.smul_apply,create_apply,
    used_apply,sieveB,usedMass,rowActive,sum_filter,Finset.sum_smul,base_apply,←sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases hy : y p = 0 <;> simp [hy,restore F p]

omit [Fintype P] [∀ p, Nontrivial (F p)] [∀ p, Fintype (F p)]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem base_constant (p : P) (u : Rows F E) (y : SieveRow F) (v : AddChar (F p) ℂ) :
    atBase F p u (update y p v) = atBase F p u y := by simp [base_apply]

omit [Fintype P] [∀ p, Nontrivial (F p)] in
theorem mean_constant (p : P) (u : Rows F E) (y : SieveRow F) (v : AddChar (F p) ℂ) :
    atMean F p u (update y p v) = atMean F p u y := by simp [mean_apply]

end
end Quartic5.Creation

end

section

/-!
Bounds for the diagonal term in the commutator. The diagonal term
involving two operators is estimated by duality, with a square root
loss in the maximum local weight.
-/

namespace Quartic5.Creation
open Finset Function Seven
open scoped Classical BigOperators InnerProductSpace
noncomputable section

variable {P E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (F : P → Type*) [∀ p, AddCommGroup (F p)] [Fintype P] [∀ p, Fintype (F p)]

variable {u v : Rows F E} {n : ℕ} {s a b : ℝ}

omit [InnerProductSpace ℝ E] in
theorem square_sum {ι : Type*} (I : Finset ι) (g : ι → E) :
    ‖∑ i ∈ I, g i‖^2 ≤ (I.card:ℝ) * ∑ i ∈ I, ‖g i‖^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sq_sum_le_card_mul_sum_sq (f:=fun i => ‖g i‖))

omit [InnerProductSpace ℝ E] in
theorem rows_sq (u : Rows F E) : ‖u‖^2 = ∑ y, ‖u y‖^2 :=
  PiLp.norm_sq_eq_of_L2 _ u

theorem create_split (u : Rows F E) (y : SieveRow F) :
    create F u y = ∑ p ∈ rowActive F y, up F p u y := by
  rw [create_apply]
  refine sum_congr rfl fun p hp => ?_
  rw [up_apply,ite_eq_right ((mem_active F y p).mp hp)]

omit [InnerProductSpace ℝ E] in
theorem square_local {x : Rows F E} (hu : Height F x n)
    (g : P → SieveRow F → E)
    (h : ∀ y, x y = ∑ p ∈ rowActive F y, g p y) :
    ‖x‖^2 ≤ (n:ℝ) * ∑ p, ∑ y, ‖g p y‖^2 := by
  rw [rows_sq,sum_comm,mul_sum]
  refine sum_le_sum fun y _ => ?_
  by_cases hz : x y = 0
  · rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  rw [h]
  apply (square_sum _ _).trans
  exact mul_le_mul (by exact_mod_cast hu y hz)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

omit [InnerProductSpace ℝ E] in
theorem used_height {W : ℝ} (hw : 0 ≤ W) (hW : ∀ p, sieveW F p ≤ W)
    (hu : Height F u n) (y : SieveRow F) (hy : u y ≠ 0) :
    usedMass F y ≤ n*W := by
  rw [usedMass]
  apply (sum_le_sum fun i _ => hW i).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu y hy) hw

variable [∀ p, Nontrivial (F p)]

theorem used_nn (y : SieveRow F) : 0 ≤ usedMass F y :=
  sum_nonneg fun i _ => (sieve_w_pos F i).le

theorem used_bound (ha : 0 ≤ a) (h : ∀ y, u y ≠ 0 → usedMass F y ≤ a) :
    ‖used F u‖ ≤ a * ‖u‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [rows_sq,mul_pow,rows_sq F u,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [used_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (used_nn F _),mul_pow]
  by_cases hz : u y = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (used_nn F y) (h y hz) 2) (sq_nonneg _)

theorem up_square (p : P) (u : Rows F E) : ‖up F p u‖^2 ≤ sieveW F p * ‖u‖^2 := by
  rw [← real_inner_self_eq_norm_sq,adjoint_at,PiLp.inner_apply,rows_sq F u,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [down_up_apply]
  split
  · rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
  · rw [inner_zero_right]
    exact mul_nonneg (sieve_w_pos F _).le (sq_nonneg _)

theorem create_square (hu : Height F u n) :
    ‖create F u‖^2 ≤ (n+1:ℝ) * sieveB F * ‖u‖^2 := by
  have hh := square_local F (height_create F hu) (fun p y => up F p u y) (create_split F u)
  simp only [← rows_sq,Nat.cast_succ] at hh
  apply hh.trans
  rw [mul_assoc,sieveB,sum_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => up_square F p u) (by positivity)

theorem down_square (p : P) (u : Rows F E) :
    ‖down F p u‖^2 ≤ ∑ y, if y p = 0 then 0 else sieveW F p * ‖u y‖^2 := by
  rw [rows_sq,swap_active F p (fun y => sieveW F p * ‖u y‖^2)]
  refine sum_le_sum fun y _ => ?_
  rw [down_apply]
  by_cases hy : y p = 0
  · simp only [hy,ite_true,norm_smul,neg_sq,Real.norm_eq_abs,mul_pow,sq_abs,← mul_sum]
    apply (mul_le_mul_of_nonneg_left (square_sum _ _) (sq_nonneg (sieveW F p))).trans
    rw [card_univ,sieve_card,← mul_assoc,mul_comm ((sieveW F p)^2),sieve_weight_id]
  · simp [hy]

theorem sum_down_square (h : ∀ y, u y ≠ 0 → usedMass F y ≤ a) :
    ∑ p, ‖down F p u‖^2 ≤ a * ‖u‖^2 := by
  apply (sum_le_sum (s:=univ) fun p _ => down_square F p u).trans
  rw [sum_comm,rows_sq,mul_sum]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : u y = 0
  · simp [hy]
  have hh := mul_le_mul_of_nonneg_right (h y hy) (sq_nonneg ‖u y‖)
  simpa only [usedMass,rowActive,sum_mul,sum_filter,ite_not,ite_mul,zero_mul] using hh

theorem sum_down_square_all (u : Rows F E) :
    ∑ p, ‖down F p u‖^2 ≤ sieveB F * ‖u‖^2 := by
  refine sum_down_square F ?_
  intro y _
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => (sieve_w_pos F p).le


theorem diagonal_estimate (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hb' : a*sieveB F ≤ b^2) (h : ∀ y, u y ≠ 0 → usedMass F y ≤ a) (v : Rows F E) :
    ⟪∑ p, up F p (down F p u),v⟫_ℝ ≤ b*‖u‖*‖v‖ := by
  rw [sum_inner]
  apply (sum_le_sum fun p _ => (adjoint_at F p _ _).le.trans (real_inner_le_norm _ _)).trans
  apply le_of_sq_le_sq _ (by positivity)
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  apply (mul_le_mul (sum_down_square F h) (sum_down_square_all F v)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans
  calc
    _ = a*sieveB F * (‖u‖^2 * ‖v‖^2) := by ring
    _ ≤ b^2 * (‖u‖^2 * ‖v‖^2) := mul_le_mul_of_nonneg_right hb' (by positivity)
    _ = _ := by ring

theorem defect_estimate (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hb' : a*sieveB F ≤ b^2) (h : ∀ y, u y ≠ 0 → usedMass F y ≤ a) :
    ‖defect F u‖ ≤ (a+b)*‖u‖ := by
  rw [defect,add_mul]
  refine (norm_add_le _ _).trans (add_le_add (used_bound F ha h) ?_)
  let z := ∑ p, up F p (down F p u)
  by_cases hz : z = 0
  · change ‖z‖ ≤ _
    rw [hz,norm_zero]; positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  simpa only [z,real_inner_self_eq_norm_sq,pow_two] using diagonal_estimate F ha hb hb' h z

theorem create_bound (hu : Height F u n) (hs : 0 ≤ s) (h : (n+1:ℝ)*sieveB F ≤ s^2) :
    ‖create F u‖ ≤ s * ‖u‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (create_square F hu).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))

end
end Quartic5.Creation

end

section

/-!
Divided powers of the creation operator. On short rows the commutator
acts almost as the scalar mass B. We only assume small annihilation of
the initial vector, rather than a support condition on its components.
-/

namespace Quartic5.Creation
open Finset Function Seven
open scoped Classical BigOperators InnerProductSpace
noncomputable section

variable {P E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (F : P → Type*) [∀ p, AddCommGroup (F p)] [Fintype P] [∀ p, Fintype (F p)]

structure Tier (n j : ℕ) (z ε : ℝ) : Prop where
  large : 2 ≤ z
  tiny : 0 ≤ ε
  cost : (↑(n+j)+1:ℝ) * sieveB F ≤ (z/2)^2
  active : ∃ a : ℝ, 0 ≤ a ∧ a ≤ ε/2 ∧ a*sieveB F ≤ (ε/2)^2 ∧
    ∀ y, (rowActive F y).card ≤ n+j → usedMass F y ≤ a

def chain (f : Rows F E) : ℕ → Rows F E
  | 0 => f
  | i+1 => (i+1:ℝ)⁻¹ • create F (chain f i)

def err (f : Rows F E) : ℕ → Rows F E
  | 0 => lower F f
  | i+1 => lower F (chain F f (i+1)) - sieveB F • chain F f i

variable {u v f : Rows F E} {i j n : ℕ} {z ε U : ℝ}

theorem chain_start (f : Rows F E) : chain F f 0 = f := rfl

theorem chain_step (f : Rows F E) (i : ℕ) :
    (i+1:ℝ) • chain F f (i+1) = create F (chain F f i) := by
  rw [chain,smul_inv_smul₀ (by positivity : (i+1:ℝ) ≠ 0)]

theorem chain_height (hf : Height F f n) (i : ℕ) : Height F (chain F f i) (n+i) := by
  induction i with
  | zero => exact hf
  | succ i ih =>
    rw [chain]
    exact Height.smul F (height_create F ih) _

theorem err_height (hf : Height F f n) (i : ℕ) : Height F (err F f i) (n+i) := by
  cases i with
  | zero => exact height_lower F hf
  | succ i =>
    rw [err]
    exact Height.sub F (height_lower F (chain_height F hf _))
      (Height.smul F (Height.mono F (chain_height F hf _) (by omega)) _)

variable [∀ p, Nontrivial (F p)]

theorem error_step (f : Rows F E) (i : ℕ) :
    (i+1:ℝ) • err F f (i+1) = create F (err F f i) - defect F (chain F f i) := by
  rw [err,smul_sub,← map_smul,chain_step,commutator,smul_comm (i+1:ℝ)]
  cases i with
  | zero =>
    rw [err,Nat.cast_zero,chain_start,zero_add,one_smul]
    abel
  | succ i =>
    rw [err,map_sub,map_smul,← chain_step,Nat.cast_succ,add_smul,one_smul,smul_add]
    abel

theorem half_nn {x : ℝ} (h : 0 ≤ x) : 0 ≤ x/2 := by positivity

omit [∀ p, AddCommGroup (F p)] in
theorem b_nn : 0 ≤ sieveB F := sum_nonneg fun p _ => (sieve_w_pos F p).le

omit [∀ p, Nontrivial (F p)] in
theorem divide_norm {r c : ℝ} (hr : 1 ≤ r) (h : ‖r • v‖ ≤ c) : ‖v‖ ≤ c := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (le_trans zero_le_one hr)] at h
  exact (le_mul_of_one_le_left (norm_nonneg v) hr).trans h

variable (ht : Tier F n j z ε)
include ht

omit [∀ p, Nontrivial (F p)] in
theorem Tier.zz : 0 ≤ z := le_trans (by norm_num) ht.large

omit [∀ p, Nontrivial (F p)] in
theorem Tier.z1 : 1 ≤ z := le_trans (by norm_num) ht.large

omit [∀ p, Nontrivial (F p)] in
theorem Tier.used (y : SieveRow F) (hy : (rowActive F y).card ≤ n+j) : usedMass F y ≤ ε := by
  obtain ⟨_,_,ha,_,he⟩ := ht.active
  exact (he y hy).trans (ha.trans (half_le_self ht.tiny))

theorem Tier.control (hu : Height F u (n+j)) : ‖defect F u‖ ≤ ε * ‖u‖ := by
  obtain ⟨a,ha,hε,hb,he⟩ := ht.active
  have hh := defect_estimate F ha (half_nn ht.tiny)
    hb (u:=u) fun y hy => he y (hu y hy)
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith only [hε]) (norm_nonneg _))

theorem Tier.raise (hu : Height F u (n+j)) : ‖create F u‖ ≤ (z/2) * ‖u‖ :=
  create_bound F hu (half_nn (Tier.zz F ht)) ht.cost

theorem Tier.chain_bound (hf : Height F f n) (hU : ‖f‖ ≤ U) (hi : i ≤ j) :
    ‖chain F f i‖ ≤ z^i * U := by
  induction i with
  | zero => simpa [Creation.chain] using hU
  | succ i ih =>
    have hz := Tier.zz F ht
    apply divide_norm F (show 1 ≤ (i+1:ℝ) by simp)
    rw [chain_step,pow_succ',mul_assoc]
    exact (Tier.raise F ht (Height.mono F (chain_height F hf i) (by omega))).trans
      (mul_le_mul (half_le_self hz) (ih (by omega)) (norm_nonneg _) hz)

theorem Tier.err_bound (hf : Height F f n) (hU : ‖f‖ ≤ U)
    (he : ‖lower F f‖ ≤ ε*U) (hi : i ≤ j) :
    ‖err F f i‖ ≤ z^i * (ε*U) := by
  induction i with
  | zero => simpa [Creation.err] using he
  | succ i ih =>
    have hz := Tier.zz F ht
    have h₁ := (Tier.raise F ht (Height.mono F (err_height F hf i) (by omega))).trans
      (mul_le_mul_of_nonneg_left (ih (by omega)) (half_nn hz))
    have h₂ := (Tier.control F ht (Height.mono F (chain_height F hf i) (by omega))).trans
      (mul_le_mul_of_nonneg_left (Tier.chain_bound F ht hf hU (by omega : i ≤ j)) ht.tiny)
    apply divide_norm F (show 1 ≤ (i+1:ℝ) by simp)
    rw [error_step]
    refine (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    have hu := (norm_nonneg f).trans hU
    have he' := ht.tiny
    calc
      _ = (z/2 + 1)*(z^i*(ε*U)) := by ring
      _ ≤ z*(z^i*(ε*U)) := mul_le_mul_of_nonneg_right (by linarith [ht.large]) (by positivity)
      _ = _ := by ring


end
end Quartic5.Creation

end

section

/-!
The Gram matrix of the divided powers is near the diagonal matrix of
Poisson coefficients. The coefficients and their elementary identities
are imported from Seven.Part004 (@zhengjieji, Apache-2.0).
-/

namespace Quartic5.Creation
open Finset Function Seven
open scoped Classical BigOperators InnerProductSpace
noncomputable section

variable {P E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (F : P → Type*) [∀ p, AddCommGroup (F p)] [Fintype P] [∀ p, Fintype (F p)]

variable {u f : Rows F E} {i l j n : ℕ} {z ε U : ℝ}

def gramError (f : Rows F E) (i l : ℕ) : ℝ :=
  ⟪chain F f i,chain F f l⟫_ℝ - if i = l then poissonTerm (sieveB F) i * ‖f‖^2 else 0

theorem gram_flip (f : Rows F E) (i l : ℕ) : gramError F f i l = gramError F f l i := by
  rw [gramError,gramError,real_inner_comm]
  by_cases h : i = l <;> simp [h,Ne.symm]

theorem gram_start (f : Rows F E) (i : ℕ) :
    (i+1:ℝ) * gramError F f (i+1) 0 = ⟪chain F f i,err F f 0⟫_ℝ := by
  simp only [gramError,Nat.succ_ne_zero,ite_false,sub_zero,← real_inner_smul_left,chain_step,
    chain_start,adjoint,err]

theorem gram_step (f : Rows F E) (i l : ℕ) :
    (i+1:ℝ) * gramError F f (i+1) (l+1) =
      sieveB F * gramError F f i l + ⟪chain F f i,err F f (l+1)⟫_ℝ := by
  simp only [gramError,Nat.succ.injEq,err,mul_sub,← real_inner_smul_left,chain_step,adjoint,
    inner_sub_right]
  rw [real_inner_smul_left]
  have hr : ⟪chain F f i,sieveB F • chain F f l⟫_ℝ =
      sieveB F * ⟪chain F f i,chain F f l⟫_ℝ := real_inner_smul_right (chain F f i) (chain F f l) (sieveB F)
  rw [hr]
  by_cases h : i = l
  · simp only [h,ite_true,← mul_assoc,poisson_next]
    ring
  · simp only [h,ite_false,mul_zero]; ring

theorem abs_cut {r w : ℝ} (hr : 1 ≤ r) : |w| ≤ |r*w| := by
  rw [abs_mul,abs_of_nonneg (le_trans zero_le_one hr)]
  exact le_mul_of_one_le_left (abs_nonneg _) hr

variable [∀ p, Nontrivial (F p)] (ht : Tier F n j z ε)
include ht

theorem Tier.mass : sieveB F + z ≤ z^2 := by
  have hz := ht.large
  have hh := (le_mul_of_one_le_left (b_nn F)
    (show 1 ≤ (↑(n+j)+1:ℝ) by simp; positivity)).trans ht.cost
  nlinarith only [hh,hz,sq_nonneg (z-2)]

theorem pair_bound (hf : Height F f n) (hU : ‖f‖ ≤ U) (he : ‖lower F f‖ ≤ ε*U)
    (hi : i ≤ j) (hl : l ≤ j) :
    |⟪chain F f i,err F f l⟫_ℝ| ≤ z^(i+l)*(ε*U^2) := by
  apply (abs_real_inner_le_norm _ _).trans
  apply (mul_le_mul (Tier.chain_bound F ht hf hU hi) (Tier.err_bound F ht hf hU he hl)
    (norm_nonneg _) ((norm_nonneg _).trans (Tier.chain_bound F ht hf hU hi))).trans
  exact le_of_eq (by rw [pow_add]; ring)

theorem gram_first (hf : Height F f n) (hU : ‖f‖ ≤ U) (he : ‖lower F f‖ ≤ ε*U)
    (hi : i+1 ≤ j) :
    |gramError F f (i+1) 0| ≤ z^(i+1)*(ε*U^2) := by
  apply (abs_cut (show 1 ≤ (i+1:ℝ) by simp)).trans
  rw [gram_start]
  apply (pair_bound F ht hf hU he (by omega : i ≤ j) (Nat.zero_le j)).trans
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Tier.z1 F ht) (by omega))
    (mul_nonneg ht.tiny (sq_nonneg _))

theorem gram_bound (hf : Height F f n) (hU : ‖f‖ ≤ U) (he : ‖lower F f‖ ≤ ε*U)
    (hi : i ≤ j) (hl : l ≤ j) :
    |gramError F f i l| ≤ z^(i+l)*(ε*U^2) := by
  induction i generalizing l with
  | zero =>
    cases l with
    | zero => simp [gramError,chain_start,poisson_zero,
        mul_nonneg ht.tiny (sq_nonneg U)]
    | succ l =>
      rw [gram_flip,Nat.zero_add]
      exact gram_first F ht hf hU he hl
  | succ i ih =>
    cases l with
    | zero => exact gram_first F ht hf hU he hi
    | succ l =>
      have hh := ih (by omega) (l:=l) (by omega)
      have hz := Tier.zz F ht
      have he' := ht.tiny
      apply (abs_cut (show 1 ≤ (i+1:ℝ) by simp)).trans
      rw [gram_step]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_nonneg (b_nn F)]
      apply (add_le_add (mul_le_mul_of_nonneg_left hh (b_nn F))
        (pair_bound F ht hf hU he (by omega : i ≤ j) hl)).trans
      calc
        _ = (sieveB F + z) * (z^(i+l)*(ε*U^2)) := by rw [← Nat.add_assoc,pow_succ]; ring
        _ ≤ z^2 * (z^(i+l)*(ε*U^2)) :=
          mul_le_mul_of_nonneg_right (Tier.mass F ht) (by positivity)
        _ = _ := by rw [← mul_assoc,← pow_add,show 2+(i+l) = i+1+(l+1) by omega]


theorem series_square (hf : Height F f n) (hU : ‖f‖ ≤ U) (he : ‖lower F f‖ ≤ ε*U)
    (hi : i ≤ j) :
    ‖∑ l ∈ range (i+1), chain F f l‖^2 ≤
      Real.exp (sieveB F) * ‖f‖^2 + (j+1:ℝ)^2 * z^(2*j) * ε * U^2 := by
  have hh (a : ℕ) (ha : a ∈ range (i+1)) (b : ℕ) (hb : b ∈ range (i+1)) :
      ⟪chain F f a,chain F f b⟫_ℝ ≤
      (if a = b then poissonTerm (sieveB F) a * ‖f‖^2 else 0) + z^(2*j)*(ε*U^2) := by
    have ha' := Nat.le_of_lt_succ (mem_range.mp ha)
    have hb' := Nat.le_of_lt_succ (mem_range.mp hb)
    rw [add_comm,← sub_le_iff_le_add]
    apply (le_abs_self _).trans
    apply (gram_bound F ht hf hU he (ha'.trans hi) (hb'.trans hi)).trans
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Tier.z1 F ht) (by omega))
      (mul_nonneg ht.tiny (sq_nonneg _))
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  simp only [inner_sum]
  apply (sum_le_sum fun a ha => sum_le_sum fun b hb => hh a ha b hb).trans
  rw [sum_congr rfl (fun a ha => by
    rw [sum_add_distrib,sum_ite_eq,ite_eq_left ha] : ∀ a ∈ range (i+1),
      (∑ b ∈ range (i+1), ((if a=b then poissonTerm (sieveB F) a * ‖f‖^2 else 0)
        + z^(2*j)*(ε*U^2))) = poissonTerm (sieveB F) a * ‖f‖^2 +
          ∑ _ ∈ range (i+1), z^(2*j)*(ε*U^2))]
  rw [sum_add_distrib,← sum_mul,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    card_range,Nat.cast_succ]
  apply add_le_add (mul_le_mul_of_nonneg_right (poisson_up (b_nn F) _) (sq_nonneg _))
  have hz := Tier.zz F ht
  have hε := ht.tiny
  calc
    _ = (i+1:ℝ)^2 * z^(2*j) * ε * U^2 := by ring
    _ ≤ _ := by gcongr

theorem series_small (hf : Height F f n) (hU : ‖f‖ ≤ U) (he : ‖lower F f‖ ≤ ε*U)
    (hi : i ≤ j) (hG : (j+1:ℝ)^2 * z^(2*j) * ε * U^2 ≤ Real.exp (sieveB F)*‖f‖^2) :
    ‖∑ l ∈ range (i+1), chain F f l‖ ≤ 2 * Real.sqrt (Real.exp (sieveB F)) * ‖f‖ := by
  apply le_of_sq_le_sq ((series_square F ht hf hU he hi).trans ?_) (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (Real.exp_pos _).le]
  linarith only [hG,show 0 ≤ Real.exp (sieveB F)*‖f‖^2 by positivity]

theorem term_small (hf : Height F f n) (hU : ‖f‖ ≤ U) (he : ‖lower F f‖ ≤ ε*U)
    (hi : i ≤ j) (hG : (j+1:ℝ)^2 * z^(2*j) * ε * U^2 ≤ Real.exp (sieveB F)*‖f‖^2) :
    ‖chain F f i‖ ≤ 4 * Real.sqrt (Real.exp (sieveB F)) * ‖f‖ := by
  have h₁ := series_small F ht hf hU he hi hG
  have h₂ : ‖∑ l ∈ range i, chain F f l‖ ≤ 2 * Real.sqrt (Real.exp (sieveB F)) * ‖f‖ := by
    cases i with
    | zero => rw [range_zero,sum_empty,norm_zero]; positivity
    | succ i => exact series_small F ht hf hU he (by omega : i ≤ j) hG
  have hh := (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  rw [sum_range_succ,add_sub_cancel_left] at hh
  linarith only [hh]

end
end Quartic5.Creation

end

section

/-!
The cost of all fibre averages is bounded by the active height plus the
total reciprocal mass. This estimate avoids summing the leakage of an
approximate mask separately over all primes. The change of variables is
Seven.row_sum_swap (@zhengjieji, Apache-2.0).
-/

namespace Quartic5.Creation
open Finset Function Seven
open scoped Classical BigOperators InnerProductSpace
noncomputable section

variable {P E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (F : P → Type*) [∀ p, AddCommGroup (F p)] [Fintype P] [∀ p, Fintype (F p)]

variable {u v f : Rows F E} {n j : ℕ} {z ε U : ℝ}

omit [InnerProductSpace ℝ E] in
theorem add_squared (x y : E) : ‖x+y‖^2 ≤ 2*‖x‖^2 + 2*‖y‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith only [sq_nonneg (‖x‖-‖y‖)]

omit [InnerProductSpace ℝ E] in
theorem row_swap_sq (p : P) (u : Rows F E) :
    ∑ y, ∑ χ : AddChar (F p) ℂ, ‖u (update y p χ)‖^2 =
    (Fintype.card (F p):ℝ) * ‖u‖^2 := by
  have h := row_sum_swap F p (fun y _ => ‖u y‖^2)
  simpa only [sum_const,card_univ,nsmul_eq_mul,AddChar.card_eq,← mul_sum,rows_sq] using h

omit [InnerProductSpace ℝ E] in
theorem base_sq (p : P) (u : Rows F E) :
    ‖atBase F p u‖^2 ≤ (Fintype.card (F p):ℝ)*‖u‖^2 := by
  rw [← row_swap_sq,rows_sq]
  exact sum_le_sum fun y _ => single_le_sum (f:=fun χ => ‖u (update y p χ)‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ 0)

theorem base_pair (p : P) (u v : Rows F E) :
    ⟪atBase F p v,u⟫_ℝ = ⟪atBase F p v,atMean F p u⟫_ℝ := by
  have h := row_sum_swap F p (fun y _ => ⟪v (update y p 0),u y⟫_ℝ)
  simp only [update_idem,sum_const,card_univ,nsmul_eq_mul,AddChar.card_eq,← mul_sum] at h
  rw [PiLp.inner_apply,PiLp.inner_apply]
  simp only [base_apply,mean_apply,real_inner_smul_right,inner_sum,← mul_sum]
  rw [h,inv_mul_cancel_left₀ (by positivity)]

def side (p : P) (u : Rows F E) : Rows F E :=
  WithLp.toLp 2 fun y => if y p = 0 then 0 else u y

omit [InnerProductSpace ℝ E] [Fintype P] [∀ p, Fintype (F p)] in
theorem side_apply (p : P) (u : Rows F E) (y : SieveRow F) :
    side F p u y = if y p = 0 then 0 else u y := rfl

omit [InnerProductSpace ℝ E] in
theorem side_bound (hu : Height F u n) : ∑ p, ‖side F p u‖^2 ≤ (n:ℝ) * ‖u‖^2 := by
  simp only [rows_sq]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun y _ => ?_
  have he : (∑ p, ‖side F p u y‖^2) = ∑ _ ∈ rowActive F y, ‖u y‖^2 := by
    rw [rowActive,sum_filter]
    exact sum_congr rfl fun p _ => by by_cases hy : y p = 0 <;> simp [side_apply,hy]
  rw [he,sum_const,nsmul_eq_mul]
  by_cases hy : u y = 0
  · simp [hy]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu y hy) (sq_nonneg _)

theorem mean_shrink (p : P) (u : Rows F E) : ‖atMean F p u‖^2 ≤ ‖u‖^2 := by
  let Q := (Fintype.card (F p):ℝ)
  have hQ : 0 < Q := by unfold Q; positivity
  have hh (y : SieveRow F) :
      ‖atMean F p u y‖^2 ≤ Q⁻¹ * ∑ χ : AddChar (F p) ℂ, ‖u (update y p χ)‖^2 := by
    rw [mean_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    apply (mul_le_mul_of_nonneg_left (square_sum _ _) (sq_nonneg _)).trans
    rw [card_univ,AddChar.card_eq,← mul_assoc]
    change Q⁻¹ ^ 2 * Q * _ ≤ _
    rw [pow_two,mul_assoc Q⁻¹ Q⁻¹,inv_mul_cancel₀ hQ.ne',mul_one]
  rw [rows_sq]
  apply (sum_le_sum fun y _ => hh y).trans
  rw [← mul_sum,row_swap_sq,inv_mul_cancel_left₀ hQ.ne']

omit [Fintype P] in
theorem mean_split (p : P) (u : Rows F E) :
    atMean F p u = (Fintype.card (F p):ℝ)⁻¹ • atBase F p u + atMean F p (side F p u) := by
  apply PiLp.ext; intro y
  rw [PiLp.add_apply,PiLp.smul_apply,mean_apply,mean_apply,base_apply,← smul_add]
  congr 1
  let g := fun χ : AddChar (F p) ℂ => u (update y p χ)
  have he : ∀ χ : AddChar (F p) ℂ,
      g χ = (if χ = 0 then g 0 else 0) + side F p u (update y p χ) := by
    intro χ
    by_cases h : χ = 0 <;> simp [g,h,side_apply]
  simpa [sum_add_distrib,g] using sum_congr (s₁:=univ) rfl (fun χ _ => he χ)

variable [∀ p, Nontrivial (F p)]

theorem mean_bound (p : P) (u : Rows F E) :
    ‖atMean F p u‖^2 ≤ 2 * (sieveW F p * ‖u‖^2 + ‖side F p u‖^2) := by
  rw [mean_split, mul_add]
  apply (add_squared _ _).trans
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (mul_le_mul_of_nonneg_left
    (mean_shrink F p _) (by norm_num))
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  apply (mul_le_mul_of_nonneg_left (base_sq F p u) (sq_nonneg _)).trans
  rw [← mul_assoc,pow_two,mul_assoc _ _ (Fintype.card (F p):ℝ),inv_mul_cancel₀ (by positivity),
    mul_one]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  simpa only [sieveW,one_div] using one_div_le_one_div_of_le (sieve_size_pos F p)
    (sub_le_self _ zero_le_one)

theorem sum_mean (hu : Height F u n) :
    ∑ p, ‖atMean F p u‖^2 ≤ 2*(sieveB F+n)*‖u‖^2 := by
  apply (sum_le_sum fun p _ => mean_bound F p u).trans
  rw [← mul_sum,sum_add_distrib,← sum_mul,mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (side_bound F hu)) (by norm_num)


end
end Quartic5.Creation

end

section

/-!
An approximate fibre mask suffices. The error uses the total squared
norm of the unmasked averages, already bounded by the row height.
-/

namespace Quartic5.Creation
open Finset Function Seven
open scoped Classical BigOperators InnerProductSpace
noncomputable section

variable {P E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (F : P → Type*) [∀ p, AddCommGroup (F p)] [Fintype P] [∀ p, Fintype (F p)]

variable {u f : Rows F E} {i j n : ℕ} {z ε U V Q : ℝ}
  {Φ : P → Rows F E → Rows F E}

def Moves (Φ : P → Rows F E → Rows F E) : Prop :=
  ∀ p v u, ⟪atBase F p (Φ p v),u⟫_ℝ = ⟪atBase F p v,Φ p u⟫_ℝ

def penalty (Φ : P → Rows F E → Rows F E) (u : Rows F E) :=
  ∑ p, ‖Φ p (atMean F p u)‖^2

theorem split_pair (hΦ : Moves F Φ) (p : P) (v u : Rows F E) :
    ⟪atBase F p v,u⟫_ℝ = ⟪atBase F p v,Φ p (atMean F p u)⟫_ℝ +
      ⟪atBase F p (v-Φ p v),atMean F p u⟫_ℝ := by
  have he : atBase F p (v - Φ p v) = atBase F p v - atBase F p (Φ p v) := rfl
  rw [he,inner_sub_left,hΦ,add_sub_cancel,←base_pair]

variable [∀ p, Nontrivial (F p)]

theorem pair_control {g v : P → Rows F E} (hV : 0 ≤ V) (hQ : 0 ≤ Q)
    (hg : ∀ p, ‖g p‖ ≤ V) (hv : ∑ p, ‖v p‖^2 ≤ Q^2) :
    ∑ p, sieveW F p * ⟪atBase F p (g p),v p⟫_ℝ ≤ 2 * Real.sqrt (sieveB F) * V * Q := by
  have hx : ∑ p, (sieveW F p * ‖atBase F p (g p)‖)^2 ≤ 2*sieveB F*V^2 := by
    rw [sieveB,mul_sum,sum_mul]
    refine sum_le_sum fun p _ => ?_
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_left (base_sq F p (g p)) (sq_nonneg _)).trans
    rw [← mul_assoc]
    exact mul_le_mul (row_weight_sq F p) (pow_le_pow_left₀ (norm_nonneg _) (hg p) 2)
      (sq_nonneg _) (by have := sieve_w_pos F p; positivity)
  have h₁ : (∑ p, sieveW F p * ⟪atBase F p (g p),v p⟫_ℝ) ≤
      ∑ p, (sieveW F p * ‖atBase F p (g p)‖)*‖v p‖ := by
    refine sum_le_sum fun p _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (sieve_w_pos F p).le
  have hb := b_nn F
  apply h₁.trans
  apply le_of_sq_le_sq _ (by positivity)
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  apply (mul_le_mul hx hv (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hb]
  gcongr
  norm_num

theorem recur {v : Rows F E}
    (hΦ : Moves F Φ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hε : 0 ≤ ε) (h : ∀ y, v y ≠ 0 → usedMass F y ≤ ε)
    (hu : ∑ p, ‖atMean F p u‖^2 ≤ U^2) (hv : ∀ p, ‖v-Φ p v‖ ≤ V) :
    sieveB F * ⟪v,u⟫_ℝ ≤ ⟪create F v,u⟫_ℝ + ε*‖v‖*‖u‖ +
      2*Real.sqrt (sieveB F)*‖v‖*Real.sqrt (penalty F Φ u) +
      2*Real.sqrt (sieveB F)*V*U := by
  have hq : 0 ≤ penalty F Φ u := sum_nonneg fun _ _ => sq_nonneg _
  have h₁ := pair_control F (g:=fun _ => v) (v:=fun p => Φ p (atMean F p u))
    (norm_nonneg _) (Real.sqrt_nonneg _) (fun _ => le_rfl) (Real.sq_sqrt hq).ge
  have h₂ := pair_control F (g:=fun p => v - Φ p v) hV hU hv hu
  have h₃ := (real_inner_le_norm (used F v) u).trans
    (mul_le_mul_of_nonneg_right (used_bound F hε h) (norm_nonneg _))
  have hm : ⟪sieveB F • v,u⟫_ℝ = sieveB F * ⟪v,u⟫_ℝ :=
    real_inner_smul_left v u _
  have hp (p : P) : ⟪sieveW F p • atBase F p v,u⟫_ℝ =
      sieveW F p * ⟪atBase F p v,u⟫_ℝ := real_inner_smul_left (atBase F p v) u _
  rw [←hm,creation_defect,inner_add_left,inner_add_left,sum_inner]
  simp only [hp]
  simp_rw [split_pair F hΦ _ v u]
  rw [Finset.sum_congr rfl (fun p _ => mul_add (sieveW F p) _ _),sum_add_distrib]
  linarith only [h₁,h₂,h₃]

theorem Tier.sum_mean (ht : Tier F n j z ε) (hn : n ≤ z)
    (hu : Height F u n) : (∑ p, ‖atMean F p u‖^2) ≤ (2*z*‖u‖)^2 := by
  apply (Creation.sum_mean F hu).trans
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right (by linarith [Tier.mass F ht,sq_nonneg z]) (sq_nonneg _)


def expansionError (j : ℕ) (z ε : ℝ) := (1+4*z^2)*z^j*ε

theorem Tier.sqrt_mass (ht : Tier F n j z ε) : Real.sqrt (sieveB F) ≤ z :=
  (Real.sqrt_le_iff).mpr ⟨Tier.zz F ht,by linarith [Tier.mass F ht,Tier.zz F ht]⟩

theorem short_step (ht : Tier F n j z ε) (hn : n ≤ z)
    (hu : Height F u n) (hf : Height F f n) (hf' : ‖f‖ ≤ ‖u‖)
    (he : ‖lower F f‖ ≤ ε*‖u‖)
    (hG : (j+1:ℝ)^2 * z^(2*j) * ε * ‖u‖^2 ≤ Real.exp (sieveB F)*‖f‖^2)
    (hΦ : Moves F Φ) (hi : i < j)
    (hv : ∀ p, ‖chain F f i - Φ p (chain F f i)‖ ≤ z^j*ε*‖u‖) :
    sieveB F * ⟪chain F f i,u⟫_ℝ ≤ (i+1:ℝ) * ⟪chain F f (i+1),u⟫_ℝ +
      (expansionError j z ε * ‖u‖^2 +
        8 * Real.sqrt (sieveB F)*Real.sqrt (Real.exp (sieveB F))*‖f‖*Real.sqrt (penalty F Φ u)) := by
  have hz := Tier.zz F ht
  have hε := ht.tiny
  have h₁ := recur F hΦ (by positivity : 0 ≤ 2*z*‖u‖) (by positivity : 0 ≤ z^j*ε*‖u‖)
    hε (fun y hy => Tier.used F ht y ((chain_height F hf i y hy).trans (by omega)))
    (Tier.sum_mean F ht hn hu) hv
  have hc : (i+1:ℝ) * ⟪chain F f (i+1),u⟫_ℝ = ⟪create F (chain F f i),u⟫_ℝ := by
    rw [←chain_step]
    exact (real_inner_smul_left _ _ _).symm
  rw [hc]
  apply h₁.trans
  have hh := (Tier.chain_bound F ht hf hf' hi.le).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Tier.z1 F ht) hi.le) (norm_nonneg _))
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hε) (norm_nonneg u)
  have h₃ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (term_small F ht hf hf' he hi.le hG)
      (show 0 ≤ 2 * Real.sqrt (sieveB F) by positivity))
    (Real.sqrt_nonneg (penalty F Φ u))
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Tier.sqrt_mass F ht) (by norm_num : 0 ≤ (2:ℝ)))
    (by positivity : 0 ≤ z^j*ε*‖u‖)) (by positivity : 0 ≤ 2*z*‖u‖)
  unfold expansionError
  linarith only [h₂,h₃,h₄]

end
end Quartic5.Creation

end

section

/-!
Matrix-valued substitute for the last scalar sieve step. We use the
Poisson recursion and the same gain and penalty as in Seven.Part004
(@zhengjieji, Apache-2.0). The initial scalar product can be strictly
larger than the squared norm of the initial vector.
-/

namespace Quartic5.Creation
open Finset Function Seven
open scoped Classical BigOperators InnerProductSpace
noncomputable section

variable {P E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (F : P → Type*) [∀ p, AddCommGroup (F p)] [Fintype P] [∀ p, Fintype (F p)]

theorem young_bounds {x a b U D : ℝ} (ha : a^2 ≤ x)
    (he : D ≤ U^2)
    (h : x/2 ≤ 2*a*U + D + 8*a*b) :
    x/64 ≤ U^2/2 + 10*b^2 := by
  nlinarith only [ha,he,h,sq_nonneg (a-7*U),sq_nonneg (a-40*b),sq_nonneg a]

theorem last_step {U V Q B D x : ℝ} {j : ℕ}
    (hB : 0 ≤ B) (hQ : 0 ≤ Q) (he : (j+1:ℝ)*Real.exp B * D ≤ 1) (hv : V^2 ≤ x)
    (h : Real.exp B / 2 * x ≤ 2*Real.sqrt (Real.exp B)*V*U +
      (j+1:ℝ)*(D*U^2 + 8*Real.sqrt B*Real.sqrt (Real.exp B)*V*Real.sqrt Q)*Real.exp B) :
    sieveSaving B * x ≤ U^2/2 + sievePenalty B j * Q := by
  let a := Real.sqrt (Real.exp B)*V
  let b := (j+1:ℝ)*Real.exp B*Real.sqrt B*Real.sqrt Q
  have ha : a^2 ≤ Real.exp B*x := by
    dsimp only [a]
    rw [mul_pow,Real.sq_sqrt (Real.exp_pos B).le]
    exact mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le
  have hb : 10*b^2 ≤ sievePenalty B j*Q := by
    dsimp only [b,sievePenalty]
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hQ,Real.sq_sqrt hB,two_mul B,Real.exp_add]
    linarith only [show 0 ≤ (j+1:ℝ)^2 * Real.exp B^2*Q by positivity]
  have hd := mul_le_mul_of_nonneg_right he (sq_nonneg U)
  rw [one_mul] at hd
  have hh := young_bounds ha hd (b:=b) (by dsimp only [a,b]; linarith only [h])
  unfold sieveSaving
  linarith only [hh,hb]

structure Cone (n j : ℕ) (z ε : ℝ) : Prop extends Tier F n j z ε where
  height : n ≤ z
  cut : 2*sieveB F ≤ j+1
  gram : (j+1:ℝ)^2 * z^(2*j) * ε * Real.exp (sieveB F) ≤ 1
  leak : (j+1:ℝ)*Real.exp (sieveB F) * expansionError j z ε ≤ 1

variable [∀ p, Nontrivial (F p)]
  {u f : Rows F E} {j n : ℕ} {z ε : ℝ}
  {Φ : P → Rows F E → Rows F E}

omit [InnerProductSpace ℝ E] [∀ p, Nontrivial (F p)] in
theorem gram_test (ht : Cone F n j z ε) (hu : ‖u‖ ≤ Real.exp (sieveB F)*‖f‖) :
    (j+1:ℝ)^2 * z^(2*j) * ε * ‖u‖^2 ≤ Real.exp (sieveB F)*‖f‖^2 := by
  have hz := Tier.zz F ht.toTier
  have he := ht.tiny
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2)
    (by positivity : 0 ≤ (j+1:ℝ)^2*z^(2*j)*ε)).trans
  rw [mul_pow,pow_two (Real.exp _),←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (Real.exp_pos _).le ht.gram) (sq_nonneg _)

omit [∀ p, Nontrivial (F p)] in
theorem penalty_nn (Φ : P → Rows F E → Rows F E) (u : Rows F E) :
    0 ≤ penalty F Φ u := sum_nonneg fun _ _ => sq_nonneg _

theorem matrix_coercive (ht : Cone F n j z ε) (hu : Height F u n)
    (hf : Height F f n) (hf' : ‖f‖ ≤ ‖u‖) (hs : ‖f‖^2 ≤ ⟪f,u⟫_ℝ)
    (he : ‖lower F f‖ ≤ ε*‖u‖) (hΦ : Moves F Φ)
    (hv : ∀ i < j, ∀ p, ‖chain F f i - Φ p (chain F f i)‖ ≤ z^j*ε*‖u‖) :
    sieveSaving (sieveB F)*⟪f,u⟫_ℝ ≤ ‖u‖^2/2 + sievePenalty (sieveB F) j * penalty F Φ u := by
  have hp := penalty_nn F Φ u
  have hb := b_nn F
  by_cases hU : ‖u‖ ≤ Real.exp (sieveB F)*‖f‖
  · have hG := gram_test F ht hU
    have hz := Tier.zz F ht.toTier
    have hε := ht.tiny
    have hd : 0 ≤ expansionError j z ε := by unfold expansionError; positivity
    have hx : 0 ≤ ⟪chain F f 0,u⟫_ℝ := (sq_nonneg _).trans hs
    have hh := sieve_recur hb (by positivity) ht.cut
      (x:=fun i => ⟪chain F f i,u⟫_ℝ) hx
      (fun i hi => short_step F ht.toTier ht.height hu hf hf' he hG hΦ hi (hv i hi))
    rw [chain_start,←sum_inner] at hh
    refine last_step hb hp ht.leak hs (hh.trans (add_le_add ?_ le_rfl))
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (series_small F ht.toTier hf hf' he le_rfl hG) (norm_nonneg _))
  · have hh := (mul_le_mul_of_nonneg_left (real_inner_le_norm f u) (Real.exp_pos (sieveB F)).le)
    rw [← mul_assoc] at hh
    have hy := hh.trans (mul_le_mul_of_nonneg_right (le_of_not_ge hU) (norm_nonneg _))
    have hz : 0 ≤ sievePenalty (sieveB F) j * penalty F Φ u := by
      unfold sievePenalty; positivity
    unfold sieveSaving
    linarith only [hy,hz,sq_nonneg ‖u‖]


end
end Quartic5.Creation

end

section

/-!
Moving a matrix-valued multiplier through a row pairing. All squares are
summed before using an operator bound, so the estimates do not depend
on the internal dimension.
-/

namespace Quartic5.Creation
open Finset Function Seven Quartic5.Small Matrix
open scoped Classical BigOperators InnerProductSpace MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {H P Γ : Type*} [Fintype H] [DecidableEq H]

abbrev Cell (H : Type*) := EuclideanSpace ℂ H
abbrev act (A : Mat H) : Cell H →L[ℝ] Cell H :=
  (Matrix.toEuclideanCLM (𝕜:=ℂ) A).restrictScalars ℝ

variable {A B : Mat H}

theorem act_apply (A : Mat H) (x : Cell H) :
    WithLp.ofLp (act A x) = A *ᵥ WithLp.ofLp x := rfl

theorem act_norm (A : Mat H) (x : Cell H) : ‖act A x‖ ≤ ‖A‖*‖x‖ :=
  (Matrix.toEuclideanCLM (𝕜:=ℂ) A).le_opNorm x

theorem act_one (x : Cell H) : act 1 x = x := by
  change (Matrix.toEuclideanCLM (𝕜:=ℂ) 1) x = x
  rw [map_one]; rfl

theorem act_add (A B : Mat H) (x : Cell H) : act (A+B) x = act A x + act B x := by
  apply PiLp.ext; intro i
  rw [PiLp.add_apply,act_apply,act_apply,act_apply,Matrix.add_mulVec]; rfl

theorem act_sub (A B : Mat H) (x : Cell H) : act (A-B) x = act A x - act B x := by
  apply PiLp.ext; intro i
  rw [PiLp.sub_apply,act_apply,act_apply,act_apply,Matrix.sub_mulVec]; rfl

theorem act_smul (a : ℝ) (A : Mat H) (x : Cell H) : act (a • A) x = a • act A x := by
  apply PiLp.ext; intro i
  rw [PiLp.smul_apply,act_apply,act_apply,Matrix.smul_mulVec]; rfl

theorem act_mul (A B : Mat H) (x : Cell H) : act (A*B) x = act A (act B x) := by
  apply PiLp.ext; intro i
  rw [act_apply,act_apply,act_apply,Matrix.mulVec_mulVec]

theorem act_sum {ι : Type*} (s : Finset ι) (g : ι → Mat H) (x : Cell H) :
    act (∑ i ∈ s, g i) x = ∑ i ∈ s, act (g i) x := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    apply PiLp.ext; intro i
    rw [act_apply,Matrix.zero_mulVec]; rfl
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,act_add,ih]

omit [DecidableEq H] in
theorem cell_inner (x y : Cell H) : ⟪x,y⟫_ℝ = (⟪x,y⟫_ℂ).re := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Complex.re_sum]
  exact sum_congr rfl fun i _ => real_inner_eq_re_inner ℂ (x i) (y i)

theorem real_action (A : Mat H) (x y : Cell H) :
    ⟪x,act A y⟫_ℝ = (star (WithLp.ofLp x) ⬝ᵥ (A *ᵥ WithLp.ofLp y)).re := by
  rw [cell_inner,EuclideanSpace.inner_eq_star_dotProduct,act_apply,dotProduct_comm]

theorem act_symm (ha : IsSelfAdjoint A) (x y : Cell H) :
    ⟪act A x,y⟫_ℝ = ⟪x,act A y⟫_ℝ := by
  rw [cell_inner,cell_inner,EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct,act_apply,act_apply,star_mulVec,dotProduct_comm,
    ← dotProduct_mulVec]
  have hh : Aᴴ = A := ha.star_eq
  rw [hh,dotProduct_comm]

theorem act_mono (h : A ≤ B) (x : Cell H) :
    ⟪x,act A x⟫_ℝ ≤ ⟪x,act B x⟫_ℝ := by
  rw [← sub_nonneg,← inner_sub_right,← act_sub,real_action]
  exact (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).re_dotProduct_nonneg _

theorem act_square (ha : IsSelfAdjoint A) (x : Cell H) :
    ⟪x,act (A^2) x⟫_ℝ = ‖act A x‖^2 := by
  rw [pow_two,act_mul,← act_symm ha,real_inner_self_eq_norm_sq]

theorem act_contract (ha : UnitCap A) (x : Cell H) : ‖act A x‖ ≤ ‖x‖ :=
  (act_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg x) ha.norm_le)

theorem act_positive (ha : UnitCap A) (x : Cell H) : ‖act A x‖^2 ≤ ⟪act A x,x⟫_ℝ := by
  rw [← act_square ha.self,real_inner_comm x (act A x)]
  exact act_mono ha.sq_le x


variable [AddCommGroup Γ] (F : P → Type*) [∀ p, AddCommGroup (F p)]
  [Fintype P] [∀ p, Fintype (F p)] (π : ∀ p, Γ →+ F p)
  {T : Small.Symbol Γ H} {d : ℝ} {u : Rows F (Cell H)} {n : ℕ}

theorem sum_thin (ht : ∀ ξ, UnitCap (T ξ)) (h : Thin F π T d)
    (ξ : AddChar Γ ℂ) (x : Cell H) :
    (∑ p, ∑ χ : Letter F p, (sieveW F p)^2 *
      ‖act (T (ξ + χ.val.compAddMonoidHom (π p))) x‖^2) ≤ d*‖x‖^2 := by
  have hh := act_mono (h ξ) x
  rw [act_sum,act_smul,act_one,inner_sum] at hh
  have he (v : SieveLabel F) : ⟪x,act ((sieveW F v.1)^2 • (T (ξ+sieveLift F π v))^2) x⟫_ℝ =
      (sieveW F v.1)^2 * ‖act (T (ξ+sieveLift F π v)) x‖^2 := by
    rw [act_smul,real_inner_smul_right,act_square (ht _).self]
  simp only [he,real_inner_smul_right,real_inner_self_eq_norm_sq] at hh
  rw [Fintype.sum_sigma] at hh
  exact hh

def rowAct (β : AddChar Γ ℂ) (T : Small.Symbol Γ H) (u : Rows F (Cell H)) : Rows F (Cell H) :=
  WithLp.toLp 2 fun y => act (T (β+rowShift F π y)) (u y)

omit [∀ p, Fintype (F p)] in
theorem rowAct_apply (β : AddChar Γ ℂ) (T : Small.Symbol Γ H) (u : Rows F (Cell H)) (y : SieveRow F) :
    rowAct F π β T u y = act (T (β+rowShift F π y)) (u y) := rfl

omit [∀ p, Fintype (F p)] in
theorem rowAct_height (β : AddChar Γ ℂ) (T : Small.Symbol Γ H) (hu : Height F u n) :
    Height F (rowAct F π β T u) n := by
  intro y hy
  exact hu y fun hz => hy (by rw [rowAct_apply,hz,map_zero])

theorem rowAct_positive (β : AddChar Γ ℂ) (ht : ∀ ξ, UnitCap (T ξ)) (u : Rows F (Cell H)) :
    ‖rowAct F π β T u‖^2 ≤ ⟪rowAct F π β T u,u⟫_ℝ := by
  rw [rows_sq,PiLp.inner_apply]
  exact sum_le_sum fun y _ => act_positive (ht _) _

theorem rowAct_norm (β : AddChar Γ ℂ) (ht : ∀ ξ, UnitCap (T ξ)) (u : Rows F (Cell H)) :
    ‖rowAct F π β T u‖ ≤ ‖u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [rows_sq,rows_sq F u]
  exact sum_le_sum fun y _ => pow_le_pow_left₀ (norm_nonneg _) (act_contract (ht _) _) _

theorem rowAct_moves (β : AddChar Γ ℂ) {Φ : P → Small.Symbol Γ H}
    (hp : ∀ p ξ, UnitCap (Φ p ξ)) (hΦ : Quartic5.Fock.Fixed F π Φ) :
    Moves F (fun p => rowAct F π β (Φ p)) := by
  intro p v u
  rw [PiLp.inner_apply,PiLp.inner_apply]
  refine sum_congr rfl fun y _ => ?_
  have hh : Φ p (β + rowShift F π y) = Φ p (β + rowShift F π (update y p 0)) := by
    have he := rowShift_change F π y p (y p)
    rw [update_eq_self] at he
    rw [he,←add_assoc,hΦ]
  simp only [base_apply,rowAct_apply,hh]
  exact act_symm (hp p _).self _ _

end
end Quartic5.Creation

end

section

/-!
Annihilation of the starting vector. Apply the adjoint relation first.
In the resulting pairing the output rows have bounded height, so one
Cauchy inequality reduces the problem to the matrix estimate Thin.
-/

namespace Quartic5.Creation
open Finset Function Seven Quartic5.Small Matrix
open scoped Classical BigOperators InnerProductSpace MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {H P Γ : Type*} [Fintype H] [DecidableEq H]
variable [AddCommGroup Γ] (F : P → Type*) [∀ p, AddCommGroup (F p)]
  [Fintype P] [∀ p, Fintype (F p)] (π : ∀ p, Γ →+ F p)
  {T : Small.Symbol Γ H} {d : ℝ} {u : Rows F (Cell H)} {n : ℕ}

def band (n : ℕ) (v : Rows F (Cell H)) : Rows F (Cell H) :=
  WithLp.toLp 2 fun y => if (rowActive F y).card ≤ n then v y else 0

omit [∀ p, Fintype (F p)] [DecidableEq H] [Fintype H] in
theorem band_apply (n : ℕ) (v : Rows F (Cell H)) (y : SieveRow F) :
    band F n v y = if (rowActive F y).card ≤ n then v y else 0 := rfl

omit [∀ p, Fintype (F p)] [DecidableEq H] in
theorem band_height (n : ℕ) (v : Rows F (Cell H)) : Height F (band F n v) n := by
  intro y hy
  by_contra! he
  simp [band_apply,not_le.mpr he] at hy

omit [DecidableEq H] in
theorem band_pair (v : Rows F (Cell H)) (hu : Height F u n) :
    ⟪v,u⟫_ℝ = ⟪band F n v,u⟫_ℝ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : u y = 0
  · simp [hy]
  simp [band_apply,hu y hy]

omit [DecidableEq H] in
theorem band_sq (n : ℕ) (v : Rows F (Cell H)) : ‖band F n v‖^2 ≤ ‖v‖^2 := by
  rw [rows_sq,rows_sq F v]
  refine sum_le_sum fun y _ => ?_
  rw [band_apply]
  split
  · exact le_rfl
  · rw [norm_zero,zero_pow (by decide : 2 ≠ 0)]; exact sq_nonneg _

theorem up_cost_at (β : AddChar Γ ℂ) (T : Small.Symbol Γ H) (v : Rows F (Cell H)) (p : P) :
    ‖rowAct F π β T (up F p v)‖^2 ≤
    ∑ y, ∑ χ : Letter F p, (sieveW F p)^2 *
      ‖act (T ((β+rowShift F π y) + χ.val.compAddMonoidHom (π p))) (v y)‖^2 := by
  let w := sieveW F p
  let g := fun y : SieveRow F =>
    w^2 * ‖act (T (β+rowShift F π y)) (v (update y p 0))‖^2
  have he : ‖rowAct F π β T (up F p v)‖^2 =
      ∑ y, if y p = 0 then 0 else g y := by
    rw [rows_sq]
    refine sum_congr rfl fun y _ => ?_
    rw [rowAct_apply,up_apply]
    by_cases hy : y p = 0
    · simp [hy]
    · simp [hy,g,w,norm_smul,mul_pow]
  rw [he,swap_active F p g]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : y p = 0
  · simp only [hy,ite_true]
    refine sum_le_sum fun χ _ => ?_
    dsimp only [g,w]
    rw [rowShift_change,update_idem,restore F p hy,add_assoc]
  · simp only [hy,ite_false]
    positivity

theorem up_cost (β : AddChar Γ ℂ) (ht : ∀ ξ, UnitCap (T ξ)) (h : Thin F π T d)
    (v : Rows F (Cell H)) :
    (∑ p, ‖rowAct F π β T (up F p v)‖^2) ≤ d*‖v‖^2 := by
  apply (sum_le_sum fun p _ => up_cost_at F π β T v p).trans
  rw [sum_comm,rows_sq F v,mul_sum]
  exact sum_le_sum fun y _ => sum_thin F π ht h (β+rowShift F π y) (v y)

theorem created_band (β : AddChar Γ ℂ) (ht : ∀ ξ, UnitCap (T ξ)) (h : Thin F π T d)
    (n : ℕ) (v : Rows F (Cell H)) :
    ‖band F n (rowAct F π β T (create F v))‖^2 ≤ (n:ℝ) * (d*‖v‖^2) := by
  let g := fun p => band F n (rowAct F π β T (up F p v))
  have he (y : SieveRow F) : band F n (rowAct F π β T (create F v)) y =
      ∑ p ∈ rowActive F y, g p y := by
    by_cases hy : (rowActive F y).card ≤ n
    · simp only [g,band_apply,hy,ite_true,rowAct_apply,create_split,map_sum]
    · simp [g,band_apply,hy]
  apply (square_local F (band_height F _ _) (fun p y => g p y) he).trans
  simp only [← rows_sq F]
  exact mul_le_mul_of_nonneg_left
    ((sum_le_sum (fun p _ => band_sq F n (rowAct F π β T (up F p v)))).trans
      (up_cost F π β ht h v)) (by positivity)

theorem lower_initial (β : AddChar Γ ℂ) (ht : ∀ ξ, UnitCap (T ξ)) (h : Thin F π T d)
    (hu : Height F u n) {ε : ℝ} (he : 0 ≤ ε) (hn : n*d ≤ ε^2) :
    ‖lower F (rowAct F π β T u)‖ ≤ ε*‖u‖ := by
  let v := lower F (rowAct F π β T u)
  by_cases hz : v = 0
  · change ‖v‖ ≤ _
    rw [hz,norm_zero]; positivity
  have heq : ⟪v,v⟫_ℝ = ⟪band F n (rowAct F π β T (create F v)),u⟫_ℝ := by
    rw [←band_pair F _ hu]
    change ⟪v,lower F (rowAct F π β T u)⟫_ℝ = _
    rw [←adjoint,PiLp.inner_apply,PiLp.inner_apply]
    exact sum_congr rfl fun y _ => (act_symm (ht _).self _ _).symm
  have hh : ‖band F n (rowAct F π β T (create F v))‖ ≤ ε * ‖v‖ := by
    apply le_of_sq_le_sq ((created_band F π β ht h n v).trans ?_) (by positivity)
    rw [←mul_assoc,mul_pow]
    exact mul_le_mul_of_nonneg_right hn (sq_nonneg _)
  change ‖v‖ ≤ ε*‖u‖
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  rw [←real_inner_self_eq_norm_mul_norm,heq,mul_right_comm ε]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))


end
end Quartic5.Creation

end

section

/-!
Propagation of a mask error through a creation path. The signs of the
coefficients at each fixed length agree, so the scalar flow bounds
the absolute values without a combinatorial loss.
-/

namespace Quartic5.Creation
open Finset Function Seven Quartic5.Small Matrix
open scoped Classical BigOperators InnerProductSpace MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {H P Γ : Type*} [Fintype H] [DecidableEq H]
variable [AddCommGroup Γ] (F : P → Type*) [∀ p, AddCommGroup (F p)]
  [Fintype P] [∀ p, Fintype (F p)] (π : ∀ p, Γ →+ F p)
  {T : Small.Symbol Γ H} {d : ℝ} {u : Rows F (Cell H)} {n : ℕ}

variable [∀ p, Nontrivial (F p)] {i j : ℕ} {z ε : ℝ}

def radial (u : Rows F (Cell H)) : Rows F ℝ :=
  WithLp.toLp 2 fun y => ‖u y‖

omit [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)] [Fintype P] [DecidableEq H] in
theorem radial_apply (u : Rows F (Cell H)) (y : SieveRow F) :
    radial F u y = ‖u y‖ := rfl

omit [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)] [DecidableEq H] in
theorem radial_height (hu : Height F u n) : Height F (radial F u) n := by
  intro y hy
  apply hu
  simpa [radial_apply] using hy

omit [∀ p, Nontrivial (F p)] [DecidableEq H] in
theorem radial_norm (u : Rows F (Cell H)) : ‖radial F u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [rows_sq,rows_sq F u]
  simp [radial_apply]

omit [∀ p, Nontrivial (F p)] in
theorem signed_step (f : Rows F ℝ) (i : ℕ) (y : SieveRow F) :
    (-1:ℝ)^(i+1)*chain F f (i+1) y = (i+1:ℝ)⁻¹ *
      ∑ p ∈ rowActive F y, sieveW F p * ((-1:ℝ)^i*chain F f i (update y p 0)) := by
  rw [chain,PiLp.smul_apply,create_apply,smul_eq_mul,mul_left_comm,Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun _ _ => ?_
  rw [smul_eq_mul,pow_succ]
  ring

omit [∀ p, Nontrivial (F p)] [∀ p, Fintype (F p)] in
theorem shift_predecessor {ξ δ β : AddChar Γ ℂ} {y : SieveRow F}
    (h : ξ+δ=β+rowShift F π y) (p : P) :
    ξ+(δ+(-y p).compAddMonoidHom (π p)) = β+rowShift F π (update y p 0) := by
  have hh := rowShift_change F π y p (y p)
  rw [update_eq_self] at hh
  have he : (-y p).compAddMonoidHom (π p) = -(y p).compAddMonoidHom (π p) := by
    ext x; simp [AddChar.compAddMonoidHom_apply,AddChar.neg_apply]
  rw [he,←add_assoc,h,hh,←add_assoc,add_neg_cancel_right]

theorem path_error (ht : ∀ ξ, UnitCap (T ξ)) (hd : 0 < d) (he : 0 ≤ ε) (hde : d ≤ ε^2)
    (β : AddChar Γ ℂ) (p : P) (u : Rows F (Cell H)) (ξ : AddChar Γ ℂ)
    (i : ℕ) (y : SieveRow F) {l : ℕ} (hij : i+l ≤ j)
    {δ : AddChar Γ ℂ} (hδ : δ ∈ shiftBall F π l) (hy : ξ+δ=β+rowShift F π y) :
    ‖act (1 - fibreMask F π j d T p ξ) (chain F (rowAct F π β T u) i y)‖ ≤
      ε*((-1:ℝ)^i * chain F (radial F u) i y) := by
  induction i generalizing y l δ with
  | zero =>
    rw [chain_start,chain_start,pow_zero,one_mul,rowAct_apply,radial_apply,←hy,←act_mul]
    apply (act_norm _ _).trans
    exact mul_le_mul_of_nonneg_right
      (le_of_sq_le_sq ((fibreMask_error F π j hd ht p ξ (shiftBall_le F π (by omega) hδ)).trans
        hde) he) (norm_nonneg _)
  | succ i ih =>
    rw [signed_step,chain,PiLp.smul_apply,map_smul,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (i+1:ℝ)⁻¹),create_apply,map_sum,
      mul_left_comm ε,Finset.mul_sum _ _ ε]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (norm_sum_le _ _).trans
    refine sum_le_sum fun q _ => ?_
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (sieve_w_pos F q).le,
      mul_left_comm ε]
    exact mul_le_mul_of_nonneg_left
      (ih _ (show i+(l+1) ≤ j by omega) (shiftBall_add F π hδ q (-y q))
        (shift_predecessor F π hy q)) (sieve_w_pos F q).le

theorem path_bound (ht : ∀ ξ, UnitCap (T ξ)) (hd : 0 < d) (hde : d ≤ ε^2)
    (β : AddChar Γ ℂ) (p : P) (hc : Tier F n j z ε) (hu : Height F u n) (hi : i ≤ j) :
    ‖chain F (rowAct F π β T u) i -
      rowAct F π β (fibreMask F π j d T p) (chain F (rowAct F π β T u) i)‖ ≤
      z^j*ε*‖u‖ := by
  have he := hc.tiny
  have hz := Tier.zz F hc
  let f := chain F (rowAct F π β T u) i
  have hh (y : SieveRow F) :
      ‖f y - rowAct F π β (fibreMask F π j d T p) f y‖^2 ≤
      ε^2 * ‖chain F (radial F u) i y‖^2 := by
    have h := path_error F π ht hd he hde β p u (β+rowShift F π y) i y (l:=0) hi
      (δ:=0) (by simp [shiftBall]) (add_zero _)
    rw [act_sub,act_one] at h
    have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow,mul_pow,←pow_mul,mul_comm i,pow_mul] at hs
    simpa [f,rowAct_apply] using hs
  apply le_of_sq_le_sq _ (by positivity)
  rw [rows_sq]
  simp only [PiLp.sub_apply]
  apply (sum_le_sum fun y _ => hh y).trans
  rw [← mul_sum,← rows_sq F,←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_assoc,mul_left_comm (z^j)]
  exact mul_le_mul_of_nonneg_left ((Tier.chain_bound F hc (radial_height F hu)
    (radial_norm F u).le hi).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (Tier.z1 F hc) hi) (norm_nonneg _))) he


end
end Quartic5.Creation

end

section

/-!
The charged local lower bound for the block row inverse. The form is
stated in the coordinates of Quartic5.Fock.Local. The label
weights and the Poisson exponents are those of Seven, Parts 004 and
006 (@zhengjieji, Apache-2.0).
-/

namespace Quartic5.Creation
open Finset Function Seven Quartic5.Small Matrix
open scoped Classical BigOperators InnerProductSpace MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {H P Γ : Type*} [Fintype H] [DecidableEq H]
variable [AddCommGroup Γ] (F : P → Type*) [∀ p, AddCommGroup (F p)]
  [Fintype P] [∀ p, Fintype (F p)] (π : ∀ p, Γ →+ F p)
  {T : Small.Symbol Γ H} {d : ℝ} {u : Rows F (Cell H)} {n : ℕ}

def pack (u : SieveRow F → H → ℂ) : Rows F (Cell H) :=
  WithLp.toLp 2 fun y => WithLp.toLp 2 (u y)

omit [Fintype H] [DecidableEq H] [Fintype P] [∀ p, Fintype (F p)] in
theorem pack_apply (u : SieveRow F → H → ℂ) (y : SieveRow F) :
    WithLp.ofLp (pack F u y) = u y := rfl

omit [DecidableEq H] in
theorem pack_norm (u : SieveRow F → H → ℂ) :
    ‖pack F u‖^2 = ∑ y, ∑ i, ‖u y i‖^2 := by
  rw [rows_sq]
  exact sum_congr rfl fun y _ => EuclideanSpace.norm_sq_eq _

omit [DecidableEq H] in
theorem pack_height {a : ℝ} (ha : a ≤ n) (hc : ∀ p, 1 ≤ charge F p)
    (u : SieveRow F → H → ℂ) (hu : ∀ y, u y ≠ 0 → bill F (rowActive F y) ≤ a) :
    Height F (pack F u) n := by
  intro y hy
  apply charge_limit F ha hc
  rw [mem_chargeSet]
  refine hu y fun hz => hy ?_
  apply PiLp.ext; intro i
  rw [pack_apply,hz]
  rfl

omit [DecidableEq H] [Fintype P] in
theorem pack_mean (u : SieveRow F → H → ℂ) (p : P) (y : SieveRow F) :
    WithLp.ofLp (atMean F p (pack F u) y) = Quartic5.Fock.mean F p u y := by
  rw [mean_apply,Quartic5.Fock.mean]
  have he : (∑ χ : AddChar (F p) ℂ, u (rowWrite F p y χ)) =
      (Fintype.card (F p):ℝ) • (𝔼 χ : AddChar (F p) ℂ, u (rowWrite F p y χ)) := by
    rw [← Fintype.card_smul_expect,AddChar.card_eq,Nat.cast_smul_eq_nsmul]
  simp only [WithLp.ofLp_smul,WithLp.ofLp_sum,pack_apply]
  rw [←inv_smul_smul₀ (by positivity : (Fintype.card (F p):ℝ) ≠ 0)
    (𝔼 χ : AddChar (F p) ℂ, u (rowWrite F p y χ)),←he]
  rfl

theorem pack_penalty (u : SieveRow F → H → ℂ) (β : AddChar Γ ℂ)
    (Φ : P → Small.Symbol Γ H) :
    penalty F (fun p => rowAct F π β (Φ p)) (pack F u) =
      ∑ p, ∑ y, ∑ i,
        ‖(Φ p (β+rowShift F π y) *ᵥ Quartic5.Fock.mean F p u y) i‖^2 := by
  rw [penalty]
  refine sum_congr rfl fun p _ => ?_
  rw [rows_sq]
  refine sum_congr rfl fun y _ => ?_
  rw [rowAct_apply,EuclideanSpace.norm_sq_eq,act_apply,pack_mean]

theorem pack_form (u : SieveRow F → H → ℂ) (β : AddChar Γ ℂ) (T : Small.Symbol Γ H) :
    ⟪rowAct F π β T (pack F u),pack F u⟫_ℝ =
      ∑ y, (star (u y) ⬝ᵥ T (β+rowShift F π y) *ᵥ u y).re := by
  rw [real_inner_comm,PiLp.inner_apply]
  exact sum_congr rfl fun y _ => real_action _ _ _

variable [∀ p, Nontrivial (F p)]

theorem local_bound {a z ε D : ℝ} {j : ℕ} (ha : a ≤ n) (hc : ∀ p, 1 ≤ charge F p)
    (hC : Cone F n j z ε) (hT : ∀ ξ, UnitCap (T ξ)) (h : Thin F π T D)
    (hn : n*D ≤ ε^2) (hd : 0 < d) (hde : d ≤ ε^2) :
    Quartic5.Fock.Local F π a (sieveSaving (sieveB F)) (sievePenalty (sieveB F) j)
      T (fibreMask F π j d T) := by
  intro β u hu
  have hg := pack_height F ha hc u hu
  have hΦ := rowAct_moves F π β (fibreMask_cap F π j d T) (fibreMask_fixed F π j d T)
  have h₀ := matrix_coercive F hC hg (rowAct_height F π β T hg)
    (rowAct_norm F π β hT _) (rowAct_positive F π β hT _)
    (lower_initial F π β hT h hg hC.tiny hn) hΦ
    (fun i hi p => path_bound F π hT hd hde β p hC.toTier hg hi.le)
  rw [pack_norm,pack_form,pack_penalty] at h₀
  linarith only [h₀]


end
end Quartic5.Creation

end

section

/-!
An explicit choice of the row and mask tolerances. Every bound here is
uniform in the dimension of the matrix and the number of labels.
-/

namespace Quartic5.Creation
open Finset Seven Quartic5.Small
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator
noncomputable section

def depth (L : ℝ) (j : ℕ) := L^j
def delta (L : ℝ) (j : ℕ) := (depth L j ^ 40)⁻¹
def quota (L : ℝ) (j : ℕ) := (depth L j ^ 12)⁻¹

variable {P Γ H : Type*} (F : P → Type*) [Fintype P] [∀ p, Fintype (F p)]
  {L b a S : ℝ} {j n : ℕ}

structure Band (L : ℝ) (j : ℕ) : Prop where
  large : 100 ≤ L
  length : 1 ≤ j
  length_le : (j:ℝ) ≤ L
  mass : sieveB F ≤ L
  cut : 2*sieveB F ≤ j+1
  exp_le : Real.exp (sieveB F) ≤ L
  small : ∀ p, sieveW F p ≤ delta L j

variable (hb : Band F L j)
include hb

theorem Band.one : 1 ≤ L := by linarith only [hb.large]
theorem Band.pos : 0 < L := by linarith only [hb.large]

theorem Band.depth_le : L ≤ depth L j :=
  le_self_pow₀ (Band.one F hb) (Nat.ne_of_gt hb.length)

theorem Band.depth_one : 1 ≤ depth L j := (Band.one F hb).trans (Band.depth_le F hb)
theorem Band.depth_pos : 0 < depth L j := (Band.pos F hb).trans_le (Band.depth_le F hb)
theorem Band.d_pos : 0 < delta L j := by
  rw [delta]
  exact inv_pos.mpr (pow_pos (Band.depth_pos F hb) 40)
theorem Band.e_pos : 0 < quota L j := inv_pos.mpr (pow_pos (Band.depth_pos F hb) _)

theorem Band.lo {r s : ℕ} {c : ℝ} (hc : c ≤ 100) (hrs : r < s) :
    c * L^r ≤ depth L j ^ s := by
  have hL := Band.pos F hb
  calc
    _ ≤ L * L^r := mul_le_mul_of_nonneg_right (hc.trans hb.large) (by positivity)
    _ = L^(r+1) := (pow_succ' _ _).symm
    _ ≤ depth L j ^ (r+1) := pow_le_pow_left₀ hL.le (Band.depth_le F hb) _
    _ ≤ _ := pow_le_pow_right₀ (Band.depth_one F hb) hrs

theorem Band.err_sq : delta L j ≤ quota L j ^ 2 := by
  have hp := Band.depth_pos F hb
  rw [delta,quota,inv_pow,← pow_mul]
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (pow_pos hp (12*2))
    (pow_le_pow_right₀ (Band.depth_one F hb) (by decide : 12*2 ≤ 40))

theorem Band.ab : 2*L*delta L j ≤ quota L j / 2 := by
  have hp := Band.depth_pos F hb
  rw [delta,quota]
  field_simp
  have hx := Band.lo F hb (by norm_num : (4:ℝ) ≤ 100) (by decide : 1 < 28)
  simp only [pow_one] at hx
  linarith only [hx]

theorem Band.diagonal : 2*L*delta L j*sieveB F ≤ (quota L j / 2)^2 := by
  have hL := Band.pos F hb
  have hp := Band.depth_pos F hb
  have hd := Band.d_pos F hb
  apply (mul_le_mul_of_nonneg_left hb.mass (by positivity : 0 ≤ 2*L*delta L j)).trans
  rw [delta,quota]
  field_simp
  have hx := Band.lo F hb (by norm_num : (8:ℝ) ≤ 100) (by decide : 2 < 16)
  linarith only [hx]

variable [∀ p, Nontrivial (F p)]

theorem Band.thin (hn : (n:ℝ) ≤ L) (h : b ≤ sieveB F * (4*delta L j)) :
    n*b ≤ quota L j ^2 := by
  have hd := Band.d_pos F hb
  have hl := Band.pos F hb
  have hp := Band.depth_pos F hb
  apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)).trans
  apply (mul_le_mul hn (mul_le_mul_of_nonneg_right hb.mass (show 0 ≤ 4*delta L j by positivity))
    (by have := b_nn F; positivity) hl.le).trans
  rw [delta,quota]
  field_simp
  have hx := Band.lo F hb (by norm_num : (4:ℝ) ≤ 100) (by decide : 2 < 16)
  linarith only [hx]


omit [∀ p, Nontrivial (F p)] in
theorem Band.gap : (j+1:ℝ) ≤ 2*L := by linarith [hb.length_le,hb.large]

omit [∀ p, Nontrivial (F p)] in
theorem Band.gram : (j+1:ℝ)^2 * (L^2)^(2*j) * quota L j * Real.exp (sieveB F) ≤ 1 := by
  have hl := Band.pos F hb
  have he := Band.e_pos F hb
  have hp := Band.depth_pos F hb
  apply le_trans (b:=(2*L)^2 * (L^2)^(2*j) * quota L j * L)
  · gcongr
    · exact Band.gap F hb
    exact hb.exp_le
  rw [show (L^2)^(2*j) = depth L j ^ 4 by
    rw [depth,←pow_mul,←pow_mul,show 2*(2*j) = j*4 by omega],quota]
  field_simp
  linarith only [Band.lo F hb (by norm_num : (4:ℝ) ≤ 100) (by decide : 3 < 8)]

omit [∀ p, Nontrivial (F p)] in
theorem Band.leak : (j+1:ℝ) * Real.exp (sieveB F) * expansionError j (L^2) (quota L j) ≤ 1 := by
  have hl := Band.pos F hb
  have he := Band.e_pos F hb
  have hp := Band.depth_pos F hb
  rw [expansionError]
  have hh : 1 + 4*(L^2)^2 ≤ 5 * L^4 := by
    linarith only [one_le_pow₀ (Band.one F hb) (n:=4)]
  apply le_trans (b:=(2*L)*L*(5*L^4*(L^2)^j*quota L j))
  · gcongr
    · exact Band.gap F hb
    exact hb.exp_le
  rw [show (L^2)^j = depth L j ^ 2 by rw [depth,←pow_mul,←pow_mul,mul_comm],quota]
  field_simp
  linarith only [Band.lo F hb (by norm_num : (10:ℝ) ≤ 100) (by decide : 6 < 10)]

variable [∀ p, AddCommGroup (F p)]

theorem Band.cone (hn : (n:ℝ) ≤ L) : Cone F n j (L^2) (quota L j) := by
  have hl := Band.pos F hb
  have he := Band.e_pos F hb
  have hd := Band.d_pos F hb
  have hll : 12 ≤ L^2 := by nlinarith [hb.large]
  have hnj : (↑(n+j):ℝ) + 1 ≤ 3*L := by push_cast; linarith [hb.length_le,hb.large]
  refine ⟨⟨by linarith,he.le,?_,?_⟩,by nlinarith [hb.large],hb.cut,Band.gram F hb,Band.leak F hb⟩
  · apply (mul_le_mul hnj hb.mass (b_nn F) (by positivity)).trans
    nlinarith only [mul_le_mul_of_nonneg_right hll (sq_nonneg L)]
  · refine ⟨2*L*delta L j,by positivity,Band.ab F hb,Band.diagonal F hb,?_⟩
    intro y hy
    apply (sum_le_sum fun i _ => hb.small i).trans
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hd.le
    have hh : ((rowActive F y).card:ℝ) ≤ (n:ℝ)+j := by exact_mod_cast hy
    linarith [hb.length_le]

theorem Band.lower [AddCommGroup Γ] [Fintype H] [DecidableEq H]
    (π : ∀ p, Γ →+ F p) (ha : a ≤ L/2) (hc : ∀ p, 1 ≤ charge F p)
    {T : Small.Symbol Γ H} (ht : ∀ ξ, UnitCap (T ξ))
    (hn : Thin F π T b) (hh : b ≤ sieveB F * (4*delta L j)) :
    Quartic5.Fock.Local F π a (sieveSaving (sieveB F)) (sievePenalty (sieveB F) j)
      T (fibreMask F π j (delta L j) T) := by
  have hlo := Nat.floor_le (Band.pos F hb).le
  have hl : a ≤ (⌊L⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one L,hb.large]
  exact local_bound F π hl hc (Band.cone F hb hlo) ht hn
    (Band.thin F hb hlo hh) (Band.d_pos F hb) (Band.err_sq F hb)

omit [∀ p, AddCommGroup (F p)] in
theorem Band.penalty : sievePenalty (sieveB F) j ≤ L^32 := by
  have hl := Band.pos F hb
  have hh : 1+sieveB F ≤ 2*L := by linarith [hb.mass,hb.large]
  rw [sievePenalty,two_mul,Real.exp_add]
  apply le_trans (b:=10*(2*L)^2*(L*L)*(2*L))
  · have h₁ := Band.gap F hb
    have h₂ := hb.exp_le
    have h₃ := b_nn F
    gcongr
  calc
    _ = 80 * L^5 := by ring
    _ ≤ L * L^5 := mul_le_mul_of_nonneg_right (by linarith [hb.large]) (by positivity)
    _ = L^6 := (pow_succ' _ 5).symm
    _ ≤ _ := pow_le_pow_right₀ (Band.one F hb) (by decide)

omit [∀ p, AddCommGroup (F p)] in
theorem Band.scale (hL : 1000000 ≤ L) (ha : L/1000 ≤ a) (hA : a ≤ L/300)
    (hS : 1000 * Real.log L ≤ S) (hs : S ≤ a/1000)
    (hc : ∀ p, 1000*Real.log L ≤ charge F p ∧ charge F p ≤ S)
    (hm : sieveB F ≤ a/200) (hu : sieveB F ≤ a/1000) (hg : 64 ≤ Real.exp (sieveB F)) :
    Quartic5.Fock.Scale F L a S (sieveSaving (sieveB F)) (sievePenalty (sieveB F) j) := by
  refine ⟨hL,ha,hA,hS,hs,hc,hm,?_,?_,?_,Band.penalty F hb⟩
  · unfold sieveSaving
    linarith
  · unfold sieveSaving
    linarith [Real.exp_le_exp.mpr hu,Real.exp_pos (sieveB F)]
  · have := b_nn F
    unfold sievePenalty
    positivity

end
end Quartic5.Creation

end

section

/-!
A finite dimensional Lipschitz estimate for the continuous functional
calculus, using different eigenbases on the two sides. The dimension
loss is used only for step estimates.
-/

namespace Quartic5.Small
open Finset Matrix
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {H Γ ι : Type*} [Fintype H] [DecidableEq H]
  {A B : Mat H} {L : ℝ}

theorem entry_norm (A : Mat H) (i j : H) : ‖A i j‖ ≤ ‖A‖ := by
  let x : EuclideanSpace ℂ H := EuclideanSpace.single j 1
  let y := Matrix.toEuclideanCLM (𝕜:=ℂ) A x
  have hx : ‖x‖ = 1 := by simp [x]
  have hy : y i = A i j := by
    change (A *ᵥ Pi.single j 1) i = A i j
    rw [Matrix.mulVec_single_one]; rfl
  rw [← hy]
  apply (PiLp.norm_apply_le y i).trans
  have h := (Matrix.toEuclideanCLM (𝕜:=ℂ) A).le_opNorm x
  rwa [hx,mul_one,Matrix.l2_opNorm_toEuclideanCLM] at h

theorem matrix_bound (hL : 0 ≤ L) (h : ∀ i j, ‖A i j‖ ≤ L) :
    ‖A‖ ≤ (Fintype.card H:ℝ)*L := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have hx (i : H) : ‖(A *ᵥ WithLp.ofLp x) i‖^2 ≤ (Fintype.card H:ℝ) * (L^2 * ‖x‖^2) := by
    rw [Matrix.mulVec,dotProduct]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    apply (sq_sum_le_card_mul_sum_sq (f:=fun j => ‖A i j * x j‖)).trans
    rw [card_univ,EuclideanSpace.norm_sq_eq,Finset.mul_sum _ _ (L^2)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine sum_le_sum fun j _ => ?_
    rw [norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h i j) 2) (sq_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq,Matrix.ofLp_toEuclideanCLM]
  apply (sum_le_sum fun i _ => hx i).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem cross_entry (ha : A.IsHermitian) (hb : B.IsHermitian) (f : ℝ → ℝ) (i j : H) :
    (star (ha.eigenvectorUnitary : Mat H) * (cfc f A - cfc f B) *
      (hb.eigenvectorUnitary : Mat H)) i j =
      ((f (ha.eigenvalues i) - f (hb.eigenvalues j) : ℝ) : ℂ) *
        (star (ha.eigenvectorUnitary : Mat H) * (hb.eigenvectorUnitary : Mat H)) i j := by
  let U := ha.eigenvectorUnitary
  let V := hb.eigenvectorUnitary
  have hu : star (U : Mat H) * (U : Mat H) = 1 := U.property.1
  have hv : star (V : Mat H) * (V : Mat H) = 1 := V.property.1
  rw [ha.cfc_eq,hb.cfc_eq,Matrix.IsHermitian.cfc,Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply,Unitary.conjStarAlgAut_apply,mul_sub,sub_mul]
  rw [←mul_assoc,←mul_assoc,hu,one_mul,mul_assoc (diagonal _),mul_assoc (star (U : Mat H)),
    mul_assoc _ (star (V : Mat H)),hv,mul_one,←mul_assoc (star (U : Mat H)) (V : Mat H) (diagonal _)]
  rw [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
  simp only [Function.comp_apply,RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_sub]
  ring

theorem cross_norm (A : Mat H) (U V : unitary (Mat H)) :
    ‖star (U : Mat H) * A * (V : Mat H)‖ = ‖A‖ := by
  rw [←Unitary.coe_star,CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]

theorem cfc_change (ha : A.IsHermitian) (hb : B.IsHermitian) {f : ℝ → ℝ} (hL : 0 ≤ L)
    (h : ∀ x y, |f x - f y| ≤ L*|x-y|) :
    ‖cfc f A - cfc f B‖ ≤ (Fintype.card H:ℝ)*(L*‖A-B‖) := by
  rw [← cross_norm _ ha.eigenvectorUnitary hb.eigenvectorUnitary]
  apply matrix_bound (by positivity)
  intro i j
  have hh := entry_norm (star (ha.eigenvectorUnitary : Mat H) * (A-B) *
    (hb.eigenvectorUnitary : Mat H)) i j
  rw [cross_norm] at hh
  have he := cross_entry ha hb id i j
  rw [cfc_id ℝ A ha.isSelfAdjoint,cfc_id ℝ B hb.isSelfAdjoint] at he
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs] at hh
  rw [cross_entry ha hb,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_right (h _ _) (norm_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hh hL


end
end Quartic5.Small

end

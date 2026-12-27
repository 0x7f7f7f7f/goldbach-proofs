import Conjectures.Goldbach.DswStepCuspShortBlock

-- SPDX-License-Identifier: Apache-2.0

open Polynomial Finset CuspWindow DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
noncomputable section

namespace Shell

variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R)

abbrev q (K : Type) [Fintype K] : ℝ := Fintype.card K

lemma q_gt (K : Type) [Field K] [Fintype K] : 1 < q K := by
  exact_mod_cast Fintype.one_lt_card

lemma q_ge (K : Type) [Field K] [Fintype K] : 1 ≤ q K := (q_gt K).le

lemma units_le (K : Type) [Field K] [Fintype K] : (Fintype.card Kˣ : ℝ) ≤ q K := by
  rw [Fintype.card_units]
  exact_mod_cast Nat.sub_le _ _

def branch (s : ℕ) (u : Kˣ) : Op R :=
  (D π (u*u)).comp ((T (-(π (kc u * X^s)))).comp (P π s))

def back (s : ℕ) (F : Vec R) : Vec R := W (∑ u : Kˣ, branch π s u F)

lemma back_inner (s : ℕ) (A : Vec R) {F : Vec R} (h : hom F) :
    ⟪back π s A,F⟫_ℂ = ⟪A,B π s F⟫_ℂ := by
  rw [back, W_inner _ h, sum_inner, B_def, inner_sum]
  refine sum_congr rfl fun u _ => ?_
  simp only [branch, LinearMap.comp_apply, D_inner, T_inner, neg_neg, P_inner, WD π _ h, TP]

lemma branch_reg (s : ℕ) (u : Kˣ) {A : Vec R} (h : Regular A) :
    Regular (branch π s u A) :=
  ((h.P π _).T _).D π _

lemma branch_norm (s : ℕ) (u : Kˣ) (A : Vec R) : ‖branch π s u A‖ ≤ ‖A‖ := by
  simp only [branch, LinearMap.comp_apply, D_norm, T_norm]
  exact P_norm π s A

lemma back_norm (s : ℕ) (A : Vec R) : ‖back π s A‖ ≤ q K * ‖A‖ := by
  rw [back, W_norm]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun u _ => branch_norm π s u A)).trans ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (units_le K) (norm_nonneg _)

lemma back_total (s : ℕ) (A : Vec R) :
    total (back π s A) = ((q K:ℂ)-1) * total A := by
  simp only [back, total_W, map_sum, branch, LinearMap.comp_apply, total_D, total_T, total_P,
    sum_const, card_univ, nsmul_eq_mul, q, Complex.ofReal_natCast]
  rw [Fintype.card_units, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

lemma back_proj {j s : ℕ} (h : j ≤ s) (A : Vec R) :
    back π s (P π j A) = back π s A := by
  simp only [back, branch, LinearMap.comp_apply, PP_ge π h]

def ResolventBound : Prop :=
  ∀ F : Vec R, Regular F → total F = 0 → ∀ n : ℕ,
    ‖U π n F‖ ≤ ((n:ℝ)+1)*(14*amplitude K)*‖F‖

def Renewal (C D₀ : ℕ → Vec R) : Prop :=
  ∀ m : ℕ, C m = D₀ m + ∑ j ∈ range (m/2), back π (j+1) (C (m-2*(j+1)))

variable {π} {C D₀ : ℕ → Vec R}

set_option maxHeartbeats 620000 in
theorem Renewal.pair (hc : Renewal π C D₀) (m : ℕ) {F : Vec R} (h : hom F) :
    ⟪C m, F⟫_ℂ = ∑ i ∈ range (m/2+1), ⟪D₀ (m-2*i), U π i F⟫_ℂ := by
  let L := m/2
  have h1 : (∑ i ∈ range (L+1), ⟪C (m-2*i), U π i F⟫_ℂ) =
      (∑ j ∈ range (L+1), ⟪C (m-2*j) - D₀ (m-2*j), U π j F⟫_ℂ) + ⟪C m,F⟫_ℂ := by
    rw [sum_range_succ', U_zero, Nat.mul_zero, Nat.sub_zero]
    refine congrArg (· + ⟪C m,F⟫_ℂ) ?_
    simp_rw [U_rec π _ h, inner_sum]
    rw [sum_comm' (t' := range (L+1)) (s' := fun j => Ico j L)
      (by intros; simp only [mem_range,mem_Ico]; omega)]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_Ico_eq_sum_range, hc (m-2*j), add_sub_cancel_left, sum_inner]
    rw [show (m-2*j)/2=L-j by dsimp [L]; omega]
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.add_sub_cancel_left, back_inner π _ _ (h.U π j),
      show m-2*(j+i+1)=m-2*j-2*(i+1) by omega]
  simp only [inner_sub_left, sum_sub_distrib] at h1
  rw [sub_add_eq_add_sub, eq_sub_iff_add_eq] at h1
  exact add_left_cancel h1.symm

end Shell

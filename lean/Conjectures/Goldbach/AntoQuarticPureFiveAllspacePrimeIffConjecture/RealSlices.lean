import Mathlib
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Mixed signature variant of the real slices in dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.EntropyBasics.

/-!
# Slicing a mixed signature action

An expanding line is one of the two real places. Its transverse section
consists of the other real place and the entire complex plane.
-/

noncomputable section
namespace Quartic5.Rank

abbrev Axis := Fin 3
abbrev RayAxis := Fin 2
abbrev Coord := Fin 4
abbrev Space := (RayAxis → ℝ) × ℂ
abbrev Cross (_i : RayAxis) := ℝ × ℂ

def cut (i : RayAxis) (x : Space) : Cross i := (x.1 i.rev, x.2)

def glue (i : RayAxis) (z : Cross i) (t : ℝ) : Space :=
  (fun j => if j = i then t else z.1, z.2)

def along (i : RayAxis) (t : ℝ) : Space := glue i 0 t

lemma rev_ne (i : RayAxis) : i.rev ≠ i := by fin_cases i <;> decide

lemma rev_eq (i j : RayAxis) (h : j ≠ i) : i.rev = j := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact (h rfl).elim

@[simp] lemma glue_at (i : RayAxis) (z : Cross i) (t : ℝ) : (glue i z t).1 i = t := by
  simp [glue]

@[simp] lemma cut_glue (i : RayAxis) (z : Cross i) (t : ℝ) : cut i (glue i z t) = z := by
  simp [cut,glue,rev_ne]

@[simp] lemma glue_cut (i : RayAxis) (x : Space) : glue i (cut i x) (x.1 i) = x := by
  refine Prod.ext ?_ rfl
  funext j
  by_cases h : j = i
  · simp [h]
  simp [glue,cut,h,rev_eq i j h]

@[simp] lemma along_at (i : RayAxis) (t : ℝ) : (along i t).1 i = t := glue_at i 0 t

@[simp] lemma along_zero (i : RayAxis) : along i 0 = 0 := by simp [along,glue]; rfl

lemma along_add (i : RayAxis) (s t : ℝ) : along i (s+t) = along i s + along i t := by
  apply Prod.ext
  · funext j
    by_cases h : j = i <;> simp [along,glue,h]
  · simp [along,glue]

lemma add_along (i : RayAxis) (x : Space) (t : ℝ) :
    x + along i t = glue i (cut i x) (x.1 i + t) := by
  apply Prod.ext
  · funext j
    by_cases h : j = i
    · simp [h]
    simp [along,glue,cut,h,rev_eq i j h]
  · simp [along,glue,cut]

@[simp] lemma cut_add_along (i : RayAxis) (x : Space) (t : ℝ) :
    cut i (x + along i t) = cut i x := by rw [add_along, cut_glue]

lemma real_le_norm (x : Space) (i : RayAxis) : |x.1 i| ≤ ‖x‖ :=
  (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm _ i).trans (norm_fst_le x))

lemma cut_le_norm (i : RayAxis) (x : Space) : ‖cut i x‖ ≤ ‖x‖ := by
  rw [cut,Prod.norm_def,max_le_iff,Real.norm_eq_abs]
  exact ⟨real_le_norm x i.rev,norm_snd_le x⟩

@[simp] lemma norm_along (i : RayAxis) (t : ℝ) : ‖along i t‖ = |t| := by
  apply le_antisymm
  · rw [Prod.norm_def,max_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j => ?_,?_⟩
    · by_cases h : j = i <;> simp [along,glue,h]
    · simp [along,glue]
  simpa using real_le_norm (along i t) i

lemma cut_mul (i : RayAxis) (x y : Space) : cut i (x*y) = cut i x * cut i y := rfl
lemma cut_pow (i : RayAxis) (x : Space) (n : ℕ) : cut i (x^n) = cut i x ^ n := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih => rw [pow_succ,cut_mul,ih,pow_succ]

lemma continuous_cut (i : RayAxis) : Continuous (cut i) :=
  ((continuous_apply _).comp continuous_fst).prodMk continuous_snd

lemma continuous_glue (i : RayAxis) :
    Continuous (fun p : Cross i × ℝ => glue i p.1 p.2) := by
  unfold glue
  refine Continuous.prodMk (continuous_pi fun j => ?_) (by fun_prop)
  by_cases h : j = i <;> simp only [h,ite_true,ite_false] <;> fun_prop

lemma continuous_along (i : RayAxis) : Continuous (along i) :=
  (continuous_glue i).comp (continuous_const.prodMk continuous_id)

def slice (i : RayAxis) : Space ≃ₜ Cross i × ℝ where
  toFun x := (cut i x,x.1 i)
  invFun p := glue i p.1 p.2
  left_inv := glue_cut i
  right_inv := fun p => by simp
  continuous_toFun := (continuous_cut _).prodMk ((continuous_apply _).comp continuous_fst)
  continuous_invFun := continuous_glue i

def Expands (a : Space) (i : RayAxis) : Prop :=
  1 < |a.1 i| ∧ ‖cut i a‖ < 1

lemma Expands.other {a : Space} {i : RayAxis} (h : Expands a i) (j : RayAxis) (hne : j ≠ i) :
    |a.1 j| < 1 := by
  rw [← rev_eq i j hne]
  exact lt_of_le_of_lt (by simpa [cut] using norm_fst_le (cut i a)) h.2

end Quartic5.Rank
end

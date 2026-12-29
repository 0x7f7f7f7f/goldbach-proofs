import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Subdivision.Side

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Subdivision
open RTree
open scoped Classical

variable {b j : ℕ} {x y : RTree}

theorem base_branch (b : ℕ) (x y : RTree) (f : State → ℕ) :
    scan (base b) (branch x y) f =
      scan (base b) x fun a => scan (base b) y (pass (b ∣ ·) f a) :=
  scan_clean _ _ _ _

theorem chosen_branch (b j : ℕ) (x y : RTree) (f : State → ℕ) :
    scan (chosen b j) (branch x y) f =
      (scan (chosen b j) x fun a => scan (base b) y (pass (b ∣ ·) f a)) +
      (scan (base b) x fun a => scan (chosen b j) y (pass (b ∣ ·) f a)) +
      (scan (base b) x fun a => scan (base b) y (extra (b ∣ ·) (· = special b j) f a)) :=
  scan_flag _ _ _ _ _

theorem Lift.graft_base (hx : Lift b j x) (hy : Lift b j y) (hb : 2 ≤ b) (f : State → ℕ) :
    scan (base b) (stretch b (branch x y)) f =
      run (branch x y) fun a => f (standard b a) := by
  rw [stretch_branch,base_branch,hx.base_eq,run_branch]
  apply run_congr
  intro a ha
  rw [hy.last_base hb]
  apply run_congr
  intro c _
  simp [pass,standard,keep,drop,close,special_add b (valid ha).1]

theorem pass_both (hb : 2 ≤ b) (a c : State) (ha : 0 < a.1) (f : State → ℕ) :
    (select b j a.2 fun l => pass (b ∣ ·) f (b*a.1,l) (b*c.1,scale b c.2)) +
      along b j (b-1) (pass (b ∣ ·) f (standard b a)) c +
      extra (b ∣ ·) (· = special b j) f (standard b a) (b*c.1,scale b c.2) =
      (select b j (keep a c).2 fun l => f (b*(keep a c).1,l)) +
      (select b j (drop a c).2 fun l => f (b*(drop a c).1,l)) := by
  have hn : ¬b ∣ b-1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hm : ¬b ∣ b*c.1+(b-1) := mt (Nat.dvd_add_right (dvd_mul_right b c.1)).mp hn
  have hd : b ∣ b*c.1 := dvd_mul_right ..
  have ht : special b a.1 + (b*c.1 + (b-1)) = b*(a.1+c.1) := by
    rw [mul_add]
    have he := special_tail hb ha
    omega
  simp only [along,standard,pass,extra,keep,drop,hd,hm,hn,not_true_eq_false,
    false_and,ite_true,ite_false,add_zero,select_add,select_sum]
  simp only [ht,special_tail hb ha,close,scale_cons,mul_add]
  ac_rfl

theorem Lift.graft (hx : Lift b j x) (hy : Lift b j y) (hb : 2 ≤ b) (hj : 0 < j) :
    Lift b j (branch x y) := by
  refine ⟨hx.graft_base hy hb,?_⟩
  intro f
  rw [stretch_branch,chosen_branch,hx.chosen_eq,hx.base_eq,hx.base_eq,
    ← run_add,← run_add,run_branch]
  apply run_congr
  intro a ha
  simp only [hy.last_base hb,hy.stick_chosen hb hj (b-1) (by omega) (by omega)]
  rw [select_run,← run_add,← run_add]
  exact run_congr fun c _ => pass_both hb a c (valid ha).1 f

theorem lift_all (hb : 2 ≤ b) (hj : 0 < j) (x : RTree) : Lift b j x := by
  induction x using branch_ind with
  | single =>
    constructor
    · intro f
      simp [base,standard,special]
    intro f
    simp [chosen,select]
  | graft _ _ ih jh => exact ih.graft jh hb hj

end StanleyRed.Subdivision

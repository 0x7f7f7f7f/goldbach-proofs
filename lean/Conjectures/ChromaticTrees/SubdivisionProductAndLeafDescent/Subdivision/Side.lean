import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Subdivision.Mark

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Subdivision
open RTree
open scoped Classical

variable {b j k : ℕ} {x : RTree}

theorem unary_base (b : ℕ) (x : RTree) (f : State → ℕ) :
    scan (base b) (branch tip x) f = scan (base b) x (pass (b ∣ ·) f (1,0)) := by
  unfold base
  rw [scan_clean,scan_clean_tip]

theorem unary_chosen (b j : ℕ) (x : RTree) (f : State → ℕ) :
    scan (chosen b j) (branch tip x) f =
      scan (chosen b j) x (pass (b ∣ ·) f (1,0)) +
      scan (base b) x (extra (b ∣ ·) (· = special b j) f (1,0)) := by
  unfold base chosen
  rw [scan_flag,scan_flag_tip,scan_clean_tip,scan_clean_tip,zero_add]

theorem pass_miss {i : ℕ} (hi : ¬b ∣ i) (s : Bag) (f : State → ℕ) :
    pass (b ∣ ·) f (1,0) (i,s) = f (i+1,s) := by
  simp [pass,keep,hi,add_comm]

theorem pass_hit {i : ℕ} (hi : b ∣ i) (s : Bag) (f : State → ℕ) :
    pass (b ∣ ·) f (1,0) (i,s) = f (i+1,s) + f (1,i ::ₘ s) := by
  simp [pass,keep,drop,close,hi,add_comm]

theorem tail_mod (i : ℕ) (hk : k+1 < b) :
    (special b i+k) % b = k+1 := by
  rw [special,add_assoc,add_comm 1 k,Nat.mul_add_mod,Nat.mod_eq_of_lt hk]

theorem Lift.stick_base (h : Lift b j x) (k : ℕ) (hk : k < b) (f : State → ℕ) :
    scan (base b) (stick k (stretch b x)) f =
      run x fun a => f (special b a.1+k,scale b a.2) := by
  induction k generalizing f with
  | zero => simpa [standard] using h.base_eq f
  | succ k ih =>
    rw [stick_next,unary_base,ih (by omega)]
    apply run_congr
    intro a _
    have hn : ¬ b ∣ special b a.1+k := by
      rw [Nat.dvd_iff_mod_eq_zero,tail_mod a.1 hk]
      omega
    rw [pass_miss hn,add_assoc]

def along (b j k : ℕ) (f : State → ℕ) (a : State) :=
  (select b j a.2 fun l => f (b*a.1+k,l)) + (select b j (close a) fun l => f (k,l))

theorem Lift.first (h : Lift b j x) (hb : 2 ≤ b) (hj : 0 < j) (f : State → ℕ) :
    scan (chosen b j) (stick 1 (stretch b x)) f = run x (along b j 1 f) := by
  rw [stick_next,stick_zero,unary_chosen,h.chosen_eq,h.base_eq,← run_add]
  apply run_congr
  intro a ha
  have h1 : 0 < a.1 := (valid ha).1
  simp only [pass_hit (dvd_mul_right b a.1),select_sum,along,close,select_cons,
    extra,standard,drop,zero_add]
  have hn := special_ne hb a.1
  by_cases e : a.1 = j
  · simp [special_ne hb j,e,add_assoc,add_comm]
  simp [hn,e,(special_eq hb h1 hj).not.mpr e]

theorem Lift.stick_chosen (h : Lift b j x) (hb : 2 ≤ b) (hj : 0 < j)
    (k : ℕ) (hp : 0 < k) (hk : k < b) (f : State → ℕ) :
    scan (chosen b j) (stick k (stretch b x)) f = run x (along b j k f) := by
  induction k generalizing f with
  | zero => omega
  | succ k ih =>
    by_cases he : k = 0
    · subst k
      exact h.first hb hj f
    rw [stick_next,unary_chosen,ih (by omega) (by omega),h.stick_base k (by omega),← run_add]
    apply run_congr
    intro a _
    have hn : ¬ b ∣ k := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hm : ¬ b ∣ b*a.1+k := mt (Nat.dvd_add_right (dvd_mul_right b a.1)).mp hn
    have hne : special b a.1+k ≠ special b j := by
      intro e
      have h1 := tail_mod a.1 hk
      rw [e,special_mod hb] at h1
      omega
    simp only [along,pass_miss hn,pass_miss hm,extra]
    simp [hne,add_assoc]

theorem Lift.last_base (h : Lift b j x) (hb : 2 ≤ b) (f : State → ℕ) :
    scan (base b) (stick (b-1) (stretch b x)) f =
      run x fun a => f (b*a.1,scale b a.2) := by
  rw [h.stick_base _ (by omega)]
  apply run_congr
  intro a ha
  rw [special_tail hb (valid ha).1]

end StanleyRed.Subdivision

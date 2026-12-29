import Conjectures.Cuts.Refute1f6f90d601892aed13b38f85.RationalCut

/-
SPDX-License-Identifier: Apache-2.0
Canonical rational approximations for a fixed layer, seed and initial depth.
The choices depend only on the recorded losses and on finite data about p.
They are made for all seeds, even when there is no terminal member.
-/

namespace M0356.Layer
open Set Filter Topology PiNat

noncomputable section
variable {A : Palette} (B : Layer A)

private def pick (S : Set (ℚ × ℚ)) : ℚ × ℚ := by
  classical
  exact if e : S.Nonempty then e.choose else (0,0)

def marks (u z : Step) (p : Pt) (k n : ℕ) : ℚ × ℚ := pick {a | B.Cut u z p k n a}

theorem cuts {u z : Step} {p : Pt} {k n : ℕ} (ex : ∃ a, B.Cut u z p k n a) :
    B.Cut u z p k n (B.marks u z p k n) := by
  have e : {a | B.Cut u z p k n a}.Nonempty := ex
  rw [marks,pick,dite_eq_left e]
  exact e.choose_spec

private theorem marks_eq {u z : Step} {p x : Pt} {k n : ℕ} (ec : res x k = res p k)
    (ev : z.val x = z.val p) : B.marks u z x k n = B.marks u z p k n := by
  unfold marks
  apply congrArg pick
  ext a
  have bump (r : ℚ) : z.bump x k r = z.bump p k r := by simp [Step.bump,ec]
  constructor
  · intro h
    change B.Cut _ _ _ _ _ _ at h ⊢
    exact ⟨h.nn,h.le,by rw [← ev]; exact h.cap,h.width,by rw [← bump]; exact h.yes,
      by rw [← bump]; exact h.no⟩
  · intro h
    change B.Cut _ _ _ _ _ _ at h ⊢
    exact ⟨h.nn,h.le,by rw [ev]; exact h.cap,h.width,by rw [bump]; exact h.yes,
      by rw [bump]; exact h.no⟩

def next (u z : Step) (p : Pt) (k n : ℕ) :=
  z.bump p k (B.marks u z p k n).1

def walk (u : Step) (m : ℕ) (p : Pt) : ℕ → Step :=
  Nat.rec (motive := fun _ => Step) u (fun n z => B.next u z p (m+n) n)

@[simp] theorem walk_start (u : Step) (m : ℕ) (p : Pt) : B.walk u m p 0 = u := rfl

theorem walk_step (u : Step) (m : ℕ) (p : Pt) (n : ℕ) :
    B.walk u m p (n+1) = B.next u (B.walk u m p n) p (m+n) n := rfl

theorem walk_eventually (u : Step) (m : ℕ) (p : Pt) (n : ℕ) :
    ∀ᶠ x in 𝓝 p, B.walk u m x n = B.walk u m p n := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ n ih =>
    filter_upwards [ih,prefix_eventually p (m+n),(B.walk u m p n).val_eventually p]
      with x hx ec ev
    rw [walk_step,walk_step,hx,next,next,B.marks_eq ec ev]
    simp only [Step.bump,ec]

theorem walk_value_continuous (u : Step) (m n : ℕ) :
    Continuous (fun p => (B.walk u m p n).val p) :=
  continuous_step_val.comp ((continuous_locally (fun p => B.walk_eventually u m p n)).prodMk
    continuous_id)

private theorem next_bound (u z : Step) (p : Pt) (k n : ℕ) :
    z.val p ≤ (B.next u z p k n).val p ∧
    (B.next u z p k n).val p ≤ max (z.val p) 1 := by
  rw [next,Step.bump_center]
  by_cases e : ∃ a, B.Cut u z p k n a
  · have h := B.cuts e
    have pos : 0 ≤ ((B.marks u z p k n).1 : ℝ) := by exact_mod_cast h.nn
    have le : ((B.marks u z p k n).1 : ℝ) ≤ ((B.marks u z p k n).2 : ℝ) := by
      exact_mod_cast h.le
    exact ⟨le_add_of_nonneg_right pos,le_max_of_le_right (by linarith [h.cap])⟩
  · have no : ¬ {a | B.Cut u z p k n a}.Nonempty := e
    rw [marks,pick,dite_eq_right no]
    simp

theorem walk_limit (u : Step) (m : ℕ) (p : Pt) :
    Tendsto (fun n => (B.walk u m p n).val p) atTop (𝓝 (peak (B.walk u m p) p)) := by
  apply tendsto_atTop_ciSup
  · exact monotone_nat_of_le_succ fun n => (B.next_bound u (B.walk u m p n) p (m+n) n).1
  · refine ⟨max (u.val p) 1,?_⟩
    rintro _ ⟨n,rfl⟩
    induction n with
    | zero => exact le_max_left _ _
    | succ n ih =>
      exact (B.next_bound u (B.walk u m p n) p (m+n) n).2.trans
        (max_le ih (le_max_right _ _))

end
end M0356.Layer
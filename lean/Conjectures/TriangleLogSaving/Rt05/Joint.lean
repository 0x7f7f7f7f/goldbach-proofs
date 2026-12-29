import Conjectures.TriangleLogSaving.Rt05.Sound
import Conjectures.TriangleLogSaving.Rt05.Steps

/- One extension for each of the 17 rows. The rank maps of their free
   vertices can differ. They agree on the 40 paths, so an endpoint
   decision can be made once, simultaneously for all 17 problems. -/
open Finset JR11Code JG11 RQTenData RQTenRefine
namespace RTFiveNo

def Joint (f : ℕ → ℕ) (s : ℕ) :=
  ∀ j < 17, ∃ σ, Admissible σ (2^j) ∧ Aligned f σ ∧ free (allowed σ) s

variable {f : ℕ → ℕ} {s a : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem paths : ∀ j ∈ range 80,
    source.get (891+j) ∈ RQTenPub.uSet ∧ target.get (891+j) ∈ D := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem joint_move (h : Joint f s) (k c : ℕ) : Joint f (walk (grid 0) k c s) := by
  intro j hj
  obtain ⟨σ,hσ,he,hfree⟩ := h j hj
  have basecase : Admissible σ 0 := by
    refine ⟨hσ.1,hσ.2.1,hσ.2.2.1,?_⟩
    have sub : pick 0 ⊆ pick (2^j) := pick_mono (by simp)
    exact fun i hi => hσ.2.2.2 i (union_subset_union (Subset.refl _) sub hi)
  exact ⟨σ,hσ,he,walk_ok (sound basecase) k c hfree⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
theorem joint_split (h : Joint f s) (lo : 891 ≤ a) (hi : a < 971) :
    Joint f (s ||| otherX (grid 0) a) ∨ Joint f (s ||| (grid 0).atom a) := by
  have loc := paths (a-891) (mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le lo] at loc
  by_cases hq : f (source.get a) = q (target.get a)
  · left
    intro j hj
    obtain ⟨σ,hσ,he,hfree⟩ := h j hj
    have hx := he _ loc.1
    have choice : chosen σ a := distinct hx.1 loc.2 (hx.2.trans hq)
    have hA := (facts hi).2.2.1
    have good := freeElse testX hσ.1 hA.1 hA.2 choice
    refine ⟨σ,hσ,he,join hfree ?_⟩
    change free (allowed σ) (xgroup.get (xindex.get (a % 971)) ^^^ atoms.get (a % 971))
    rw [Nat.mod_eq_of_lt hi]
    exact good
  right
  intro j hj
  obtain ⟨σ,hσ,he,hfree⟩ := h j hj
  refine ⟨σ,hσ,he,join hfree ?_⟩
  change free (allowed σ) (atoms.get (a % 971))
  rw [Nat.mod_eq_of_lt hi]
  intro i hbit
  exact Bool.eq_false_iff.mpr fun hn =>
    hq ((he _ loc.1).2.symm.trans (congrArg q (hbit a hi hn)))

inductive Decision where
  | failAt (j : ℕ) (t : Tree)
  | splitAt (k c a : ℕ) (x y : Decision)

def inspect : Decision → ℕ → Bool
  | .failAt j t, s => decide (j < 17) && RTFiveSteps.verify (grid (2^j)) t s
  | .splitAt k c a x y, s =>
    let d := walk (grid 0) k c s
    decide (891 ≤ a ∧ a < 971) &&
      (inspect x (d ||| otherX (grid 0) a) && inspect y (d ||| (grid 0).atom a))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma impossible (h : Joint f s) (t : Decision) (ht : inspect t s = true) : False := by
  induction t generalizing s with
  | failAt j t =>
    simp only [inspect,Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨σ,hσ,_,hfree⟩ := h j ht.1
    exact Bool.noConfusion (ht.2.symm.trans (RTFiveSteps.reject (sound hσ) t hfree))
  | splitAt k c a x y ihx ihy =>
    simp only [inspect,Bool.and_eq_true,decide_eq_true_eq] at ht
    rcases joint_split (joint_move h k c) ht.1.1 ht.1.2 with h1|h2
    · exact ihx h1 ht.2.1
    exact ihy h2 ht.2.2

end RTFiveNo

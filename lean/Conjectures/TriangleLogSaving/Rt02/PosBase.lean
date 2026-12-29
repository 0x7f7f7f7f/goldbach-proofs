import Conjectures.TriangleLogSaving.Rq10.Positive

/- SPDX-License-Identifier: Apache-2.0
   Adapted from RQ10.Positive. An omitted base row must still be encoded.
   RQTenPub.witness constructs the masks on every row, including that one. -/

open Finset JR11Code RQTenRefine
open RQTenData (pick twist turn sourceF turn_iff pick_mono)

noncomputable section
namespace RTTwoPos

def Relax (i : ℕ) (J : Finset ℕ) : Prop :=
  ∃ g : ℕ → ℕ, turn (sourceF true) g ∧ RQTenPub.short g (RQTenPub.bSet.erase i ∪ J)

def rows : Finset ℕ := {0,10,11,27,108,113,115,124,125,131,137,148,174}
def extra : Finset ℕ := {141,143,172,173}

def Useful (i : ℕ) (W : DB) (j : ℕ) : Prop :=
  ∀ J ⊆ pick (W.get j), Relax i J

def Qualified (i m w : ℕ) : Prop :=
  RQTenPub.certified m false = true ∧
    (∀ j ∈ RQTenPub.bSet.erase i ∪ pick w, RQTenPub.cheap m j = true) ∧
    twist (sourceF true) (q ∘ RQTenPub.unpack m)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem provide {i m : ℕ} {W : DB} {j : ℕ} (h : Qualified i m (W.get j)) :
    Useful i W j := by
  obtain ⟨c,b,t⟩ := h
  intro J hj
  refine ⟨_,(turn_iff _ _).mpr t,RQTenPub.witness c ?_⟩
  intro x hx
  exact b x (union_subset_union (Subset.refl _) hj hx)

/-- A byte per requested mask tells us which certificate covers it. -/
def covers (W : DB) (n : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | k :: ks, a =>
      decide (a % 256 < n ∧ k &&& W.get (a % 256) = k) && covers W n ks (a / 256)

theorem assemble {i n a : ℕ} {W : DB} {ks : List ℕ}
    (yes : ∀ j ∈ range n, Useful i W j) (cover : covers W n ks a = true) :
    ∀ k ∈ ks, Relax i (pick k) := by
  induction ks generalizing a with
  | nil => simp
  | cons k ks ih =>
    rw [covers, Bool.and_eq_true, decide_eq_true_eq] at cover
    intro t ht
    rcases List.mem_cons.mp ht with rfl | h
    · exact yes _ (mem_range.mpr cover.1.1) _ (pick_mono cover.1.2)
    exact ih cover.2 _ h

end RTTwoPos
end

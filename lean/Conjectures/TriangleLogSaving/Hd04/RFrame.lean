import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

open Finset

noncomputable section
namespace HD04

/-- Four indices, ordered as the corners 00, 01, 10, 11. -/
structure Rect (ι : Type) where
  a : ι
  b : ι
  c : ι
  e : ι

namespace Rect
variable {ι : Type}

def In (q : Rect ι) (S : Finset ι) : Prop :=
  q.a ∈ S ∧ q.b ∈ S ∧ q.c ∈ S ∧ q.e ∈ S

def pts (q : Rect ι) : Finset ι := by
  classical
  exact {q.a, q.b, q.c, q.e}

theorem mem_pts {q : Rect ι} {i : ι} :
    i ∈ q.pts ↔ i = q.a ∨ i = q.b ∨ i = q.c ∨ i = q.e := by
  classical
  simp [pts]

theorem In.subset {q : Rect ι} {S : Finset ι} (h : q.In S) : q.pts ⊆ S := by
  intro i hi
  rcases mem_pts.mp hi with rfl | rfl | rfl | rfl
  exact h.1
  exact h.2.1
  exact h.2.2.1
  exact h.2.2.2

theorem In.mono {q : Rect ι} {S T : Finset ι} (h : q.In S) (hs : S ⊆ T) : q.In T :=
  ⟨hs h.1, hs h.2.1, hs h.2.2.1, hs h.2.2.2⟩

theorem card_pts (q : Rect ι) : q.pts.card ≤ 4 := by
  classical
  unfold pts
  refine le_trans (card_insert_le _ _) (Nat.succ_le_succ ?_)
  refine le_trans (card_insert_le _ _) (Nat.succ_le_succ ?_)
  simpa using card_le_two (a := q.c) (b := q.e)

def Sep (Q : Finset (Rect ι)) : Prop :=
  ∀ q ∈ Q, ∀ r ∈ Q, q ≠ r → Disjoint q.pts r.pts

theorem pack (G : Rect ι → Prop) (S : Finset ι) :
    ∃ (Q : Finset (Rect ι)) (R : Finset ι),
      (∀ q ∈ Q, q.In S ∧ G q) ∧ Sep Q ∧ R ⊆ S ∧
      (∀ q, q.In R → ¬ G q) ∧ S.card ≤ R.card + 4 * Q.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∃ q, q.In S ∧ G q
    · obtain ⟨q,hq,hg⟩ := h
      have ha : q.a ∈ q.pts := mem_pts.mpr (.inl rfl)
      have hlt : S \ q.pts ⊂ S :=
        ⟨sdiff_subset, fun hh => (mem_sdiff.mp (hh hq.1)).2 ha⟩
      obtain ⟨Q,R,hQ,hsep,hR,hr,hcard⟩ := ih _ hlt
      have hdis (r : Rect ι) (hr : r ∈ Q) : Disjoint q.pts r.pts := by
        exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp ((hQ r hr).1.subset hy)).2 hx
      have hnot : q ∉ Q := fun he => disjoint_left.mp (hdis q he) ha ha
      refine ⟨insert q Q, R, ?_, ?_, Subset.trans hR hlt.1, hr, ?_⟩
      · intro r hr'
        rcases mem_insert.mp hr' with rfl | h'
        · exact ⟨hq,hg⟩
        · exact ⟨(hQ r h').1.mono hlt.1, (hQ r h').2⟩
      · intro r hr' w hw hne
        rcases mem_insert.mp hr' with rfl | h' <;> rcases mem_insert.mp hw with rfl | hw'
        · exact (hne rfl).elim
        · exact hdis _ hw'
        · exact (hdis _ h').symm
        · exact hsep _ h' _ hw' hne
      · rw [card_insert_of_notMem hnot]
        rw [card_sdiff_of_subset hq.subset] at hcard
        have := q.card_pts
        omega
    · exact ⟨∅, S, by simp, by simp [Sep], Subset.rfl, fun q hq hg => h ⟨q,hq,hg⟩, by simp⟩

end Rect
end HD04

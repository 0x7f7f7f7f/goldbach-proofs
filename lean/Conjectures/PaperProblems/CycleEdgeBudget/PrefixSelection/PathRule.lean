import Conjectures.PaperProblems.CycleEdgeBudget.PrefixSelection.Repair
import Conjectures.PaperProblems.CycleEdgeBudget.PrefixSelection.Piece

namespace CyclePartitionProof

/-!
# Path partition and graph pieces

An independent proof of the two-endpoint path partition, with the extra
option to protect a single vertex, now supplies the path hypothesis of
the graph construction.
-/

open Finset SimpleGraph

namespace PrefixSelection.Routing

open PrefixSelection.Exchange

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {m : ℕ} {E : Finset (Sym2 V)} {P : Fin m → Track G}

def demands (P : Fin m → Track G) : Query V m :=
  fun i => ⟨_,_,(P i).ne,∅,i⟩

def walks (P : Fin m → Track G) : Paths G (demands P) := fun i => (P i).walk

theorem family_of_part (h : Part E P) : OpenFamily G ∅ E (demands P) (walks P) := by
  refine ⟨fun _ => rfl,fun _ => rfl,by simp [Clear],fun i => (P i).simple,?_,?_⟩
  · intro i j hij
    exact Finset.disjoint_left.mpr fun _ hi hj =>
      hij (h.unique (mem_used.mp hi) (mem_used.mp hj))
  · ext e
    constructor
    · intro he
      obtain ⟨i,hi⟩ := h.has he
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_used.mpr hi⟩
    · intro he
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
      exact h.mem (i := i) (mem_used.mp hi)

theorem load_of_part (P : Fin m → Track G) (v : V) :
    hits (demands P) univ v = Exchange.degree P v := by
  rw [hits,card_filter,Exchange.degree]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hn := (P i).ne
  simp only [demands,occ,bit]
  split_ifs <;> grind

variable [Fintype V] [DecidableRel G.Adj]

theorem path_rule (G : SimpleGraph V) [DecidableRel G.Adj] : PathRule G := by
  intro E hE
  have lift {n : ℕ} (T : Fin n → Track G) (ht : Part E T)
      (hb : ∀ v, Exchange.degree T v ≤ 2) :
      ∃ (m : ℕ) (q : Query V m) (P : Paths G q),
        OpenFamily G ∅ E q P ∧ ∀ v, hits q univ v ≤ 2 := by
    exact ⟨n,demands T,walks T,family_of_part ht,fun v => (load_of_part T v).trans_le (hb v)⟩
  rcases E.eq_empty_or_nonempty with rfl|⟨e,he⟩
  · exact lift (n := 0) Fin.elim0 (by simp [Exchange.Part,counts]) (by simp [Exchange.degree])
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨_,P,h,_,hb⟩ := protect G E (fun _ h => G.mem_edgeFinset.mp (hE h)) a
    exact lift P h hb

namespace Growth

variable {k d L : ℕ}

/-- A quantitative cycle partition up to spare edges and a graph on a
strictly smaller carrier. All graph inputs except expansion are numerical. -/
theorem Expands.closed_piece {h : ℝ} (H : Expands G h)
    (hn : 2 ≤ Fintype.card V) (hh : 0 < h) (hr : h ≤ size V)
    (hlog : 16*Real.log (2*size V) ≤ quota (size V) h 8192)
    (hsize : 4 ≤ h/(2*8192)) (hk : 2 ≤ k) (hcap : 8*size V*8192 ≤ (k:ℝ)*h)
    (hd : d = ⌊quota (size V) h 8192⌋₊) (hl : L = ⌊width (size V) h⌋₊)
    (hmin : 32 ≤ d) (hwidth : 16*(2+k+L+1) ≤ d)
    (harea : 64*(Fintype.card V*L) ≤ d*d) :
    ∃ X S C D a b, Result G X k S C D a b ∧
      (univ \ X).card < Fintype.card V ∧
      (a:ℝ)+b+80*(univ \ X).card ≤ 1.06*size V := by
  exact H.piece (path_rule G) hn hh hr hlog hsize hk hcap hd hl hmin hwidth harea

end Growth
end PrefixSelection.Routing

end CyclePartitionProof

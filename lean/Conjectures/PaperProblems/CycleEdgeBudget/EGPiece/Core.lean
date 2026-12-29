import Conjectures.PaperProblems.CycleEdgeBudget.EGPiece.Closure
import Conjectures.PaperProblems.CycleEdgeBudget.EGPiece.Budget
import Conjectures.PaperProblems.CycleEdgeBudget.EGSharp.SampleSpec

namespace CyclePartitionProof

/-!
# Expanding pieces with variable reservoir density

The parity partition in PrefixSelection.Piece needs two routing calls.
The first avoids all marked edges and the second runs inside a sample.
The remaining support lies in the union of the three samples.
-/

open Finset SimpleGraph PrefixSelection.Routing PrefixSelection.Routing.Growth

namespace EGSharp

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X A B F : Finset V} {f g : V → V} {k : ℕ} {D : Finset (Sym2 V)}
  {H p L : ℝ}

private theorem finish (J : Setup G X A B F f g k) (P : Pending G X B f g D)
    (rule : PathRule G) (Z : Joins G B k) (hk : 2 ≤ k) :
    ∃ (C : Finset (Sym2 V)) (m : ℕ), Cover G C m ∧ C ⊆ D ∧
      (∀ e ∈ D \ C, ¬ Touches X e) ∧ 2*m+2*B.card+X.card ≤ 2*Fintype.card V := by
  obtain ⟨T,hsub,hclear,hodd,ht⟩ := P.paths J
  obtain ⟨m,q,W,hp,hload⟩ := rule T (hsub.trans P.subset)
  have hw := hp.avoid hclear
  have cost := hw.cost X hodd hload
  have hm : m ≤ Fintype.card V := by omega
  have h : Assigned G B T q W f g k := ⟨hw,hload,J.marks⟩
  obtain ⟨R,hc,hr⟩ := Z.route_marks h hk hm
  obtain ⟨hd,hs⟩ := P.links h hodd
  refine ⟨_,_,hc,?_,?_,cost⟩
  · intro e he
    rcases mem_union.mp he with h1|h1
    · exact hsub h1
    rcases mem_union.mp h1 with h2|h2
    · exact hd h2
    exact P.inner e (hc.subset he) (hr _ h2)
  · intro e he hx
    obtain ⟨hd',ho⟩ := mem_sdiff.mp he
    apply ho
    rcases ht e hd' hx with h1|h1
    · exact mem_union_left _ h1
    · exact mem_union_right _ (mem_union_left _ (hs h1))

private theorem resolve (J : Setup G X A B F f g k) (rule : PathRule G)
    (ZA : Joins G A k) (ZB : Joins G B k) (hk : 2 ≤ k)
    (hall : Fintype.card V ≤ X.card+A.card+B.card+F.card) :
    ∃ S C D a b, Result G X k S C D a b ∧ a+b ≤ Fintype.card V+F.card := by
  obtain ⟨S,E,h⟩ := J.start
  obtain ⟨a,q,W,hp,hload⟩ := rule E (h.first.trans (fun _ h => (mem_sdiff.mp h).1))
  have hw := hp.avoid h.clear
  have hcost := hw.cost X h.odd hload
  have hm : a ≤ Fintype.card V := by omega
  obtain ⟨R,hc,hd,ha⟩ := ZA.close hw hm (fun v => (hload v).trans hk) (J.marks.degree hk)
  obtain ⟨hsub,pend⟩ := J.advance h hc hd ha
  obtain ⟨D,b,hb,hb',hl,cb⟩ := finish J pend rule ZB hk
  have hs (v) : (adjacentIn S v).card ≤ k := by
    apply le_trans _ (J.marks.degree hk v)
    exact card_le_card fun _ hv => mem_adjacentIn.mpr (h.marked (mem_adjacentIn.mp hv))
  exact ⟨_,_,_,_,_,⟨h.small,hs,h.subset,hc,hb,hsub,hb',hl⟩,by omega⟩

theorem Sample.row (S : Sample G p H B) (E : Expands G H)
    (hn : 2 ≤ Fintype.card V) (hh : 0 < H) (hp : 0 < p) (v : V) :
    p*H/2 ≤ ((B ∩ G.neighborFinset v).card : ℝ) := by
  rw [inter_comm]
  refine le_trans ?_ (S.lower v)
  calc
    _ ≤ 31/32*p*H := by linarith only [mul_pos hp hh]
    _ ≤ _ := mul_le_mul_of_nonneg_left (E.degree hn v) (by positivity)

theorem pieceOf (E : Expands G H) (hn : 2 ≤ Fintype.card V)
    (hh : 0 < H) (hp : 0 < p) (small : p ≤ 1/256)
    (budget : PieceBudget (size V) H p k L)
    (Z : Fin 3 → Finset V) (hsep : Pairwise (fun i j => Disjoint (Z i) (Z j)))
    (hZ : ∀ i, Sample G p H (Z i)) (ZA : Joins G (Z 0) k) (ZB : Joins G (Z 1) k) :
    ∃ X S C D a b, Result G X k S C D a b ∧
      (univ \ X).card < Fintype.card V ∧
      (a:ℝ)+b+38*(univ \ X).card ≤ (1+119*p)*size V := by
  obtain ⟨f,g,M⟩ := marks_of_large (G := G) (B := Z 1) (h := p*H)
    (by decide : 0 < (1 : ℕ)) budget.two (by simpa using budget.quota)
    (by simpa using budget.capacity) (by simpa using (hZ 1).row E hn hh hp)
  let T := Z 0 ∪ Z 1 ∪ Z 2
  let X := univ \ T
  have hXT : Disjoint X T := sdiff_disjoint
  have adj (x : V) : ∃ y ∈ Z 2, G.Adj x y := by
    have hx := (hZ 2).row E hn hh hp x
    have hn' : 0 < (Z 2 ∩ G.neighborFinset x).card := by
      exact Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) hx)
    obtain ⟨y,hy⟩ := card_pos.mp hn'
    simpa using (show ∃ z, z ∈ Z 2 ∧ z ∈ G.neighborFinset x from
      ⟨y,mem_inter.mp hy⟩)
  have J : Setup G X (Z 0) (Z 1) (Z 2) f g k :=
    ⟨hXT.mono_right (subset_union_left.trans subset_union_left),
      hXT.mono_right (subset_union_right.trans subset_union_left),
      hXT.mono_right subset_union_right, hsep (by decide), hsep (by decide),
      hsep (by decide), M, adj⟩
  have ht : T.card ≤ (Z 0).card+(Z 1).card+(Z 2).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have hX : X.card + T.card = Fintype.card V := by
    simpa [X] using card_sdiff_add_card_eq_card (subset_univ T)
  obtain ⟨S,C,D,a,b,parts,cost⟩ := resolve J (path_rule G) ZA ZB budget.two (by omega)
  have rem : univ \ X = T := by ext; simp [X]
  have h0 := (hZ 0).small
  have h1 := (hZ 1).small
  have h2 := (hZ 2).small
  have ht' : (T.card:ℝ) ≤ (Z 0).card+(Z 1).card+((Z 2).card:ℝ) := by exact_mod_cast ht
  have hc : (a:ℝ)+b ≤ size V+(Z 2).card := by unfold size; exact_mod_cast cost
  have hV : 0 < size V := Nat.cast_pos.mpr (by omega)
  refine ⟨X,S,C,D,a,b,parts,?_,?_⟩
  · rw [rem]
    apply Nat.cast_lt (α := ℝ) |>.mp
    change (T.card : ℝ) < size V
    linarith only [ht', h0, h1, h2, hV, mul_le_mul_of_nonneg_right small hV.le]
  · rw [rem]
    linarith only [hc, ht', h0, h1, h2, mul_pos hp hV]

end EGSharp

end CyclePartitionProof

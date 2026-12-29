import Conjectures.PaperProblems.CycleEdgeBudget.PrefixSelection.Stage

namespace CyclePartitionProof

/-!
# A low-cost partition of a piece with expansion

A bound on path endpoint loads suffices for the construction.
All reservoir, incidence and path-closure steps are explicit.
-/

open Finset SimpleGraph

namespace PrefixSelection.Routing

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X A B F : Finset V} {f g : V → V} {k d L m : ℕ} {D E S R : Finset (Sym2 V)}

theorem Marks.subset (M : Marks G B k f g) : marked B f g ⊆ G.edgeFinset := by
  intro e he
  obtain ⟨x,hx,h⟩ := mem_biUnion.mp he
  obtain ⟨hf,hg,_⟩ := M.choices x (mem_sdiff.mp hx).2
  rcases mem_insert.mp h with rfl|h
  · exact G.mem_edgeFinset.mpr hf.2
  · rw [mem_singleton.mp h]
    exact G.mem_edgeFinset.mpr hg.2

structure Pending (G : SimpleGraph V) [DecidableRel G.Adj] (X B : Finset V) (f g : V → V)
    (D : Finset (Sym2 V)) : Prop where
  subset : D ⊆ G.edgeFinset
  even : ∀ x ∈ X, Even (adjacentIn D x).card
  reserve : spokes X f ⊆ D
  excludes : ∀ e ∈ D, Touches X e → Touches B e → e ∈ spokes X f
  outer : ∀ e ∈ marked B f g, ¬ Touches X e → e ∈ D
  inner : ∀ e ∈ G.edgeFinset, Internal B e → e ∈ D

theorem Setup.advance (J : Setup G X A B F f g k) (L0 : Start G X A B f g S E)
    (hc : Cover G (E ∪ R) m) (hd : Disjoint R (marked B f g))
    (ha : ∀ e ∈ R, Touches A e) :
    E ∪ R ⊆ G.edgeFinset \ S ∧ Pending G X B f g ((G.edgeFinset \ S) \ (E ∪ R)) := by
  have hs : E ∪ R ⊆ G.edgeFinset \ S := by
    intro e he
    refine mem_sdiff.mpr ⟨hc.subset he,?_⟩
    rcases mem_union.mp he with h|h
    · exact (mem_sdiff.mp (L0.first h)).2
    · exact fun he => Finset.disjoint_left.mp hd h (L0.marked he)
  refine ⟨hs,fun _ h => (mem_sdiff.mp (mem_sdiff.mp h).1).1,?_,?_,?_,?_,?_⟩
  · intro x hx
    have hsub := card_sub hs x
    have h1 := hc.even x
    have h2 := L0.even x hx
    rw [Nat.even_iff] at h1 h2 ⊢
    omega
  · intro e he
    obtain ⟨hin,ho⟩ := mem_sdiff.mp (L0.reserve he)
    exact mem_sdiff.mpr ⟨hin,fun h => Finset.disjoint_left.mp hd
      ((mem_union.mp h).resolve_left ho) (J.reserve_marked he)⟩
  · intro e he
    obtain ⟨hin,ho⟩ := mem_sdiff.mp he
    exact L0.excludes e (mem_sdiff.mpr ⟨hin,fun h => ho (mem_union_left _ h)⟩)
  · intro e he hx
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨J.marks.subset he,fun h => hx (L0.touch e h)⟩,?_⟩
    exact fun h => (mem_union.mp h).elim (fun h => hx (L0.active e h))
      (fun h => Finset.disjoint_left.mp hd h he)
  · intro e he hb
    have hx := internal_avoids J.xb hb
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨he,fun h => hx (L0.touch e h)⟩,?_⟩
    exact fun h => (mem_union.mp h).elim (fun h => hx (L0.active e h))
      (fun h => internal_avoids J.ab hb (ha e h))

theorem Pending.paths (J : Setup G X A B F f g k) (P : Pending G X B f g D) :
    ∃ T ⊆ D, (∀ e ∈ T, ¬ Touches B e) ∧
      (∀ x ∈ X, ¬ Even (adjacentIn T x).card) ∧
      ∀ e ∈ D, Touches X e → e ∈ T ∨ e ∈ spokes X f := by
  classical
  let T := (D \ spokes X f).filter fun e => Touches X e
  refine ⟨T,fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1,?_,?_,?_⟩
  · intro e he hb
    obtain ⟨hd,hx⟩ := mem_filter.mp he
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hd
    exact h2 (P.excludes _ h1 hx hb)
  · intro x hx
    have eq : adjacentIn T x = adjacentIn (D \ spokes X f) x := by
      ext y
      simp only [mem_adjacentIn,T,mem_filter,touch_pair,hx,true_or,and_true]
    have hs := card_sub P.reserve x
    have ho (z) (hz : z ∈ X) := Finset.disjoint_right.mp J.xb (J.choose hz).1.1
    rw [spoke_row hx ho,ite_eq_left hx] at hs
    have h1 := P.even x hx
    rw [eq,Nat.even_iff]
    rw [Nat.even_iff] at h1
    omega
  · intro e he hx
    by_cases hs : e ∈ spokes X f
    · exact Or.inr hs
    exact Or.inl (mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,hs⟩,hx⟩)

theorem Pending.links (P : Pending G X B f g D)
    {q : Query V m} {W : Paths G q} (h : Assigned G B E q W f g k)
    (ho : ∀ x ∈ X, ¬ Even (adjacentIn E x).card) :
    univ.biUnion (Routing.links q f g) ⊆ D ∧
      spokes X f ⊆ univ.biUnion (Routing.links q f g) := by
  have hx (x) (h1 : x ∈ X) := h.paths.odd x (ho _ h1) (h.bound x)
  constructor
  · intro e he
    by_cases h0 : Touches X e
    · obtain ⟨x,hx',hxe⟩ := h0
      induction e using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · rw [(h.unique_link (hx _ hx')).mp he]
          exact P.reserve (mem_spokes hx')
        · rw [Sym2.eq_swap] at he ⊢
          rw [(h.unique_link (hx _ hx')).mp he]
          exact P.reserve (mem_spokes hx')
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
      exact P.outer _ (h.cross hi).1 h0
  · intro e he
    obtain ⟨x,hx',rfl⟩ := mem_image.mp he
    exact (h.unique_link (hx x hx')).mpr rfl

theorem Pending.finish (J : Setup G X A B F f g k) (P : Pending G X B f g D)
    (rule : PathRule G) (Z : Supply G B d L)
    (hk : 2 ≤ k) (hmin : 32 ≤ d) (hwidth : 16*(k+L+1) ≤ d)
    (harea : 64*(Fintype.card V*L) ≤ d*d) :
    ∃ (C : Finset (Sym2 V)) (m : ℕ), Cover G C m ∧ C ⊆ D ∧
      (∀ e ∈ D \ C, ¬ Touches X e) ∧ 2*m+2*B.card+X.card ≤ 2*Fintype.card V := by
  obtain ⟨T,hsub,hclear,hodd,ht⟩ := P.paths J
  obtain ⟨m,q,W,hp,hload⟩ := rule T (hsub.trans P.subset)
  have hw := hp.avoid hclear
  have cost := hw.cost X hodd hload
  have hm : m ≤ Fintype.card V := by omega
  have h : Assigned G B T q W f g k := ⟨hw,hload,J.marks⟩
  obtain ⟨R,hc,hr⟩ := Z.route_marks h hk hmin hwidth
    ((Nat.mul_le_mul_left 64 (Nat.mul_le_mul_right L hm)).trans harea)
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

structure Result (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (k : ℕ)
    (S C D : Finset (Sym2 V)) (a b : ℕ) : Prop where
  small : S.card ≤ X.card
  degree : ∀ v, (adjacentIn S v).card ≤ k
  spare : S ⊆ G.edgeFinset
  first : Cover G C a
  second : Cover G D b
  clear : C ⊆ G.edgeFinset \ S
  other : D ⊆ (G.edgeFinset \ S) \ C
  left : ∀ e ∈ ((G.edgeFinset \ S) \ C) \ D, ¬ Touches X e

theorem Setup.solve (J : Setup G X A B F f g k) (rule : PathRule G)
    (ZA : Supply G A d L) (ZB : Supply G B d L)
    (hk : 2 ≤ k) (hmin : 32 ≤ d) (hwidth : 16*(2+k+L+1) ≤ d)
    (harea : 64*(Fintype.card V*L) ≤ d*d)
    (hall : Fintype.card V ≤ X.card+A.card+B.card+F.card) :
    ∃ S C D a b, Result G X k S C D a b ∧ a+b ≤ Fintype.card V+F.card := by
  obtain ⟨S,E,h⟩ := J.start
  obtain ⟨a,q,W,hp,hload⟩ := rule E (h.first.trans (fun _ h => (mem_sdiff.mp h).1))
  have hw := hp.avoid h.clear
  have hcost := hw.cost X h.odd hload
  have hm : a ≤ Fintype.card V := by omega
  obtain ⟨R,hc,hd,ha,_⟩ := ZA.close hw hmin hwidth
    ((Nat.mul_le_mul_left 64 (Nat.mul_le_mul_right L hm)).trans harea) hload (J.marks.degree hk)
  obtain ⟨hsub,pend⟩ := J.advance h hc hd ha
  obtain ⟨D,b,hb,hb',hl,cb⟩ := pend.finish J rule ZB hk hmin (by omega) harea
  have hs (v) : (adjacentIn S v).card ≤ k := by
    apply le_trans _ (J.marks.degree hk v)
    exact card_le_card fun _ hv => mem_adjacentIn.mpr (h.marked (mem_adjacentIn.mp hv))
  exact ⟨_,_,_,_,_,⟨h.small,hs,h.subset,hc,hb,hsub,hb',hl⟩,by omega⟩


namespace Growth
noncomputable section

/-- At the fixed sampling rate 1/8192 the residual graph plus both
families of closed paths cost at most 1.06 times the order, provided an
inductive cost of 80 per vertex is available on the small residual set. -/
theorem Expands.piece {h : ℝ} (H : Expands G h) (rule : PathRule G)
    (hn : 2 ≤ Fintype.card V) (hh : 0 < h) (hr : h ≤ size V)
    (hlog : 16*Real.log (2*size V) ≤ quota (size V) h 8192)
    (hsize : 4 ≤ h/(2*8192)) (hk : 2 ≤ k) (hcap : 8*size V*8192 ≤ (k:ℝ)*h)
    (hd : d = ⌊quota (size V) h 8192⌋₊) (hl : L = ⌊width (size V) h⌋₊)
    (hmin : 32 ≤ d) (hwidth : 16*(2+k+L+1) ≤ d)
    (harea : 64*(Fintype.card V*L) ≤ d*d) :
    ∃ X S C D a b, Result G X k S C D a b ∧
      (univ \ X).card < Fintype.card V ∧
      (a:ℝ)+b+80*(univ \ X).card ≤ 1.06*size V := by
  obtain ⟨Z,hsep,hZ⟩ := H.reservoirs hn hh hr (by norm_num : 3 ≤ 8192) hlog
  obtain ⟨f,g,M⟩ := marks_of_large (by norm_num : 0 < 8192) hk
    (by norm_num at hsize ⊢; exact hsize) (by norm_num at hcap ⊢; exact hcap) (hZ 1).2.1
  let T := Z 0 ∪ Z 1 ∪ Z 2
  let X := univ \ T
  have hXT : Disjoint X T := sdiff_disjoint
  have adj (x : V) : ∃ y ∈ Z 2, G.Adj x y := by
    have hx := (hZ 2).2.1 x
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
  obtain ⟨ZA⟩ := (hZ 0).2.2
  obtain ⟨ZB⟩ := (hZ 1).2.2
  subst d L
  obtain ⟨S,C,D,a,b,parts,cost⟩ := J.solve rule ZA ZB hk hmin hwidth harea (by omega)
  have rem : univ \ X = T := by ext; simp [X]
  have h0 := (hZ 0).1
  have h1 := (hZ 1).1
  have h2 := (hZ 2).1
  norm_num at h0 h1 h2
  have ht' : (T.card:ℝ) ≤ (Z 0).card+(Z 1).card+((Z 2).card:ℝ) := by exact_mod_cast ht
  have hc : (a:ℝ)+b ≤ size V+(Z 2).card := by unfold size; exact_mod_cast cost
  refine ⟨_,_,_,_,_,_,parts,?_,?_⟩
  · rw [rem]
    have hp : 0 < size V := Nat.cast_pos.mpr (by omega)
    exact Nat.cast_lt (α := ℝ) |>.mp (show (T.card:ℝ) < size V by linarith)
  · rw [rem]
    have hp : 0 < size V := Nat.cast_pos.mpr (by omega)
    linarith

end
end Growth

end PrefixSelection.Routing

end CyclePartitionProof

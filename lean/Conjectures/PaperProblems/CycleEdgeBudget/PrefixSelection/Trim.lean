import Conjectures.PaperProblems.CycleEdgeBudget.PrefixSelection.PathRule

namespace CyclePartitionProof

/-!
# Preparing a heavy bipartite side for closure

Trim a single edge from every end outside the active class. The number of
removed edges is charged only to endpoints in the small side. Nil remnants
are harmless and excluded when counting demands.
-/

open Finset SimpleGraph

namespace PrefixSelection.Trim

open PrefixSelection.Routing

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {X Y : Finset V} {E : Finset (Sym2 V)} {a b : V}

def Side (E : Finset (Sym2 V)) (X Y : Finset V) :=
  ∀ x y, s(x,y) ∈ E → x ∈ X ∨ (x ∈ Y ∧ y ∈ X)

def fee (Y : Finset V) (x : V) := if x ∈ Y then 1 else 0

/-- If the initial vertex is not in the active class, remove the first
edge. The endpoint condition also covers the trivial path at an active vertex. -/
lemma peel (H : Side E X Y) {p : G.Walk a b} (hp : p.IsPath)
    (sub : used p ⊆ E) (ha : a ≠ b ∨ a ∈ X) :
    ∃ (x : V) (q : G.Walk x b), q.IsPath ∧ x ∈ X ∧ used q ⊆ used p ∧
      (used p \ used q).card ≤ fee Y a := by
  by_cases h : a ∈ X
  · exact ⟨a,p,hp,h,subset_rfl,by simp⟩
  have hn := ha.resolve_right h
  cases p with
  | nil => exact (hn rfl).elim
  | @cons _ v _ huv q =>
    have he : s(a,v) ∈ E := sub (by simp)
    obtain ⟨hy,hv⟩ := (H _ _ he).resolve_left h
    refine ⟨v,q,hp.of_cons,hv,?_,?_⟩
    · intro e he
      exact mem_used.mpr (List.mem_cons_of_mem _ (mem_used.mp he))
    · have hs : used (Walk.cons huv q) \ used q ⊆ {s(a,v)} := by
        intro e hh
        obtain ⟨h1,h2⟩ := mem_sdiff.mp hh
        exact mem_singleton.mpr ((List.mem_cons.mp (mem_used.mp h1)).resolve_right
          (fun h => h2 (mem_used.mpr h)))
      simpa [fee,hy] using card_le_card hs

lemma reverse (p : G.Walk a b) : used p.reverse = used p := by ext; simp

/-- The two trimmed ends are active even when the surviving path is nil. -/
theorem trim (H : Side E X Y) {p : G.Walk a b} (hp : p.IsPath) (sub : used p ⊆ E)
    (hn : a ≠ b) :
    ∃ (x y : V) (r : G.Walk x y), r.IsPath ∧ x ∈ X ∧ y ∈ X ∧ used r ⊆ used p ∧
      (used p \ used r).card ≤ fee Y a + fee Y b := by
  obtain ⟨x,q,hq,hx,hs,h1⟩ := peel H hp sub (Or.inl hn)
  have hd : b ≠ x ∨ b ∈ X := by
    by_cases h : b = x
    · exact Or.inr (h.symm ▸ hx)
    · exact Or.inl h
  obtain ⟨y,t,ht,hy,hsub,h2⟩ := peel H (q.isPath_reverse_iff.mpr hq)
    (by rw [reverse]; exact hs.trans sub) hd
  rw [reverse] at hsub h2
  refine ⟨x,y,t.reverse,t.isPath_reverse_iff.mpr ht,hx,hy,?_,?_⟩
  · rw [reverse]
    exact hsub.trans hs
  · rw [reverse,card_sdiff_of_subset (hsub.trans hs)]
    rw [card_sdiff_of_subset hs] at h1
    rw [card_sdiff_of_subset hsub] at h2
    omega

variable {m : ℕ} {q : Query V m} {P : Paths G q}

lemma charges (q : Query V m) (S : Finset V) (cap : ∀ v, hits q univ v ≤ 2) :
    (∑ i, (fee S (q i).src + fee S (q i).dst)) ≤ 2*S.card := by
  have fees (v) : fee S v = ∑ x ∈ S, if x = v then 1 else 0 := by simp [fee]
  calc
    _ = ∑ x ∈ S, hits q univ x := by
      simp only [fees,← Finset.sum_add_distrib,hits,card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
      have := (q i).ne
      split_ifs <;> grind
    _ ≤ ∑ _ ∈ S, 2 := sum_le_sum fun x _ => cap x
    _ = _ := by simp [mul_comm]

lemma endpoints (H : Side E X Y) (h : OpenFamily G ∅ E q P) (i : Fin m) :
    (q i).src ∈ X ∪ Y ∧ (q i).dst ∈ X ∪ Y := by
  have he (v : V) (hv : v ∈ (P i).support) : v ∈ X ∪ Y := by
    obtain ⟨e,he,hv⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil
      (Walk.not_nil_of_ne (q i).ne)).mp hv
    have he' : e ∈ E := by
      rw [h.covers]
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_used.mpr he⟩
    have first (v w) (he : s(v,w) ∈ E) : v ∈ X ∪ Y :=
      mem_union.mpr ((H _ _ he).imp_right And.left)
    induction e using Sym2.ind with
    | _ u w =>
      rcases Sym2.mem_iff.mp hv with rfl|rfl
      · exact first _ _ he'
      · exact first _ _ (Sym2.eq_swap ▸ he')
  exact ⟨he _ (P i).start_mem_support,he _ (P i).end_mem_support⟩

lemma path_budget (H : Side E X Y) (h : OpenFamily G ∅ E q P)
    (cap : ∀ v, hits q univ v ≤ 2) : m ≤ X.card + Y.card := by
  have b := charges q (X ∪ Y) cap
  have h2 (i) : fee (X ∪ Y) (q i).src + fee (X ∪ Y) (q i).dst = 2 := by
    simp [fee,(endpoints H h i).1,(endpoints H h i).2]
  simp only [h2,Finset.sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at b
  have := card_union_le X Y
  omega

variable [Fintype V] [DecidableRel G.Adj]

/-- A side splits into at most 2|Y| single edges and at most |X|+|Y|
pairwise edge-disjoint paths with both ends in X. -/
theorem prepare (H : Side E X Y) (sub : E ⊆ G.edgeFinset) :
    ∃ (m : ℕ) (a b : Fin m → V) (P : ∀ i, G.Walk (a i) (b i)),
      m ≤ X.card + Y.card ∧ (∀ i, (P i).IsPath ∧ a i ∈ X ∧ b i ∈ X ∧ used (P i) ⊆ E) ∧
      (Pairwise fun i j => Disjoint (used (P i)) (used (P j))) ∧
      (E \ univ.biUnion (fun i => used (P i))).card ≤ 2*Y.card := by
  obtain ⟨m,q,Q,h,cap⟩ := path_rule G E sub
  have each (i) : used (Q i) ⊆ E := by
    rw [h.covers]
    exact fun _ he => mem_biUnion.mpr ⟨i,mem_univ _,he⟩
  choose a b P hp using fun i => trim H (h.simple i) (each i) (q i).ne
  have part (i) := (hp i).2.2.2.1
  refine ⟨m,a,b,P,path_budget H h cap,fun i =>
    ⟨(hp i).1,(hp i).2.1,(hp i).2.2.1,(part i).trans (each i)⟩,
    fun i j hij => (h.apart hij).mono (part i) (part j),?_⟩
  have leftover : E \ univ.biUnion (fun i => used (P i)) ⊆
      univ.biUnion (fun i => used (Q i) \ used (P i)) := by
    intro e he
    obtain ⟨hin,hout⟩ := mem_sdiff.mp he
    rw [h.covers] at hin
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp hin
    exact mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨he,fun h =>
      hout (mem_biUnion.mpr ⟨i,hi,h⟩)⟩⟩
  exact (card_le_card leftover).trans (card_biUnion_le.trans
    ((sum_le_sum fun i _ => (hp i).2.2.2.2).trans (charges q Y cap)))

end PrefixSelection.Trim

end CyclePartitionProof

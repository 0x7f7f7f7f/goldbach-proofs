import Mathlib

namespace CyclePartitionProof

/-!
Long cycles from the edge count of a finite simple graph.

The rotation and deletion argument is due to Woodall. Here the induction
runs over vertex subsets of a fixed ambient graph. The degree estimate
counts each ordered incidence separately, so there is no need to transfer
walks between induced graphs.
-/

namespace EGReview
open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V} {x y : V} {k : ℕ}

/-- The initial segment through position i is reversed while all later
positions stay fixed. -/
private def turn (i j : ℕ) : ℕ := if j ≤ i then i - j else j

private theorem turn_lt {i j : ℕ} (hi : i < k) (hj : j < k) : turn i j < k := by
  unfold turn
  split <;> omega

private theorem turn_inj (i : ℕ) : Function.Injective (turn i) := by
  intro j l
  unfold turn
  split_ifs <;> omega

private def pivot (p : G.Walk x y) (i : ℕ) (e : G.Adj x (p.getVert (i + 1))) :
    G.Walk (p.getVert i) y :=
  (p.take i).reverse.append (Walk.cons e (p.drop (i + 1)))

private theorem pivot_length {p : G.Walk x y} {i : ℕ} (hi : i < p.length)
    (e : G.Adj x (p.getVert (i + 1))) : (pivot p i e).length = p.length := by
  rw [pivot, Walk.length_append, Walk.length_reverse, Walk.take_length,
    inf_eq_left.mpr hi.le, Walk.length_cons, Walk.drop_length]
  omega

private theorem pivot_vertex {p : G.Walk x y} {i : ℕ} (hi : i < p.length)
    (e : G.Adj x (p.getVert (i + 1))) (j : ℕ) :
    (pivot p i e).getVert j = p.getVert (turn i j) := by
  rw [pivot, Walk.getVert_append', Walk.length_reverse, Walk.take_length,
    inf_eq_left.mpr hi.le, turn]
  split
  · rw [Walk.getVert_reverse, Walk.take_length, inf_eq_left.mpr hi.le,
      Walk.take_getVert, inf_eq_right.mpr (Nat.sub_le _ _)]
  · rw [Walk.getVert_cons _ _ (by omega), Walk.drop_getVert]
    congr 1
    omega

private theorem pivot_path {p : G.Walk x y} (hp : p.IsPath) {i : ℕ} (hi : i < p.length)
    (e : G.Adj x (p.getVert (i + 1))) : (pivot p i e).IsPath := by
  apply (Walk.IsPath.getVert_injOn_iff _).mp
  intro j hj l hl he
  change j ≤ (pivot p i e).length at hj
  change l ≤ (pivot p i e).length at hl
  rw [pivot_length hi] at hj hl
  rw [pivot_vertex hi, pivot_vertex hi] at he
  apply turn_inj i
  exact hp.getVert_injOn (show turn i j ≤ p.length from
    Nat.le_of_lt_succ (turn_lt (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_le hj)))
    (show turn i l ≤ p.length from
      Nat.le_of_lt_succ (turn_lt (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_le hl))) he

private def Inside (S : Finset V) (p : G.Walk x y) : Prop := ∀ i : ℕ, p.getVert i ∈ S

private def Longest (S : Finset V) (p : G.Walk x y) : Prop :=
  ∀ {u v : V} (q : G.Walk u v), q.IsPath → Inside S q → q.length ≤ p.length

private theorem neighbor_index {S : Finset V} {p : G.Walk x y}
    (hp : p.IsPath) (hs : Inside S p) (hm : Longest S p)
    {z : V} (hz : z ∈ S) (he : G.Adj x z) :
    ∃ i < p.length, p.getVert (i + 1) = z := by
  have hmem : z ∈ p.support := by
    by_contra hn
    have hq : Inside S (Walk.cons he.symm p) := by
      intro i
      cases i with
      | zero => rwa [Walk.getVert_zero]
      | succ j => exact hs j
    have hle := hm _ (hp.cons hn (h := he.symm)) hq
    rw [Walk.length_cons] at hle
    omega
  obtain ⟨i, hi, hle⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
  cases i with
  | zero =>
    rw [Walk.getVert_zero] at hi
    exact (he.ne hi).elim
  | succ j => exact ⟨j, hle, hi⟩

/-- Closing an initial subpath longer than one edge creates a simple cycle. -/
private theorem chord_lt (hk : 2 ≤ k)
    (hc : ∀ z (c : G.Walk z z), c.IsCycle → c.length ≤ k)
    {p : G.Walk x y} (hp : p.IsPath) {j : ℕ} (hj : j ≤ p.length)
    (h : G.Adj x (p.getVert j)) : j < k := by
  by_contra! hge
  have hcyc : (Walk.cons h.symm (p.take j)).IsCycle := by
    refine (Walk.cons_isCycle_iff _ _).mpr ⟨hp.take _, fun hmem => ?_⟩
    rw [Sym2.eq_swap] at hmem
    have he := (hp.take j).length_eq_one_of_mem_edges hmem
    rw [Walk.take_length, inf_eq_left.mpr hj] at he
    omega
  have hle := hc _ _ hcyc
  rw [Walk.length_cons, Walk.take_length, inf_eq_left.mpr hj] at hle
  omega

private def degIn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) : ℕ :=
  (S.filter (G.Adj x)).card

/-- Among longest paths that stay in S, maximize the initial vertex degree in S. -/
private theorem best_path [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hs : S.Nonempty) :
    ∃ (x y : V) (p : G.Walk x y), p.IsPath ∧ Inside S p ∧ Longest S p ∧
      ∀ {u v : V} (q : G.Walk u v), q.IsPath → Inside S q → q.length = p.length →
        degIn G S u ≤ degIn G S x := by
  classical
  let T := Σ u : V, Σ v : V, G.Path u v
  let P := univ.filter (fun t : T => Inside S t.2.2.val)
  let len (t : T) := t.2.2.val.length
  have hP : P.Nonempty := by
    obtain ⟨u, hu⟩ := hs
    refine ⟨⟨u, u, Walk.nil, Walk.IsPath.nil⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro i
    exact hu
  obtain ⟨top, htop, hmax⟩ := P.exists_max_image len hP
  let Q := P.filter (fun t => len t = len top)
  have hQ : Q.Nonempty := ⟨top, mem_filter.mpr ⟨htop, rfl⟩⟩
  obtain ⟨t, ht, hd⟩ := Q.exists_max_image (fun s : T => degIn G S s.1) hQ
  obtain ⟨htP, hlen⟩ := mem_filter.mp ht
  refine ⟨t.1, t.2.1, t.2.2.val, t.2.2.property, (mem_filter.mp htP).2, ?_, ?_⟩
  · intro u v q hq hqs
    exact (hmax ⟨u, v, q, hq⟩ (mem_filter.mpr ⟨mem_univ _, hqs⟩)).trans hlen.ge
  · intro u v q hq hqs he
    exact hd ⟨u, v, q, hq⟩ (mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, hqs⟩, he.trans hlen⟩)

section Counting
variable [DecidableRel G.Adj]

/-- A nonempty block W of deletable vertices. Their neighbors in S lie
in one common initial segment X of at most k vertices. -/
private theorem deletion_block [Fintype V] (hk : 2 ≤ k)
    (hc : ∀ z (c : G.Walk z z), c.IsCycle → c.length ≤ k)
    {S : Finset V} (hS : ∃ u ∈ S, 0 < degIn G S u) :
    ∃ W X : Finset V, W ⊆ X ∧ X ⊆ S ∧ 0 < W.card ∧ W.card < S.card ∧ X.card ≤ k ∧
      (∀ w ∈ W, degIn G S w ≤ W.card) ∧
      ∀ w ∈ W, ∀ z ∈ S, G.Adj w z → z ∈ X := by
  classical
  obtain ⟨u, hu, hdu⟩ := hS
  obtain ⟨x, y, p, hp, hs, hm, hd⟩ := best_path G ⟨u, hu⟩
  have hpos : 0 < degIn G S x := by
    by_cases he : p.length = 0
    · exact hdu.trans_le (hd (Walk.nil : G.Walk u u) Walk.IsPath.nil (fun _ => hu) he.symm)
    have hadj := p.adj_getVert_succ (Nat.pos_of_ne_zero he)
    rw [Walk.getVert_zero] at hadj
    exact card_pos.mpr ⟨_, mem_filter.mpr ⟨hs 1, hadj⟩⟩
  let I := (range p.length).filter (fun i => G.Adj x (p.getVert (i + 1)))
  let W := I.image p.getVert
  let X := (range k).image p.getVert
  have hI {i : ℕ} (hi : i ∈ I) : i < p.length ∧ G.Adj x (p.getVert (i + 1)) :=
    ⟨mem_range.mp (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
  have hcard : W.card = degIn G S x := by
    have hn : S.filter (G.Adj x) = I.image (fun i => p.getVert (i + 1)) := by
      ext z
      constructor
      · intro hz
        obtain ⟨hzS, hzAdj⟩ := mem_filter.mp hz
        obtain ⟨i, hi, rfl⟩ := neighbor_index hp hs hm hzS hzAdj
        exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, hzAdj⟩, rfl⟩
      · intro hz
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
        exact mem_filter.mpr ⟨hs _, (hI hi).2⟩
    rw [degIn, hn]
    refine (card_image_iff.mpr ?_).trans (card_image_iff.mpr ?_).symm
    · intro i hi j hj hij
      exact hp.getVert_injOn (show i ≤ p.length from (hI hi).1.le)
        (show j ≤ p.length from (hI hj).1.le) hij
    · intro i hi j hj hij
      exact Nat.succ.inj (hp.getVert_injOn (show i + 1 ≤ p.length from (hI hi).1)
        (show j + 1 ≤ p.length from (hI hj).1) hij)
  have hlt : degIn G S x < S.card := by
    apply card_lt_card
    refine ⟨filter_subset _ _, fun hsub => ?_⟩
    have hx := hs 0
    rw [Walk.getVert_zero] at hx
    exact (mem_filter.mp (hsub hx)).2.ne rfl
  refine ⟨W, X, ?_, ?_, hcard.symm ▸ hpos, hcard.trans_lt hlt, ?_, ?_⟩
  · intro w hw
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    obtain ⟨hil, he⟩ := hI hi
    have hi' := chord_lt hk hc hp (show i + 1 ≤ p.length from hil) he
    exact mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩
  · intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    exact hs i
  · exact card_image_le.trans (card_range _).le
  · have hr (w : V) (hw : w ∈ W) : degIn G S w ≤ W.card ∧
        ∀ z ∈ S, G.Adj w z → z ∈ X := by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
      obtain ⟨hil, he⟩ := hI hi
      let q := pivot p i he
      have hq : q.IsPath := pivot_path hp hil he
      have hlen : q.length = p.length := pivot_length hil he
      have hqs : Inside S q := by
        intro j
        change (pivot p i he).getVert j ∈ S
        rw [pivot_vertex hil]
        exact hs _
      refine ⟨(hd q hq hqs hlen).trans hcard.ge, ?_⟩
      intro z hz ha
      have hqm : Longest S q := by
        intro a b t ht hts
        exact (hm t ht hts).trans hlen.ge
      obtain ⟨j, hj, rfl⟩ := neighbor_index hq hqs hqm hz ha
      have hj' := chord_lt hk hc hq (show j + 1 ≤ q.length from hj) ha
      have hi' := chord_lt hk hc hp (show i + 1 ≤ p.length from hil) he
      exact mem_image.mpr ⟨turn i (j + 1), mem_range.mpr (turn_lt (by omega) hj'),
        (pivot_vertex hil he _).symm⟩
    exact ⟨fun w hw => (hr w hw).1, fun w hw => (hr w hw).2⟩

/-- At most W.card ordered incidences are lost at each vertex of X.
The argument counts both directions of every removed edge. -/
private theorem delete_cost [DecidableEq V]
    {W X S : Finset V} (hWX : W ⊆ X) (hXS : X ⊆ S)
    (hd : ∀ w ∈ W, degIn G S w ≤ W.card)
    (hn : ∀ w ∈ W, ∀ z ∈ S, G.Adj w z → z ∈ X) :
    ∑ v ∈ S, degIn G S v ≤ (∑ v ∈ S \ W, degIn G (S \ W) v) + X.card * W.card := by
  let T := S \ W
  have hT : T ⊆ S := sdiff_subset
  have bound (v : V) (hv : v ∈ S) : degIn G S v ≤
      (if v ∈ T then degIn G T v else 0) + (if v ∈ X then W.card else 0) := by
    by_cases hw : v ∈ W
    · rw [ite_eq_left (hWX hw)]
      exact (hd v hw).trans (Nat.le_add_left _ _)
    have hvt : v ∈ T := mem_sdiff.mpr ⟨hv, hw⟩
    rw [ite_eq_left hvt]
    by_cases hx : v ∈ X
    · rw [ite_eq_left hx]
      apply le_trans _ (card_union_le (T.filter (G.Adj v)) W)
      apply card_le_card
      intro z hz
      obtain ⟨hzS, hzAdj⟩ := mem_filter.mp hz
      rcases em (z ∈ W) with h | h
      · exact mem_union.mpr (.inr h)
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzS, h⟩, hzAdj⟩))
    · rw [ite_eq_right hx, add_zero]
      apply card_le_card
      intro z hz
      obtain ⟨hzS, hzAdj⟩ := mem_filter.mp hz
      have hzw : z ∉ W := fun h => hx (hn z h v hv hzAdj.symm)
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzS, hzw⟩, hzAdj⟩
  refine (sum_le_sum bound).trans ?_
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, filter_mem_eq_inter,
    inter_eq_right.mpr hT, filter_mem_eq_inter, inter_eq_right.mpr hXS,
    sum_const, smul_eq_mul]

private theorem density_bound [Fintype V] (hk : 2 ≤ k)
    (hc : ∀ z (c : G.Walk z z), c.IsCycle → c.length ≤ k) (S : Finset V) :
    ∑ v ∈ S, degIn G S v ≤ k * (S.card - 1) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∃ u ∈ S, 0 < degIn G S u
    · obtain ⟨W, X, hWX, hXS, hp, hl, hX, hd, hn⟩ := deletion_block hk hc h
      have hWS : W ⊆ S := fun _ hw => hXS (hWX hw)
      have hsmall : S \ W ⊂ S := by
        refine ⟨sdiff_subset, fun hsub => ?_⟩
        obtain ⟨w, hw⟩ := card_pos.mp hp
        exact (mem_sdiff.mp (hsub (hWS hw))).2 hw
      refine (delete_cost hWX hXS hd hn).trans ?_
      refine (Nat.add_le_add (ih _ hsmall) (Nat.mul_le_mul_right W.card hX)).trans ?_
      rw [← Nat.mul_add, card_sdiff_of_subset hWS,
        show S.card - W.card - 1 + W.card = S.card - 1 by omega]
    · have hz : ∑ v ∈ S, degIn G S v = 0 := by
        apply sum_eq_zero
        intro v hv
        exact Nat.eq_zero_of_not_pos (fun hpos => h ⟨v, hv, hpos⟩)
      rw [hz]
      exact Nat.zero_le _

end Counting

variable [Fintype V]

/-- If the circumference is at most k, the edge count is at most k(n-1)/2.
This formulation also includes forests and the empty vertex type. -/
theorem edge_count_of_cycle_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hk : 2 ≤ k) (hc : ∀ z (c : G.Walk z z), c.IsCycle → c.length ≤ k) :
    2 * G.edgeFinset.card ≤ k * (Fintype.card V - 1) := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  simpa only [SimpleGraph.degree, neighborFinset_eq_filter, degIn, card_univ] using
    density_bound hk hc univ

/-- The Erdős–Gallai long-cycle theorem with a strict edge threshold. -/
theorem erdos_gallai (G : SimpleGraph V) [DecidableRel G.Adj] (hk : 3 ≤ k)
    (hm : (k - 1) * (Fintype.card V - 1) < 2 * G.edgeFinset.card) :
    ∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ k ≤ p.length := by
  by_contra! h
  apply (not_le_of_gt hm)
  apply edge_count_of_cycle_bound G (by omega)
  intro x p hp
  have := h x p hp
  omega

/-- In the dense case a cycle has length at least the average degree. -/
theorem long_cycle (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : Fintype.card V < G.edgeFinset.card) :
    ∃ (x : V) (p : G.Walk x x), p.IsCycle ∧
      2 * G.edgeFinset.card ≤ p.length * Fintype.card V := by
  have hn : 0 < Fintype.card V := by
    by_contra! h
    have hl := G.card_edgeFinset_le_card_choose_two
    rw [le_antisymm h (Nat.zero_le _)] at hl
    change G.edgeFinset.card ≤ 0 at hl
    omega
  let m := G.edgeFinset.card
  let n := Fintype.card V
  change n < m at hm
  change 0 < n at hn
  let d := (2 * m - 1) / n
  have hd : 2 ≤ d := (Nat.le_div_iff_mul_le hn).mpr (by omega)
  have hsmall : (d + 1 - 1) * (n - 1) < 2 * m := by
    rw [Nat.add_sub_cancel]
    exact (Nat.mul_le_mul_left d (Nat.sub_le n 1)).trans_lt
      ((Nat.div_mul_le_self (2 * m - 1) n).trans_lt (by omega))
  obtain ⟨x, p, hp, hl⟩ := erdos_gallai G (k := d + 1) (by omega) hsmall
  have hlarge : 2 * m - 1 < p.length * n := (Nat.div_lt_iff_lt_mul hn).mp hl
  exact ⟨x, p, hp, show 2 * m ≤ p.length * n by omega⟩

end EGReview

end CyclePartitionProof

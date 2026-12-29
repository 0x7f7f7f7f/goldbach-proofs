import Mathlib

namespace CyclePartitionProof

/-!
A depth-first separator for graphs with no long cycle.

The active component meets the stack only at its current vertex. Descend
into a large child component, or combine whole small child components.
Their remaining neighbors lie in one short segment of the current stack.
-/

namespace EGReview
open SimpleGraph Finset

private def Stable {V : Type*} (G : SimpleGraph V) (S A : Finset V) : Prop :=
  ∀ u ∈ A, ∀ v ∈ S, G.Adj u v → v ∈ A

private def Linked {V : Type*} (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∈ A

variable {V : Type*} {G : SimpleGraph V} {S A C : Finset V} {x y : V} {L T : ℕ}

private theorem stable_walk (h : Stable G S A) (p : G.Walk x y)
    (hx : x ∈ A) (hp : ∀ w ∈ p.support, w ∈ S) : ∀ w ∈ p.support, w ∈ A := by
  induction p with
  | nil => simpa using hx
  | @cons u v w e q ih =>
    rw [Walk.support_cons] at hp ⊢
    have hq : ∀ z ∈ q.support, z ∈ S := fun z hz => hp z (List.mem_cons_of_mem _ hz)
    have hv := h u hx v (hq v q.start_mem_support) e
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx
    · exact ih hv hq z hz

private theorem component (G : SimpleGraph V) (hx : x ∈ S) :
    ∃ D ⊆ S, x ∈ D ∧ Stable G S D ∧ Linked G D := by
  classical
  let D := S.filter fun u => ∃ p : G.Walk u x, ∀ w ∈ p.support, w ∈ S
  have hD : Stable G S D := by
    intro u hu v hv he
    obtain ⟨p, hp⟩ := (mem_filter.mp hu).2
    refine mem_filter.mpr ⟨hv, Walk.cons he.symm p, ?_⟩
    intro w hw
    rw [Walk.support_cons] at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hv
    · exact hp w hw
  refine ⟨D, filter_subset _ _, mem_filter.mpr ⟨hx, Walk.nil, by simpa using hx⟩, hD, ?_⟩
  intro u hu v hv
  obtain ⟨p, hp⟩ := (mem_filter.mp hu).2
  obtain ⟨q, hq⟩ := (mem_filter.mp hv).2
  refine ⟨p.append q.reverse, stable_walk hD _ hu ?_⟩
  intro w hw
  rcases (Walk.mem_support_append_iff _ _).mp hw with hw | hw
  · exact hp w hw
  · exact hq w (by simpa using hw)

variable [DecidableEq V]

/-- Either one connected component is large, or a union of components
has order in [L, 2L). -/
private theorem group_or_large (G : SimpleGraph V) (hL : 0 < L) (hs : L ≤ S.card) :
    ∃ D ⊆ S, L ≤ D.card ∧ Stable G S D ∧ (D.card < 2 * L ∨ Linked G D) := by
  classical
  let F := S.powerset.filter fun A => Stable G S A ∧ A.card < L
  have hF : F.Nonempty := by
    exact ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [Stable], by simpa using hL⟩⟩
  obtain ⟨A, hA, hmax⟩ := F.exists_max_image Finset.card hF
  obtain ⟨hAs, hstable, hsmall⟩ := mem_filter.mp hA
  have hsub := mem_powerset.mp hAs
  obtain ⟨z, hz, hzA⟩ := not_subset.mp (show ¬ S ⊆ A from
    fun h => (not_lt_of_ge (hs.trans (card_le_card h))) hsmall)
  obtain ⟨D, hD, hzD, hclosed, hlinked⟩ := component G hz
  by_cases hd : L ≤ D.card
  · exact ⟨D, hD, hd, hclosed, .inr hlinked⟩
  have hu : A ∪ D ⊆ S := union_subset hsub hD
  have hc : Stable G S (A ∪ D) := by
    intro u ha v hv e
    rcases mem_union.mp ha with ha | ha
    · exact mem_union.mpr (.inl (hstable u ha v hv e))
    · exact mem_union.mpr (.inr (hclosed u ha v hv e))
  refine ⟨A ∪ D, hu, ?_, hc, .inl ((card_union_le _ _).trans_lt (by omega))⟩
  by_contra! h
  have hlt : A.card < (A ∪ D).card := card_lt_card
    ⟨subset_union_left, fun hh => hzA (hh (mem_union.mpr (.inr hzD)))⟩
  exact (not_le_of_gt hlt) (hmax _ (mem_filter.mpr ⟨mem_powerset.mpr hu, hc, h⟩))

/-- The start x of the reversed stack is the only point where the
active component meets the stack. -/
private structure Search (S C : Finset V) (p : G.Walk x y) : Prop where
  start : x ∈ C
  sub : C ⊆ S
  linked : Linked G C
  path : p.IsPath
  inside : ∀ u ∈ p.support, u ∈ S
  avoid : ∀ u ∈ p.support.tail, u ∉ C
  boundary : ∀ u ∈ C, ∀ v ∈ S, G.Adj u v → v ∈ C ∨ v ∈ p.support

private theorem descend {p : G.Walk x y} (h : Search S C p)
    {D : Finset V} (hD : D.Nonempty) (hsub : D ⊆ C.erase x)
    (hs : Stable G (C.erase x) D) (hl : Linked G D) :
    ∃ (u : V) (e : G.Adj u x), Search S D (Walk.cons e p) := by
  have hx : x ∉ D := fun hx => (mem_erase.mp (hsub hx)).1 rfl
  have hd : D ⊆ C := hsub.trans (erase_subset _ _)
  have meet : ∃ u ∈ D, G.Adj u x := by
    by_contra! hno
    have hc : Stable G C D := by
      intro u hu v hv e
      have hvx : v ≠ x := by
        rintro rfl
        exact hno u hu e
      exact hs u hu v (mem_erase.mpr ⟨hvx, hv⟩) e
    obtain ⟨u, hu⟩ := hD
    obtain ⟨q, hq⟩ := h.linked u (hd hu) x h.start
    exact hx (stable_walk hc q hu hq x q.end_mem_support)
  obtain ⟨u, hu, he⟩ := meet
  have avoid (v : V) (hv : v ∈ p.support) : v ∉ D := by
    rcases p.mem_support_iff.mp hv with rfl | hv
    · exact hx
    · exact fun hD => h.avoid v hv (hd hD)
  refine ⟨u, he, hu, hd.trans h.sub, hl, h.path.cons (fun hmem => avoid u hmem hu), ?_, ?_, ?_⟩
  · intro v hv
    rw [Walk.support_cons] at hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact h.sub (hd hu)
    · exact h.inside v hv
  · exact avoid
  · intro a ha b hb e
    by_cases hbx : b = x
    · subst b
      exact .inr (p.support_subset_support_cons he p.start_mem_support)
    rcases h.boundary a (hd ha) b hb e with hbc | hbp
    · exact .inl (hs a ha b (mem_erase.mpr ⟨hbx, hbc⟩) e)
    · exact .inr (p.support_subset_support_cons he hbp)

private theorem short_boundary (hT : 2 ≤ T)
    (hcy : ∀ z (c : G.Walk z z), c.IsCycle → c.length ≤ T)
    {p : G.Walk x y} (h : Search S C p) {u v : V}
    (hu : u ∈ C) (hv : v ∈ p.support) (he : G.Adj u v) :
    v ∈ (range T).image p.getVert := by
  obtain ⟨i, hi, hle⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  refine mem_image.mpr ⟨i, mem_range.mpr ?_, hi⟩
  by_contra! hlong
  obtain ⟨w, hw⟩ := h.linked u hu x h.start
  let q := w.toPath.val
  have hq : q.IsPath := w.toPath.property
  have hr : (q.append p).IsPath := by
    refine (Walk.isPath_append _ _).mpr ⟨hq, h.path.tail, ?_⟩
    intro z hz hzt
    exact h.avoid z hzt (hw z (w.support_toPath_subset_support hz))
  let j := q.length + i
  have hj : j ≤ (q.append p).length := by
    rw [Walk.length_append]
    exact Nat.add_le_add_left hle _
  have edge : G.Adj u ((q.append p).getVert j) := by
    rw [Walk.getVert_append, ite_eq_right (show ¬ j < q.length by unfold j; omega),
      show j - q.length = i by unfold j; omega, hi]
    exact he
  have hc : (Walk.cons edge.symm ((q.append p).take j)).IsCycle := by
    refine (Walk.cons_isCycle_iff _ _).mpr ⟨hr.take _, fun hm => ?_⟩
    rw [Sym2.eq_swap] at hm
    have hl := (hr.take j).length_eq_one_of_mem_edges hm
    rw [Walk.take_length, inf_eq_left.mpr hj] at hl
    unfold j at hl
    omega
  have hl := hcy _ _ hc
  rw [Walk.length_cons, Walk.take_length, inf_eq_left.mpr hj] at hl
  unfold j at hl
  omega

private def Separator (G : SimpleGraph V) (S : Finset V) (L T : ℕ) : Prop :=
  ∃ W X : Finset V, W ⊆ X ∧ X ⊆ S ∧ L ≤ W.card ∧ W.card < 2 * L ∧
    X.card ≤ W.card + T ∧ ∀ u ∈ W, ∀ v ∈ S, G.Adj u v → v ∈ X

private theorem finish_search (hT : 2 ≤ T)
    (hcy : ∀ z (c : G.Walk z z), c.IsCycle → c.length ≤ T)
    {p : G.Walk x y} (h : Search S C p) {W : Finset V}
    (hW : W ⊆ C) (hlo : L ≤ W.card) (hhi : W.card < 2 * L)
    (hclose : ∀ u ∈ W, ∀ v ∈ C, G.Adj u v → v ∈ W ∨ v = x) :
    Separator G S L T := by
  let B := (range T).image p.getVert
  have hb : B ⊆ S := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    exact h.inside _ (p.getVert_mem_support _)
  have hc : B.card ≤ T := card_image_le.trans (card_range _).le
  refine ⟨W, W ∪ B, subset_union_left, union_subset (hW.trans h.sub) hb, hlo, hhi,
    (card_union_le _ _).trans (Nat.add_le_add_left hc _), ?_⟩
  intro u hu v hv e
  apply mem_union.mpr
  rcases h.boundary u (hW hu) v hv e with hvC | hvp
  · rcases hclose u hu v hvC e with hw | rfl
    · exact .inl hw
    · exact .inr (mem_image.mpr ⟨0, mem_range.mpr (by omega), p.getVert_zero⟩)
  · exact .inr (short_boundary hT hcy h (hW hu) hvp e)

private theorem search (hT : 2 ≤ T) (hL : 0 < L)
    (hcy : ∀ z (c : G.Walk z z), c.IsCycle → c.length ≤ T)
    {p : G.Walk x y} (h : Search S C p) (hsize : L ≤ C.card) :
    Separator G S L T := by
  induction C using Finset.strongInductionOn generalizing x p with
  | _ C ih =>
    by_cases hc : L ≤ (C.erase x).card
    · obtain ⟨D, hd, hlo, hs, hcase⟩ := group_or_large G hL hc
      rcases hcase with hhi | hl
      · apply finish_search hT hcy h (hd.trans (erase_subset _ _)) hlo hhi
        intro u hu v hv e
        by_cases hx : v = x
        · exact .inr hx
        · exact .inl (hs u hu v (mem_erase.mpr ⟨hx, hv⟩) e)
      · obtain ⟨u, e, h'⟩ := descend h (card_pos.mp (hL.trans_le hlo)) hd hs hl
        have hlt : D ⊂ C := ⟨hd.trans (erase_subset _ _),
          fun hsub => (mem_erase.mp (hd (hsub h.start))).1 rfl⟩
        exact ih D hlt h' hlo
    · rw [card_erase_of_mem h.start] at hc
      exact finish_search hT hcy h (Subset.refl C) hsize (by omega)
        (fun _ _ _ hv _ => .inl hv)

/-- A group of at least L and fewer than 2L vertices can be removed with
at most T extra vertices needed to keep all edges incident to the group. -/
theorem dfs_separator (G : SimpleGraph V) (hT : 2 ≤ T) (hL : 0 < L)
    (hcy : ∀ z (c : G.Walk z z), c.IsCycle → c.length ≤ T)
    (S : Finset V) (hs : L ≤ S.card) :
    ∃ W X : Finset V, W ⊆ X ∧ X ⊆ S ∧ L ≤ W.card ∧ W.card < 2 * L ∧
      X.card ≤ W.card + T ∧ ∀ u ∈ W, ∀ v ∈ S, G.Adj u v → v ∈ X := by
  obtain ⟨C, hc, hlo, hstable, hcase⟩ := group_or_large G hL hs
  rcases hcase with hhi | hl
  · exact ⟨C, C, Subset.refl _, hc, hlo, hhi, Nat.le_add_right _ _, hstable⟩
  obtain ⟨x, hx⟩ := card_pos.mp (hL.trans_le hlo)
  have h : Search S C (Walk.nil : G.Walk x x) :=
    ⟨hx, hc, hl, Walk.IsPath.nil, by simpa using hc hx, by simp,
      fun u hu v hv e => .inl (hstable u hu v hv e)⟩
  exact search hT hL hcy h hlo

end EGReview

end CyclePartitionProof

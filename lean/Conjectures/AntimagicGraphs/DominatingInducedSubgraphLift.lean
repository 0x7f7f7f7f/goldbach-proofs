import Mathlib
/- Adapted from Hirofumi Nakano, antimagic-graph-lean, commit 9ea7126.
Modified for pointwise bounds and arbitrary weighted induced cores. -/
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the 'License');
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an 'AS IS' BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
namespace AntimagicGraph

open SimpleGraph

/-- The *weight* of a vertex `v` under an edge labeling `w`: the sum of the labels of the edges
incident to `v`. -/
def weight {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℕ) (v : V) : ℕ :=
  ∑ e ∈ G.incidenceFinset v, w e

/-- `G` is *antimagic* if its `m` edges can be labelled bijectively with `1, …, m` so that all
vertex weights are distinct. -/
def IsAntimagic {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Prop :=
  ∃ w : Sym2 V → ℕ,
    Set.InjOn w (G.edgeFinset : Set (Sym2 V)) ∧
    (∀ e ∈ G.edgeFinset, 1 ≤ w e ∧ w e ≤ G.edgeFinset.card) ∧
    Function.Injective (weight G w)

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (K : Finset V)

/-- Number of cross edges beyond the first at each outside vertex. -/
def extras : ℕ := ∑ v ∈ Kᶜ, ((G.neighborFinset v ∩ K).card - 1)

/-- Edges having no endpoint in the clique. -/
def internal : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∀ x ∈ K, x ∉ e)

/-- Minimum degree among the members of the nonempty clique. -/
def minIn (hK : K.Nonempty) : ℕ := K.inf' hK (fun v => G.degree v)

/-- Maximum outside degree, with value zero on an empty complement. -/
def maxOut : ℕ := Kᶜ.sup (fun v => G.degree v)

/-- Signed lower bound for the difference of inside and outside weights before repairs. -/
def gap (hK : K.Nonempty) : ℤ :=
  ((minIn G K hK : ℤ) - maxOut G K) * (internal G K).card +
    ((K.card : ℤ) - 2) * Kᶜ.card - extras G K + minIn G K hK

/-- Each outside vertex has a neighbour in the chosen set. -/
def Dominates : Prop := ∀ v ∉ K, ∃ u ∈ K, G.Adj v u

open Finset
theorem weight_neighbors {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : Sym2 V → ℕ) (v : V) :
    weight G w v = ∑ u ∈ G.neighborFinset v, w s(v,u) := by
  symm
  refine Finset.sum_bij (fun u _ => s(v,u)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u hu
    simpa [mem_incidenceFinset, mk'_mem_incidenceSet_iff] using hu
  · intro u _ t _ he
    rcases Sym2.eq_iff.mp he with h | h
    · exact h.2
    · exact h.2.trans h.1
  · intro e
    induction e using Sym2.inductionOn with
    | _ i j =>
      intro he
      rw [mem_incidenceFinset, mk'_mem_incidenceSet_iff] at he
      rcases he with ⟨hij, rfl | rfl⟩
      · exact ⟨j, (G.mem_neighborFinset _ _).mpr hij, rfl⟩
      · exact ⟨i, (G.mem_neighborFinset _ _).mpr hij.symm, Sym2.eq_swap⟩

end AntimagicGraph
namespace AntimagicGraph
open Finset

variable {α β : Type*} [DecidableEq α]

/-- Labels of a block begin just after `n`. Extension by zero permits addition of blocks. -/
structure Block (S : Finset α) (n : ℕ) (f : α → ℕ) : Prop where
  inj : Set.InjOn f S
  ran : ∀ x ∈ S, n < f x ∧ f x ≤ n + S.card
  off : ∀ x ∉ S, f x = 0

omit [DecidableEq α] in
theorem Block.image {S : Finset α} {n : ℕ} {f : α → ℕ} (h : Block S n f) :
    S.image f = Ioc n (n + S.card) := by
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact mem_Ioc.mpr (h.ran x hx)
  · rw [Nat.card_Ioc, card_image_iff.mpr h.inj]
    omega

theorem Block.join {S T : Finset α} {n : ℕ} {f g : α → ℕ} (h : Block S n f)
    (j : Block T (n + S.card) g) (hd : Disjoint S T) :
    Block (S ∪ T) n (fun x => f x + g x) := by
  have hz := fun x (hx : x ∈ S) => j.off x (disjoint_left.mp hd hx)
  have hw := fun x (hx : x ∈ T) => h.off x (disjoint_left.mp hd.symm hx)
  constructor
  · intro x hx y hy he
    change f x + g x = f y + g y at he
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · rw [hz x hx, hz y hy] at he
      exact h.inj hx hy (by simpa using he)
    · have := h.ran x hx
      have := j.ran y hy
      rw [hz x hx, hw y hy] at he
      omega
    · have := j.ran x hx
      have := h.ran y hy
      rw [hw x hx, hz y hy] at he
      omega
    · rw [hw x hx, hw y hy] at he
      exact j.inj hx hy (by simpa using he)
  · intro x hx
    rw [card_union_of_disjoint hd]
    rcases mem_union.mp hx with hx | hx
    · rw [hz x hx]
      have := h.ran x hx
      omega
    · rw [hw x hx]
      have := j.ran x hx
      omega
  · intro x hx
    rw [h.off x (fun m => hx (mem_union_left _ m)), j.off x (fun m => hx (mem_union_right _ m))]

theorem sortedBlock [Fintype α] [LinearOrder β] (S : Finset α) (n : ℕ) (p : α → β) :
    ∃ f : α → ℕ, Block S n f ∧ ∀ x ∈ S, ∀ y ∈ S, p x < p y → f x < f y := by
  let key (x : α) := toLex (p x, Fintype.equivFin α x)
  have ki : Function.Injective key := by
    intro x y h
    exact (Fintype.equivFin α).injective (congrArg (fun z => (ofLex z).2) h)
  let L (x : α) := S.filter fun t => key t ≤ key x
  let f (x : α) := if x ∈ S then n + (L x).card else 0
  have lt : ∀ x ∈ S, ∀ y ∈ S, key x < key y → f x < f y := by
    intro x hx y hy hxy
    have sub : L x ⊆ L y := by
      intro t ht
      obtain ⟨m, k⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨m, k.trans hxy.le⟩
    have ss : L x ⊂ L y := (ssubset_iff_of_subset sub).mpr
      ⟨y, mem_filter.mpr ⟨hy, le_rfl⟩, fun a => hxy.not_ge (mem_filter.mp a).2⟩
    simpa only [f, ite_eq_left hx, ite_eq_left hy, Nat.add_lt_add_iff_left] using
      Nat.add_lt_add_left (card_lt_card ss) n
  refine ⟨f, ⟨?_, ?_, fun x hx => ite_eq_right hx⟩, ?_⟩
  · intro x hx y hy he
    rcases lt_trichotomy (key x) (key y) with l | e | g
    · exact False.elim ((lt x hx y hy l).ne he)
    · exact ki e
    · exact False.elim ((lt y hy x hx g).ne he.symm)
  · intro x hx
    have hp : 0 < (L x).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, le_rfl⟩⟩
    have hu : (L x).card ≤ S.card := card_filter_le _ _
    simp only [f, ite_eq_left hx]
    omega
  · intro x hx y hy hxy
    exact lt x hx y hy (Prod.Lex.left _ _ hxy)

end AntimagicGraph
namespace AntimagicGraph
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {K : Finset V}

def coreEdges (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ∀ x ∈ e, x ∈ K

theorem core_iff {v u : V} :
    s(v,u) ∈ coreEdges G K ↔ G.Adj v u ∧ v ∈ K ∧ u ∈ K := by
  simp only [coreEdges, mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff]
  constructor
  · rintro ⟨h,m⟩
    exact ⟨h,m _ (Or.inl rfl),m _ (Or.inr rfl)⟩
  · rintro ⟨h,hv,hu⟩
    refine ⟨h,?_⟩
    rintro x (rfl | rfl) <;> assumption

private def edgeKey (r : V → ℕ) : Sym2 V → Lex (ℕ × ℕ) :=
  Sym2.lift ⟨fun x y => toLex (min (r x) (r y), max (r x) (r y)), fun x y => by
    simp only [min_comm (r x) (r y), max_comm (r x) (r y)]⟩

omit [Fintype V] [DecidableEq V] in
private lemma edgeKey_lt (r : V → ℕ) {x y : V} (t : V) (h : r x < r y) :
    edgeKey r s(x,t) < edgeKey r s(y,t) := by
  simp only [edgeKey, Sym2.lift_mk, Prod.Lex.toLex_lt_toLex]
  omega

/-- For two centres the whole final block consists of a single edge. -/
theorem core_pair (cl : G.IsClique (K : Set V)) (hk : K.card = 2)
    {x y : V} (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y) :
    coreEdges G K = {s(x,y)} := by
  have hp : K = {x,y} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
    rw [card_pair hxy, hk]
  ext e
  induction e using Sym2.inductionOn with
  | _ a b =>
    rw [mem_singleton]
    constructor
    · intro he
      obtain ⟨hab, ha, hb⟩ := core_iff.mp he
      rw [hp, mem_insert, mem_singleton] at ha hb
      exact Sym2.eq_iff.mpr (by
        have ne := hab.ne
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all)
    · rintro he
      rw [he]
      exact core_iff.mpr ⟨cl hx hy hxy, hx, hy⟩

private lemma core_sum (cl : G.IsClique (K : Set V)) {f : Sym2 V → ℕ} {n : ℕ}
    (hf : Block (coreEdges G K) n f) (x : V) (hx : x ∈ K) :
    weight G f x = ∑ t ∈ K.erase x, f s(x,t) := by
  rw [weight_neighbors]
  symm
  apply sum_subset
  · intro t ht
    obtain ⟨htx, ht⟩ := mem_erase.mp ht
    exact (G.mem_neighborFinset _ _).mpr (cl hx ht htx.symm)
  · intro t ht htx
    apply hf.off
    intro he
    obtain ⟨hxt, _, htk⟩ := core_iff.mp he
    exact htx (mem_erase.mpr ⟨hxt.ne.symm, htk⟩)

/-- Cancel the shared edge and compare the remaining contributions
one by one against the same third vertex. -/
private lemma core_lt (cl : G.IsClique (K : Set V)) {f : Sym2 V → ℕ} {n : ℕ}
    (hf : Block (coreEdges G K) n f) (hk : 3 ≤ K.card)
    {x y : V} (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y)
    (hc : ∀ t ∈ K, t ≠ x → t ≠ y → f s(x,t) < f s(y,t)) :
    weight G f x < weight G f y := by
  have hyx : y ∈ K.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
  have hxy' : x ∈ K.erase y := mem_erase.mpr ⟨hxy, hx⟩
  have hn : ((K.erase x).erase y).Nonempty := by
    rw [← card_pos, card_erase_of_mem hyx, card_erase_of_mem hx]
    omega
  rw [core_sum cl hf x hx, core_sum cl hf y hy, ← sum_erase_add _ _ hyx,
    ← sum_erase_add _ _ hxy', erase_right_comm (a := y) (b := x),
    Sym2.eq_swap (a := y) (b := x), Nat.add_lt_add_iff_right]
  refine sum_lt_sum_of_nonempty hn fun t ht => ?_
  obtain ⟨hty, ht⟩ := mem_erase.mp ht
  obtain ⟨htx, ht⟩ := mem_erase.mp ht
  exact hc t ht htx hty

/-- Extend any previous labelling by a contiguous block on the clique.
For at least three centres, the order chosen by prior weight becomes
strict in the final weights. -/
theorem labelCore (cl : G.IsClique (K : Set V)) (n : ℕ) (w : Sym2 V → ℕ) :
    ∃ f, Block (coreEdges G K) n f ∧
      (3 ≤ K.card → Set.InjOn (weight G (fun e => w e + f e)) (K : Set V)) ∧
      (K.card = 2 → ∀ x ∈ K, ∀ y ∈ K, x ≠ y → f s(x,y) = n+1) := by
  obtain ⟨r, hr, hord⟩ := sortedBlock K 0 (weight G w)
  obtain ⟨f, hf, hkey⟩ := sortedBlock (coreEdges G K) n (edgeKey r)
  refine ⟨f, hf, ?_, ?_⟩
  · intro hk
    have hsum (x : V) :
        weight G (fun e => w e + f e) x = weight G w x + weight G f x := by
      simp only [weight, sum_add_distrib]
    have hlt (x : V) (hx : x ∈ K) (y : V) (hy : y ∈ K) (hxy : r x < r y) :
        weight G (fun e => w e + f e) x < weight G (fun e => w e + f e) y := by
      rw [hsum, hsum]
      have hle : weight G w x ≤ weight G w y :=
        le_of_not_gt fun h => hxy.not_ge (hord y hy x hx h).le
      apply Nat.add_lt_add_of_le_of_lt hle
      refine core_lt cl hf hk hx hy (fun h => hxy.ne (congrArg r h)) ?_
      intro t ht htx hty
      exact hkey _ (core_iff.mpr ⟨cl hx ht htx.symm, hx, ht⟩)
        _ (core_iff.mpr ⟨cl hy ht hty.symm, hy, ht⟩) (edgeKey_lt r t hxy)
    intro x hx y hy he
    rcases lt_trichotomy (r x) (r y) with l | e | g
    · exact ((hlt x hx y hy l).ne he).elim
    · exact hr.inj hx hy e
    · exact ((hlt y hy x hx g).ne he.symm).elim
  · intro hk x hx y hy hxy
    have := hf.ran s(x,y) (core_iff.mpr ⟨cl hx hy hxy, hx, hy⟩)
    rw [core_pair cl hk hx hy hxy, card_singleton] at this
    omega

end AntimagicGraph
namespace AntimagicGraph
open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {K : Finset V} {r : V → V}

def crossing (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset V) : Finset (Sym2 V) :=
  Kᶜ.biUnion fun v => (G.neighborFinset v ∩ K).image fun x => s(v,x)

def reserve (K : Finset V) (r : V → V) : Finset (Sym2 V) :=
  Kᶜ.image fun v => s(v,r v)

theorem internal_iff {v u : V} :
    s(v,u) ∈ internal G K ↔ G.Adj v u ∧ v ∉ K ∧ u ∉ K := by
  simp only [internal, mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff]
  constructor
  · rintro ⟨h,m⟩
    exact ⟨h,fun e => m _ e (Or.inl rfl),fun e => m _ e (Or.inr rfl)⟩
  · rintro ⟨h,hv,hu⟩
    refine ⟨h,?_⟩
    rintro x hx (rfl | rfl)
    · exact hv hx
    · exact hu hx

theorem crossing_iff {v u : V} :
    s(v,u) ∈ crossing G K ↔ G.Adj v u ∧ ((v ∉ K ∧ u ∈ K) ∨ (v ∈ K ∧ u ∉ K)) := by
  simp only [crossing, mem_biUnion, mem_compl, mem_image, mem_inter, mem_neighborFinset,
    Sym2.eq_iff]
  constructor
  · rintro ⟨x,hx,y,⟨h,hy⟩,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact ⟨h, Or.inl ⟨hx,hy⟩⟩
    · exact ⟨h.symm, Or.inr ⟨hy,hx⟩⟩
  · rintro ⟨h, ⟨hv,hu⟩ | ⟨hv,hu⟩⟩
    · exact ⟨v,hv,u,⟨h,hu⟩,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨u,hu,v,⟨h.symm,hv⟩,Or.inr ⟨rfl,rfl⟩⟩

theorem splitEdges (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset V) :
    (internal G K ∪ crossing G K) ∪ coreEdges G K = G.edgeFinset := by
  ext e
  induction e using Sym2.ind with
  | _ v u =>
    rw [mem_union, mem_union, internal_iff, crossing_iff, core_iff, mem_edgeFinset, mem_edgeSet]
    tauto

theorem sepCross (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset V) :
    Disjoint (internal G K) (crossing G K) := by
  rw [Finset.disjoint_left]
  intro e
  induction e using Sym2.ind with
  | _ v u => rw [internal_iff, crossing_iff]; tauto

theorem sepCore (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset V) :
    Disjoint (internal G K ∪ crossing G K) (coreEdges G K) := by
  rw [Finset.disjoint_left]
  intro e
  induction e using Sym2.ind with
  | _ v u => rw [mem_union, internal_iff, crossing_iff, core_iff]; tauto

theorem crossing_card (dom : Dominates G K) :
    (crossing G K).card = extras G K + Kᶜ.card := by
  let t := fun v => (G.neighborFinset v ∩ K).image fun x => s(v,x)
  have dis : (↑(Kᶜ : Finset V) : Set V).PairwiseDisjoint t := by
    intro x hx y _ hne
    change Disjoint (t x) (t y)
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨u, _, rfl⟩ := mem_image.mp he
    obtain ⟨v, hv, heq⟩ := mem_image.mp he'
    rcases Sym2.eq_iff.mp heq with h | h
    · exact hne h.1.symm
    · exact mem_compl.mp hx (h.2 ▸ (mem_inter.mp hv).2)
  change (Kᶜ.biUnion t).card = _
  have one : ∑ _v ∈ Kᶜ, (1 : ℕ) = Kᶜ.card := by simp
  rw [card_biUnion dis, extras, ← one, ← sum_add_distrib]
  apply sum_congr rfl
  intro v hv
  have inj : Function.Injective (fun x => s(v,x)) := by
    intro x y h
    simp only [Sym2.eq_iff] at h
    exact h.elim (fun m => m.2) (fun m => m.2.trans m.1)
  obtain ⟨u,hu,ha⟩ := dom v (mem_compl.mp hv)
  have hp : 0 < (G.neighborFinset v ∩ K).card :=
    card_pos.mpr ⟨u,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ha,hu⟩⟩
  exact (card_image_of_injective _ inj).trans (by omega)

variable (hr : ∀ v ∉ K, r v ∈ K ∧ G.Adj v (r v))
include hr

theorem reserve_sub : reserve K r ⊆ crossing G K := by
  intro e he
  obtain ⟨v,hv,rfl⟩ := mem_image.mp he
  have h := hr v (mem_compl.mp hv)
  exact crossing_iff.mpr ⟨h.2,Or.inl ⟨mem_compl.mp hv,h.1⟩⟩

omit [DecidableRel G.Adj]
theorem reserve_size : (reserve K r).card = Kᶜ.card := by
  apply card_image_iff.mpr
  intro x hx y hy e
  rcases Sym2.eq_iff.mp e with h | h
  · exact h.1
  · exact False.elim (mem_compl.mp hx (h.1.symm ▸ (hr y (mem_compl.mp hy)).1))

theorem reserve_at {v u : V} (hv : v ∉ K) :
    s(v,u) ∈ reserve K r ↔ u = r v := by
  constructor
  · intro h
    obtain ⟨x,hx,e⟩ := mem_image.mp h
    rcases Sym2.eq_iff.mp e with h | h
    · rw [← h.1, h.2]
    · exact False.elim (hv (h.2 ▸ (hr x (mem_compl.mp hx)).1))
  · rintro rfl
    exact mem_image.mpr ⟨v, mem_compl.mpr hv, rfl⟩

end AntimagicGraph
namespace AntimagicGraph
open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {K : Finset V} {r : V → V}

def outsideKey (K : Finset V) (p : V → ℕ) : Sym2 V → ℕ :=
  let q (x : V) := if x ∈ K then 0 else p x
  Sym2.lift ⟨fun x y => q x + q y, fun x y => Nat.add_comm (q x) (q y)⟩

theorem sortReserve (hr : ∀ v ∉ K, r v ∈ K ∧ G.Adj v (r v)) (f : Sym2 V → ℕ) (n : ℕ) :
    ∃ g, Block (reserve K r) n g ∧
      Set.InjOn (weight G (fun e => f e + g e)) (Kᶜ : Finset V) ∧
      (Kᶜ.Nonempty → ∃ v ∉ K, g s(v,r v) = n + Kᶜ.card ∧ ∀ z ∉ K,
        weight G (fun e => f e + g e) z ≤ weight G (fun e => f e + g e) v) := by
  obtain ⟨g,hg,hs⟩ := sortedBlock (reserve K r) n (outsideKey K (weight G f))
  let W := weight G (fun e => f e + g e)
  let L (v : V) := g s(v,r v)
  have mem (v : V) (hv : v ∉ K) := (reserve_at hr (u := r v) hv).mpr rfl
  have add (v : V) (hv : v ∉ K) : W v = weight G f v + L v := by
    unfold W
    rw [weight_neighbors, weight_neighbors, sum_add_distrib]
    congr 1
    refine sum_eq_single_of_mem (r v) ((G.mem_neighborFinset _ _).mpr (hr v hv).2) ?_
    intro u _ hu
    exact hg.off _ (fun hm => hu ((reserve_at hr hv).mp hm))
  have key (v : V) (hv : v ∉ K) : outsideKey K (weight G f) s(v,r v) = weight G f v := by
    simp [outsideKey, hv, (hr v hv).1]
  have strict (v : V) (hv : v ∉ K) (u : V) (hu : u ∉ K) (hlt : L v < L u) : W v < W u := by
    rw [add v hv, add u hu]
    refine Nat.add_lt_add_of_le_of_lt (le_of_not_gt fun e => hlt.not_ge ?_) hlt
    exact (hs _ (mem u hu) _ (mem v hv) (by rw [key u hu, key v hv]; exact e)).le
  refine ⟨g,hg,?_,?_⟩
  · intro v hv u hu he
    have hv' := mem_compl.mp hv
    have hu' := mem_compl.mp hu
    rcases lt_trichotomy (L v) (L u) with l | e | l
    · exact ((strict v hv' u hu' l).ne he).elim
    · have h := hg.inj (mem v hv') (mem u hu') e
      rcases Sym2.eq_iff.mp h with h | h
      · exact h.1
      · exact (hv' (h.1.symm ▸ (hr u hu').1)).elim
    · exact ((strict u hu' v hv' l).ne he.symm).elim
  · intro hne
    have top : n + Kᶜ.card ∈ (reserve K r).image g := by
      rw [hg.image, reserve_size hr, mem_Ioc]
      have := card_pos.mpr hne
      omega
    obtain ⟨e,he,ht⟩ := mem_image.mp top
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    refine ⟨v,mem_compl.mp hv,ht,?_⟩
    intro z hz
    by_cases e : z = v
    · exact le_of_eq (congrArg W e)
    apply le_of_lt
    apply strict z hz v (mem_compl.mp hv)
    have hle := (hg.ran _ (mem z hz)).2
    rw [reserve_size hr, ← ht] at hle
    refine lt_of_le_of_ne hle fun heq => ?_
    have h := hg.inj (mem z hz) (mem v (mem_compl.mp hv)) heq
    rcases Sym2.eq_iff.mp h with h | h
    · exact e h.1
    · exact hz (h.1.symm ▸ (hr v (mem_compl.mp hv)).1)

end AntimagicGraph
namespace AntimagicGraph
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {K : Finset V}

def Weighted (H : SimpleGraph V) [DecidableRel H.Adj] : Prop :=
  ∀ w : V → ℤ, ∃ f : Sym2 V → ℕ,
    Set.BijOn f H.edgeSet (Set.Icc 1 H.edgeFinset.card) ∧
    Function.Injective (fun v : V => w v + ∑ e ∈ H.incidenceFinset v, (f e : ℤ))

theorem weightedCore (hk : K.Nonempty) (hw : Weighted (G.induce (K : Set V)))
    (n : ℕ) (p : Sym2 V → ℕ) :
    ∃ f, Block (coreEdges G K) n f ∧
      Set.InjOn (weight G (fun e => p e + f e)) (K : Set V) := by
  classical
  let U := (K : Set V)
  let H := G.induce U
  obtain ⟨z,hz⟩ := hk
  let r : V → U := fun x => if h : x ∈ K then ⟨x,h⟩ else ⟨z,hz⟩
  have rr (x : U) : r x.val = x := by
    apply Subtype.ext
    simp [r, show x.val ∈ K from x.property]
  let up := Sym2.map (fun x : U => x.val)
  let dn := Sym2.map r
  have back (e : Sym2 U) : dn (up e) = e := by
    induction e using Sym2.inductionOn with
    | _ x y => change s(r x.val,r y.val) = s(x,y); rw [rr,rr]
  have forward (e : Sym2 V) (he : e ∈ coreEdges G K) : dn e ∈ H.edgeFinset ∧ up (dn e) = e := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨h,hx,hy⟩ := core_iff.mp he
      have ex : (r x).val = x := by simp [r,hx]
      have ey : (r y).val = y := by simp [r,hy]
      constructor
      · rw [mem_edgeFinset]
        change G.Adj (r x).val (r y).val
        rwa [ex,ey]
      · change s((r x).val,(r y).val) = s(x,y)
        rw [ex,ey]
  have into (e : Sym2 U) (he : e ∈ H.edgeFinset) : up e ∈ coreEdges G K := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_edgeFinset,mem_edgeSet] at he
      exact core_iff.mpr ⟨show G.Adj x.val y.val from he,x.property,y.property⟩
  have size : H.edgeFinset.card ≤ (coreEdges G K).card := by
    have inj : Function.Injective up := Function.LeftInverse.injective back
    rw [← card_image_of_injective H.edgeFinset inj]
    exact card_le_card (image_subset_iff.mpr into)
  let W : U → ℤ := fun x => ((weight G p x.val + H.degree x * n : ℕ) : ℤ)
  obtain ⟨g,hg,sep⟩ := hw W
  let f := fun e => if e ∈ coreEdges G K then n + g (dn e) else 0
  have bf : Block (coreEdges G K) n f := by
    constructor
    · intro e he d hd eq
      have m := forward e he
      have l := forward d hd
      have eq' : g (dn e) = g (dn d) := by
        change e ∈ coreEdges G K at he
        change d ∈ coreEdges G K at hd
        simpa [f,he,hd] using eq
      have ee := hg.injOn (mem_edgeFinset.mp m.1) (mem_edgeFinset.mp l.1) eq'
      exact m.2.symm.trans ((congrArg up ee).trans l.2)
    · intro e he
      have h : 1 ≤ g (dn e) ∧ g (dn e) ≤ H.edgeFinset.card :=
        hg.mapsTo (mem_edgeFinset.mp (forward e he).1)
      simp only [f, if_pos he]
      omega
    · intro e he
      simp [f,he]
  have formula (x : U) : weight G f x.val = H.degree x * n + weight H g x := by
    rw [weight_neighbors,weight_neighbors]
    have cut : ∑ y ∈ G.neighborFinset x.val, f s(x.val,y) =
        ∑ y ∈ G.neighborFinset x.val ∩ K, f s(x.val,y) := by
      symm
      refine sum_subset inter_subset_left ?_
      intro y hy h
      exact bf.off _ (fun m => h (mem_inter.mpr ⟨hy,(core_iff.mp m).2.2⟩))
    rw [cut]
    symm
    calc
      _ = ∑ y ∈ H.neighborFinset x, (n + g s(x,y)) := by
        rw [sum_add_distrib,sum_const,smul_eq_mul,card_neighborFinset_eq_degree]
      _ = _ := by
        refine sum_bij (fun y _ => y.val) ?_ ?_ ?_ ?_
        · intro y hy
          exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hy),y.property⟩
        · intro y _ t _ e
          exact Subtype.ext e
        · intro t ht
          obtain ⟨ht,hk'⟩ := mem_inter.mp ht
          exact ⟨⟨t,hk'⟩,(H.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ht),rfl⟩
        · intro y hy
          have m := into s(x,y) (mem_edgeFinset.mpr (H.mem_edgeSet.mpr ((H.mem_neighborFinset _ _).mp hy)))
          change n + g s(x,y) = f (up s(x,y))
          simp only [f,ite_eq_left m,back]
          rfl
  have total (x : U) : W x + ∑ e ∈ H.incidenceFinset x, (g e : ℤ) =
      (weight G (fun e => p e + f e) x.val : ℤ) := by
    have eq : weight G (fun e => p e + f e) x.val = weight G p x.val + weight G f x.val :=
      sum_add_distrib
    rw [eq,formula,← add_assoc]
    simp only [W,weight,Nat.cast_add,Nat.cast_sum]
  refine ⟨f,bf,?_⟩
  intro x hx y hy e
  have eq : (⟨x,hx⟩ : U) = ⟨y,hy⟩ := by
    apply sep
    exact (total ⟨x,hx⟩).trans ((congrArg (fun m : ℕ => (m : ℤ)) e).trans (total ⟨y,hy⟩).symm)
  exact congrArg Subtype.val eq

end AntimagicGraph
namespace AntimagicGraph

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {K : Finset V}
/-- The upstream encoding of the label condition entails surjectivity
onto the entire interval from one through the edge count. -/
theorem isAntimagic_iff_bijective :
    IsAntimagic G ↔ ∃ w : Sym2 V → ℕ,
      Set.BijOn w (G.edgeFinset : Set (Sym2 V)) (Set.Icc 1 G.edgeFinset.card) ∧
      Function.Injective (weight G w) := by
  constructor
  · rintro ⟨w, hi, hr, hinj⟩
    refine ⟨w, ⟨fun e he => hr e he, hi, ?_⟩, hinj⟩
    have heq : G.edgeFinset.image w = Icc 1 G.edgeFinset.card := by
      apply eq_of_subset_of_card_le (image_subset_iff.mpr fun e he => mem_Icc.mpr (hr e he))
      rw [Nat.card_Icc, card_image_iff.mpr hi]
      omega
    unfold Set.SurjOn
    rw [← coe_image, heq, coe_Icc]
  · rintro ⟨w, hb, hinj⟩
    exact ⟨w, hb.injOn, fun _ he => hb.mapsTo he, hinj⟩

end AntimagicGraph
namespace AntimagicGraph

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {K : Finset V} {w : Sym2 V → ℕ} {a b c d h : ℕ}
theorem inside_lower 
    (hx : ∀ x ∈ K, ∀ y ∉ K, G.Adj x y → a < w s(x,y))
    (hi : ∀ x ∈ K, ∀ y ∈ K, G.Adj x y → a+b+c < w s(x,y))
    (x : V) (hxin : x ∈ K) :
    G.degree x * (a+1) + (G.neighborFinset x ∩ K).card * (b+c) ≤ weight G w x := by
  have hcard : ((G.neighborFinset x).filter fun y => y ∈ K) = G.neighborFinset x ∩ K := by
    ext y
    rw [mem_filter,mem_inter]
  rw [weight_neighbors]
  calc
    _ = ∑ y ∈ G.neighborFinset x, ((a+1) + if y ∈ K then b+c else 0) := by
      rw [sum_add_distrib, ← sum_filter, hcard, sum_const, sum_const,
        card_neighborFinset_eq_degree, smul_eq_mul, smul_eq_mul]
    _ ≤ _ := by
      refine sum_le_sum fun y hy => ?_
      rw [mem_neighborFinset] at hy
      split
      · rename_i hyk
        have := hi x hxin y hyk hy
        omega
      · rename_i hyk
        have := hx x hxin y hyk hy
        omega
theorem outside_upper 
    (hout : ∀ v ∉ K, ∀ u ∉ K, G.Adj v u → w s(v,u) ≤ a)
    (hr : ∀ v ∉ K, ∃ x ∈ K, G.Adj v x ∧ w s(v,x) ≤ a+b+c ∧
      ∀ y ∈ K, G.Adj v y → y ≠ x → w s(v,y) ≤ a+b)
    (v : V) (hv : v ∉ K) : weight G w v ≤ G.degree v*a+(G.neighborFinset v ∩ K).card*b+c := by
  obtain ⟨x, hx, hvx, hw, hother⟩ := hr v hv
  rw [weight_neighbors]
  calc
    _ ≤ ∑ y ∈ G.neighborFinset v, (a + (if y ∈ K then b else 0) +
        (if y = x then c else 0)) := by
      refine sum_le_sum fun y hy => ?_
      rw [mem_neighborFinset] at hy
      by_cases hyx : y = x
      · subst y
        simpa only [hx, ite_true] using hw
      rw [ite_eq_right hyx, add_zero]
      split
      · rename_i hyk
        exact hother y hyk hy hyx
      · rename_i hyk
        exact (add_zero a).symm ▸ hout v hv y hyk hy
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', ite_eq_left ((G.mem_neighborFinset _ _).mpr hvx),
        ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul, card_neighborFinset_eq_degree]
      have hcard : ((G.neighborFinset v).filter fun y => y ∈ K) = G.neighborFinset v ∩ K := by
        ext y
        rw [mem_filter,mem_inter]
      rw [hcard]

end AntimagicGraph
namespace AntimagicGraph
open SimpleGraph Finset

namespace PairRepair

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {K : Finset V} {x y z t : V} {w : Sym2 V → ℕ}
  {a b c d : ℕ}

private lemma swap_mem {e f g : Sym2 V} (he : e ∈ G.edgeFinset) (hf : f ∈ G.edgeFinset)
    (hg : g ∈ G.edgeFinset) : Equiv.swap e f g ∈ G.edgeFinset := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> assumption

private lemma valid_swap {e f : Sym2 V} (he : e ∈ G.edgeFinset) (hf : f ∈ G.edgeFinset)
    (hinj : Set.InjOn w (G.edgeFinset : Set (Sym2 V)))
    (hr : ∀ g ∈ G.edgeFinset, 1 ≤ w g ∧ w g ≤ G.edgeFinset.card)
    (h : Function.Injective (weight G (w ∘ Equiv.swap e f))) :
    IsAntimagic G := by
  refine ⟨w ∘ Equiv.swap e f, ?_, fun g hg => hr _ (swap_mem he hf hg), h⟩
  intro i hi j hj hij
  exact (Equiv.swap e f).injective
    (hinj (swap_mem he hf hi) (swap_mem he hf hj) hij)

/-- Exact changes to the weights, written additively to avoid subtraction. -/
private lemma transpose (w : Sym2 V → ℕ) (hxt : G.Adj x t) (hyt : G.Adj y t)
    (hxy : x ≠ y) (z : V) :
    weight G (w ∘ Equiv.swap s(x,t) s(y,t)) z + (if z = x then w s(x,t) else 0) +
      (if z = y then w s(y,t) else 0) =
    weight G w z + (if z = x then w s(y,t) else 0) +
      (if z = y then w s(x,t) else 0) := by
  have hne : s(x,t) ≠ s(y,t) := by simp [hxy, hxt.ne]
  have hp (e : Sym2 V) (_ : e ∈ G.incidenceFinset z) :
      (w ∘ Equiv.swap s(x,t) s(y,t)) e + (if e = s(x,t) then w s(x,t) else 0) +
        (if e = s(y,t) then w s(y,t) else 0) =
      w e + (if e = s(x,t) then w s(y,t) else 0) +
        (if e = s(y,t) then w s(x,t) else 0) := by
    by_cases he : e = s(x,t)
    · simp [he, hne, Nat.add_comm]
    by_cases hf : e = s(y,t)
    · simp [hf, hne.symm, Nat.add_comm]
    simp [Equiv.swap_apply_of_ne_of_ne he hf, he, hf]
  have hs := sum_congr rfl hp
  simp only [sum_add_distrib, sum_ite_eq', mem_incidenceFinset, mk'_mem_incidenceSet_iff,
    hxt, hyt, true_and] at hs
  unfold weight
  by_cases ht : z = t
  · subst z
    simp only [hxt.ne.symm, hyt.ne.symm, or_true, ite_true, ite_false] at hs ⊢
    omega
  simpa only [ht, or_false] using hs

private lemma finish (hk : K = {x,y}) (hi : weight G w x ≠ weight G w y)
    (ho : ∀ u ∉ K, ∀ v ∉ K, weight G w u = weight G w v → u = v)
    (hs : ∀ u ∉ K, ∀ p ∈ K, weight G w u < weight G w p) :
    Function.Injective (weight G w) := by
  intro u v he
  by_cases hu : u ∈ K
  · by_cases hv : v ∈ K
    · rw [hk, mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> first
        | rfl
        | exact (hi he).elim
        | exact (hi he.symm).elim
    exact ((hs v hv u hu).ne he.symm).elim
  by_cases hv : v ∈ K
  · exact ((hs u hu v hv).ne he).elim
  exact ho u hu v hv he

private lemma no_extras (hk : K = {x,y})
    (hn : ¬∃ v ∉ K, G.Adj v x ∧ G.Adj v y) :
    extras G K = 0 := by
  unfold extras
  refine sum_eq_zero fun v hv => Nat.sub_eq_zero_of_le (card_le_one.mpr ?_)
  intro i hi j hj
  obtain ⟨hvi, hi⟩ := mem_inter.mp hi
  obtain ⟨hvj, hj⟩ := mem_inter.mp hj
  rw [G.mem_neighborFinset] at hvi hvj
  rw [hk, mem_insert, mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · rfl
  · exact (hn ⟨v, mem_compl.mp hv, hvi, hvj⟩).elim
  · exact (hn ⟨v, mem_compl.mp hv, hvj, hvi⟩).elim
  · rfl

private lemma slack {v : V} (hk : K = {x,y}) (hxy : G.Adj x y)
    (hvx : G.Adj v x) (hv : v ∉ K) (hc : c = Kᶜ.card)
    (ht : w s(y,x) = a+c+1) (hr : w s(v,x) = a+c)
    (hcros : ∀ z ∉ K, ∀ p ∈ K, G.Adj z p → a < w s(z,p))
    (hinj : Set.InjOn w (G.edgeFinset : Set (Sym2 V)))
    (hnocom : ¬∃ t ∉ K, G.Adj t x ∧ G.Adj t y)
    (he : weight G w x = weight G w y) :
    ∃ p ∈ K, G.degree p * (a+1) + c + 2 ≤ weight G w x := by
  have kx : x ∈ K := by simp [hk]
  have ky : y ∈ K := by simp [hk]
  have vx : v ≠ x := fun e => hv (e ▸ kx)
  have vy : v ≠ y := fun e => hv (e ▸ ky)
  have mx := (G.mem_neighborFinset _ _).mpr hxy
  have my := (G.mem_neighborFinset _ _).mpr hxy.symm
  let X := (G.neighborFinset x).erase y
  let Y := (G.neighborFinset y).erase x
  have mv : v ∈ X := mem_erase.mpr ⟨vy,(G.mem_neighborFinset _ _).mpr hvx.symm⟩
  have cx : X.card + 1 = G.degree x := by
    unfold X
    rw [card_erase_add_one mx,card_neighborFinset_eq_degree]
  have cy : Y.card + 1 = G.degree y := by
    unfold Y
    rw [card_erase_add_one my,card_neighborFinset_eq_degree]
  have sx : weight G w x = (∑ t ∈ X, w s(t,x)) + (a+c+1) := by
    rw [weight_neighbors,← sum_erase_add _ _ mx,Sym2.eq_swap (a := x) (b := y),ht]
    exact congrArg (· + (a+c+1)) (sum_congr rfl fun t _ => congrArg w Sym2.eq_swap)
  have sy : weight G w y = (∑ t ∈ Y, w s(t,y)) + (a+c+1) := by
    rw [weight_neighbors,← sum_erase_add _ _ my,ht]
    exact congrArg (· + (a+c+1)) (sum_congr rfl fun t _ => congrArg w Sym2.eq_swap)
  have outX (t : V) (h : t ∈ X) : t ∉ K := by
    obtain ⟨ne,m⟩ := mem_erase.mp h
    have n := ((G.mem_neighborFinset _ _).mp m).ne.symm
    simp [hk,n,ne]
  have outY (t : V) (h : t ∈ Y) : t ∉ K := by
    obtain ⟨ne,m⟩ := mem_erase.mp h
    have n := ((G.mem_neighborFinset _ _).mp m).ne.symm
    simp [hk,n,ne]
  have lx : (X.card-1)*(a+1)+(a+c) ≤ ∑ t ∈ X, w s(t,x) := by
    rw [← sum_erase_add _ _ mv,hr]
    apply Nat.add_le_add_right
    rw [← card_erase_of_mem mv]
    have eq : (X.erase v).card * (a+1) = ∑ _t ∈ X.erase v, (a+1) := by simp
    rw [eq]
    refine sum_le_sum fun t h => ?_
    have m := (mem_erase.mp h).2
    exact hcros t (outX t m) x kx ((G.mem_neighborFinset _ _).mp (mem_erase.mp m).2).symm
  have px : 0 < X.card := card_pos.mpr ⟨v,mv⟩
  have ex : (X.card-1)*(a+1)+(a+1) = X.card*(a+1) := by
    rw [← Nat.succ_mul, show (X.card-1).succ = X.card by omega]
  by_cases big : 3 ≤ c
  · refine ⟨x,kx,?_⟩
    rw [← cx,Nat.succ_mul]
    omega
  have pc : 0 < c := by rw [hc]; exact card_pos.mpr ⟨v,mem_compl.mpr hv⟩
  have py : 0 < Y.card := by
    by_contra! h
    have e := card_eq_zero.mp (show Y.card = 0 by omega)
    rw [e,sum_empty] at sy
    omega
  have noSingle (h : Y.card = 1) (hsmall : X.card = 1) : False := by
    obtain ⟨u,eu⟩ := card_eq_one.mp h
    have mu : u ∈ Y := by simp [eu]
    have ev : X = {v} := by
      obtain ⟨t,et⟩ := card_eq_one.mp hsmall
      rw [et,mem_singleton] at mv
      rw [et,mv]
    rw [ev,sum_singleton] at sx
    rw [eu,sum_singleton] at sy
    have eq := hinj (mem_edgeFinset.mpr (G.mem_edgeSet.mpr hvx))
      (mem_edgeFinset.mpr (G.mem_edgeSet.mpr ((G.mem_neighborFinset _ _).mp (mem_erase.mp mu).2).symm))
      (show w s(v,x) = w s(u,y) by omega)
    rcases Sym2.eq_iff.mp eq with e | e
    · exact hxy.ne e.2
    · exact vy e.1
  have dis : Disjoint X Y := by
    refine disjoint_left.mpr ?_
    intro t h l
    exact hnocom ⟨t,outX t h,((G.mem_neighborFinset _ _).mp (mem_erase.mp h).2).symm,
      ((G.mem_neighborFinset _ _).mp (mem_erase.mp l).2).symm⟩
  have sub : X ∪ Y ⊆ Kᶜ := union_subset (fun t h => mem_compl.mpr (outX t h))
    (fun t h => mem_compl.mpr (outY t h))
  have bd := card_le_card sub
  rw [card_union_of_disjoint dis,← hc] at bd
  exact (noSingle (by omega) (by omega)).elim
private lemma last_repair {v : V} (hk : K = {x,y})
    (hxy : G.Adj x y) (hvx : G.Adj v x) (hv : v ∉ K)
    (hi : Set.InjOn w (G.edgeFinset : Set (Sym2 V)))
    (hr : ∀ e ∈ G.edgeFinset, 1 ≤ w e ∧ w e ≤ G.edgeFinset.card)
    (ho : Set.InjOn (weight G w) (Kᶜ : Finset V))
    (hu : ∀ z ∉ K, weight G w z ≤ d)
    (ht : w s(y,x) = a + c + 1) (hL : w s(v,x) = a + c)
    (hvmax : ∀ z ∉ K, weight G w z ≤ weight G w v)
    (hl : d + 3 ≤ weight G w x) (he : weight G w x = weight G w y) :
    IsAntimagic G := by
  refine valid_swap (mem_edgeFinset.mpr (G.mem_edgeSet.mpr hvx))
    (mem_edgeFinset.mpr (G.mem_edgeSet.mpr hxy.symm)) hi hr ?_
  let u := w ∘ Equiv.swap s(v,x) s(y,x)
  have hy : y ∈ K := by rw [hk]; simp
  have hvy : v ≠ y := fun e => hv (e ▸ hy)
  have tr := transpose w hvx hxy.symm hvy
  have hx' : weight G u x = weight G w x := by
    simpa [u, hxy.ne, hvx.ne.symm] using tr x
  have hy' : weight G u y + 1 = weight G w y := by
    have h := tr y
    simp [hvy.symm, ht, hL] at h
    unfold u
    omega
  have ho' (z : V) (hz : z ∉ K) :
      weight G u z = weight G w z + (if z = v then 1 else 0) := by
    have hzy : z ≠ y := fun e => hz (e ▸ hy)
    have h := tr z
    simp [hzy, ht, hL] at h
    unfold u
    by_cases hzv : z = v <;> simp [hzv] at h ⊢ <;> omega
  change Function.Injective (weight G u)
  apply finish hk (by omega)
  · intro p hp q hq heq
    rw [ho' p hp, ho' q hq] at heq
    have hpm := hvmax p hp
    have hqm := hvmax q hq
    by_cases hpv : p = v
    · by_cases hqv : q = v
      · exact hpv.trans hqv.symm
      simp [hpv, hqv] at heq
      omega
    by_cases hqv : q = v
    · simp [hpv, hqv] at heq
      omega
    apply ho (mem_compl.mpr hp) (mem_compl.mpr hq)
    simpa [hpv, hqv] using heq
  · intro z hz p hp
    rw [ho' z hz]
    have := hu z hz
    rw [hk, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> split <;> omega

/-- At a common neighbour the two incident labels exchange places.
The outside sums stay fixed, and all cross edges still have labels
greater than a. Thus the lower bound applies again at both centres. -/
private lemma common_repair
    (hk : K = {x,y}) (cl : G.IsClique (K : Set V))
    (hxy : x ≠ y) (hz : z ∉ K) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hi : Set.InjOn w (G.edgeFinset : Set (Sym2 V)))
    (hr : ∀ e ∈ G.edgeFinset, 1 ≤ w e ∧ w e ≤ G.edgeFinset.card)
    (ho : Set.InjOn (weight G w) (Kᶜ : Finset V))
    (hx : ∀ v ∉ K, ∀ p ∈ K, G.Adj v p → a < w s(v,p))
    (ht : ∀ p ∈ K, ∀ q ∈ K, p ≠ q → w s(p,q) = a+b+c+1)
    (sep : ∀ v ∉ K, ∀ p ∈ K, weight G w v < G.degree p * (a+1) + (G.neighborFinset p ∩ K).card * (b+c))
    (he : weight G w x = weight G w y) : IsAntimagic G := by
  have ex : s(x,z) ∈ G.edgeFinset := mem_edgeFinset.mpr (G.mem_edgeSet.mpr hxz)
  have ey : s(y,z) ∈ G.edgeFinset := mem_edgeFinset.mpr (G.mem_edgeSet.mpr hyz)
  have wx : x ∈ K := by rw [hk]; simp
  have wy : y ∈ K := by rw [hk]; simp
  refine valid_swap ex ey hi hr ?_
  let u := w ∘ Equiv.swap s(x,z) s(y,z)
  have tr := transpose w hxz hyz hxy
  have ho' (v : V) (hv : v ∉ K) : weight G u v = weight G w v := by
    have hvx : v ≠ x := fun e => hv (e ▸ wx)
    have hvy : v ≠ y := fun e => hv (e ▸ wy)
    simpa [u, hvx, hvy] using tr v
  have hx' (p : V) (hp : p ∈ K) (v : V) (hv : v ∉ K) (hpv : G.Adj p v) :
      a < u s(p,v) := by
    have cross (i : V) (hi : i ∈ K) (j : V) (hj : j ∉ K) (hij : G.Adj i j) :
        a < w s(i,j) := by
      rw [Sym2.eq_swap]
      exact hx j hj i hi hij.symm
    unfold u
    simp only [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs
    · exact cross y wy z hz hyz
    · exact cross x wx z hz hxz
    · exact cross p hp v hv hpv
  have ht' (p : V) (hp : p ∈ K) (q : V) (hq : q ∈ K) (hpq : G.Adj p q) :
      a+b+c < u s(p,q) := by
    have ne (t : V) : s(p,q) ≠ s(t,z) := by
      intro e
      rcases Sym2.eq_iff.mp e with ⟨_,eq⟩ | ⟨eq,_⟩
      · exact hz (eq ▸ hq)
      · exact hz (eq ▸ hp)
    unfold u
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (ne x) (ne y), ht p hp q hq hpq.ne]
    exact Nat.lt_succ_self _
  change Function.Injective (weight G u)
  apply finish hk
  · have hne : w s(x,z) ≠ w s(y,z) := by
      intro e
      have : s(x,z) ≠ s(y,z) := by simp [hxy, hxz.ne]
      exact this (hi ex ey e)
    have tx := tr x
    have ty := tr y
    simp [hxy] at tx
    simp [hxy.symm] at ty
    unfold u
    omega
  · intro p hp q hq heq
    rw [ho' p hp, ho' q hq] at heq
    exact ho (mem_compl.mpr hp) (mem_compl.mpr hq) heq
  · intro v hv p hp
    rw [ho' v hv]
    exact lt_of_lt_of_le (sep v hv p hp) (inside_lower hx' ht' p hp)

end PairRepair

open PairRepair

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {K : Finset V} {w : Sym2 V → ℕ} {a b c d h : ℕ}

/-- Complete the construction for a dominating edge. The distinguished
outside vertex comes last in the ordering by prior sum. -/
theorem repairTwo (hn : 3 ≤ Fintype.card V) (hk : K.card = 2)
    (cl : G.IsClique (K : Set V)) (hb : b = extras G K) (hc : c = Kᶜ.card)
    (hi : Set.InjOn w (G.edgeFinset : Set (Sym2 V)))
    (hr : ∀ e ∈ G.edgeFinset, 1 ≤ w e ∧ w e ≤ G.edgeFinset.card)
    (ho : Set.InjOn (weight G w) (Kᶜ : Finset V))
    (hx : ∀ v ∉ K, ∀ x ∈ K, G.Adj v x → a < w s(v,x))
    (ht : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → w s(x,y) = a+b+c+1)
    (last : Kᶜ.Nonempty → ∃ v ∉ K, ∃ p ∈ K, G.Adj v p ∧ w s(v,p) = a+b+c ∧
      ∀ z ∉ K, weight G w z ≤ weight G w v)
    (sep : ∀ v ∉ K, ∀ p ∈ K, weight G w v < G.degree p * (a+1) + (G.neighborFinset p ∩ K).card * (b+c)) : IsAntimagic G := by
  have hn' : Kᶜ.Nonempty := by rw [← card_pos, card_compl, hk]; omega
  obtain ⟨v, hv, x, hxk, hvx, hL, hvmax⟩ := last hn'
  obtain ⟨y, hyk, hyx⟩ := exists_mem_ne (show 1 < K.card by omega) x
  have hpair : K = {x,y} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset hxk (singleton_subset_iff.mpr hyk)
    rw [card_pair hyx.symm, hk]
  have hxy : G.Adj x y := cl hxk hyk hyx.symm
  by_cases he : weight G w x = weight G w y
  · by_cases hcom : ∃ z ∉ K, G.Adj z x ∧ G.Adj z y
    · obtain ⟨z, hz, hzx, hzy⟩ := hcom
      exact common_repair hpair cl hyx.symm hz hzx.symm hzy.symm hi hr ho hx ht sep he
    have hb0 : b = 0 := hb.trans (no_extras hpair hcom)
    have hvy : ¬G.Adj v y := fun e => hcom ⟨v, hv, hvx, e⟩
    have ht' := ht y hyk x hxk hyx
    simp only [hb0,add_zero] at ht' hL
    obtain ⟨p,hp,strong⟩ := slack hpair hxy hvx hv hc ht' hL hx hi hcom he
    have pc : (G.neighborFinset p ∩ K).card = 1 := by
      have e : G.neighborFinset p ∩ K = K.erase p := by
        ext t
        rw [mem_inter,mem_neighborFinset,mem_erase]
        exact ⟨fun h => ⟨h.1.ne.symm,h.2⟩,fun h => ⟨cl hp h.2 h.1.symm,h.2⟩⟩
      rw [e,card_erase_of_mem hp,hk]
    have cpos : 0 < c := by rw [hc]; exact card_pos.mpr hn'
    refine last_repair (d := G.degree p * (a+1) + c - 1) hpair hxy hvx hv hi hr ho ?_ ht' hL hvmax (by omega) he
    intro z hz
    have m := sep z hz p hp
    rw [pc,hb0,zero_add,one_mul] at m
    omega
  refine ⟨w, hi, hr, finish hpair he ?_ ?_⟩
  · exact fun _ hp _ hq eq => ho (mem_compl.mpr hp) (mem_compl.mpr hq) eq
  · intro z hz p hp
    refine lt_of_lt_of_le (sep z hz p hp) (inside_lower ?_ ?_ p hp)
    · intro u hu t htk e
      rw [Sym2.eq_swap]
      exact hx t htk u hu e.symm
    · intro u hu t htk e
      rw [ht u hu t htk e.ne]
      exact Nat.lt_succ_self _
end AntimagicGraph
namespace AntimagicGraph
open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {K : Finset V} {r : V → V} {a b c : ℕ}

structure Initial (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset V)
    (a b c : ℕ) (w : Sym2 V → ℕ) : Prop where
  block : Block G.edgeFinset 0 w
  outer : Set.InjOn (weight G w) (Kᶜ : Finset V)
  inner : ¬(G.IsClique (K : Set V) ∧ K.card = 2) → Set.InjOn (weight G w) (K : Set V)
  small : ∀ v ∉ K, ∀ u ∉ K, G.Adj v u → w s(v,u) ≤ a
  cross : ∀ v ∉ K, ∀ x ∈ K, G.Adj v x → a < w s(v,x)
  chosen : ∀ v ∉ K, ∃ x ∈ K, G.Adj v x ∧ w s(v,x) ≤ a+b+c ∧
    ∀ y ∈ K, G.Adj v y → y ≠ x → w s(v,y) ≤ a+b
  large : ∀ x ∈ K, ∀ y ∈ K, G.Adj x y → a+b+c < w s(x,y)
  pair : G.IsClique (K : Set V) → K.card = 2 → ∀ x ∈ K, ∀ y ∈ K, x ≠ y → w s(x,y) = a+b+c+1
  last : Kᶜ.Nonempty → ∃ v ∉ K, ∃ p ∈ K, G.Adj v p ∧ w s(v,p) = a+b+c ∧
    ∀ z ∉ K, weight G w z ≤ weight G w v

theorem initial_exists (hk : K.Nonempty) (core : G.IsClique (K : Set V) ∨ Weighted (G.induce (K : Set V))) (dom : Dominates G K)
    (hk2 : 2 ≤ K.card)
    (hr : ∀ v ∉ K, r v ∈ K ∧ G.Adj v (r v))
    (ha : a = (internal G K).card) (hb : b = extras G K) (hc : c = Kᶜ.card) :
    ∃ w, Initial G K a b c w := by
  let I := internal G K
  let X := crossing G K
  let R := reserve K r
  let B := X \ R
  let C := coreEdges G K
  have hR : R ⊆ X := reserve_sub hr
  have hB : B ⊆ X := sdiff_subset
  have hd : Disjoint I X := sepCross G K
  have hdB : Disjoint I B := hd.mono_right hB
  have hdR : Disjoint (I ∪ B) R :=
    Finset.disjoint_union_left.mpr ⟨hd.mono_right hR, sdiff_disjoint⟩
  have part : (I ∪ B) ∪ R = I ∪ X := by
    rw [union_assoc, show B ∪ R = X from sdiff_union_of_subset hR]
  have ci : I.card = a := ha.symm
  have cx : X.card = b+c := by rw [hb,hc]; exact crossing_card dom
  have cr : R.card = c := (reserve_size hr).trans hc.symm
  have cb : B.card = b := by rw [show B = X \ R from rfl, card_sdiff_of_subset hR,cx,cr]; omega
  have cf : (I ∪ B).card = a+b := by rw [card_union_of_disjoint hdB,ci,cb]
  have cp : (I ∪ X).card = a+b+c := by rw [card_union_of_disjoint hd,ci,cx,add_assoc]
  obtain ⟨i,hi,_⟩ := sortedBlock I 0 (fun _ => 0)
  obtain ⟨j,hj,_⟩ := sortedBlock B a (fun _ => 0)
  let f := fun e => i e + j e
  have hf : Block (I ∪ B) 0 f := hi.join (by rw [zero_add,ci]; exact hj) hdB
  obtain ⟨g,hg,ho,hlast⟩ := sortReserve hr f (a+b)
  let p := fun e => f e + g e
  have hp : Block (I ∪ X) 0 p := by
    have z : Block R (0 + (I ∪ B).card) g := by rw [zero_add,cf]; exact hg
    exact part ▸ (hf.join z hdR)
  have choiceCore : ∃ t, Block (coreEdges G K) (a+b+c) t ∧
      (¬(G.IsClique (K : Set V) ∧ K.card = 2) → Set.InjOn (weight G (fun e => p e + t e)) (K : Set V)) ∧
      (G.IsClique (K : Set V) → K.card = 2 → ∀ x ∈ K, ∀ y ∈ K, x ≠ y → t s(x,y) = a+b+c+1) := by
    by_cases cl : G.IsClique (K : Set V)
    · obtain ⟨t,ht,hs,he⟩ := labelCore cl (a+b+c) p
      refine ⟨t,ht,fun h => hs ?_,fun _ => he⟩
      have ne : K.card ≠ 2 := fun e => h ⟨cl,e⟩
      omega
    obtain ⟨t,ht,hs⟩ := weightedCore hk (core.resolve_left cl) (a+b+c) p
    exact ⟨t,ht,fun _ => hs,fun h => (cl h).elim⟩
  obtain ⟨t,ht,hinside,hpair⟩ := choiceCore
  let w := fun e => p e + t e
  have hall : Block G.edgeFinset 0 w := by
    have z : Block C (0 + (I ∪ X).card) t := by rw [zero_add,cp]; exact ht
    rw [← splitEdges G K]
    exact hp.join z (sepCore G K)
  have early (v : V) (hv : v ∉ K) (u : V) : w s(v,u) = p s(v,u) := by
    exact (congrArg (p s(v,u) + ·) (ht.off _ (fun e => hv (core_iff.mp e).2.1))).trans
      (Nat.add_zero _)
  have extW (v : V) (hv : v ∉ K) : weight G w v = weight G p v := by
    rw [weight_neighbors,weight_neighbors]
    exact sum_congr rfl (fun u _ => early v hv u)
  have onR (v : V) (hv : v ∉ K) : w s(v,r v) = g s(v,r v) := by
    have mem : s(v,r v) ∈ R := (reserve_at hr hv).mpr rfl
    rw [early v hv]
    exact (congrArg (· + g s(v,r v)) (hf.off _ (Finset.disjoint_left.mp hdR.symm mem))).trans
      (Nat.zero_add _)
  have onC (x : V) (hx : x ∈ K) (y : V) (hy : y ∈ K) (ne : G.Adj x y) :
      w s(x,y) = t s(x,y) := by
    have mem : s(x,y) ∈ C := core_iff.mpr ⟨ne,hx,hy⟩
    have hz := hp.off _ (Finset.disjoint_left.mp (sepCore G K).symm mem)
    exact (congrArg (· + t s(x,y)) hz).trans (Nat.zero_add _)
  refine ⟨w,hall,?_,hinside,?_,?_,?_,?_,?_,?_⟩
  · intro v hv u hu e
    rw [extW v (mem_compl.mp hv), extW u (mem_compl.mp hu)] at e
    exact ho hv hu e
  · intro v hv u hu hadj
    have m : s(v,u) ∈ I := internal_iff.mpr ⟨hadj,hv,hu⟩
    rw [early v hv]
    change i s(v,u) + j s(v,u) + g s(v,u) ≤ a
    rw [hj.off _ (Finset.disjoint_left.mp hdB m),
      hg.off _ (Finset.disjoint_left.mp (hd.mono_right hR) m), add_zero, add_zero]
    simpa only [zero_add,ci] using (hi.ran _ m).2
  · intro v hv x hx hadj
    by_cases e : x = r v
    · subst x
      rw [onR v hv]
      exact lt_of_le_of_lt (Nat.le_add_right _ _) (hg.ran _ ((reserve_at hr hv).mpr rfl)).1
    · have mx := crossing_iff.mpr ⟨hadj,Or.inl ⟨hv,hx⟩⟩
      have mb : s(v,x) ∈ B := mem_sdiff.mpr ⟨mx, fun m => e ((reserve_at hr hv).mp m)⟩
      rw [early v hv]
      exact lt_of_lt_of_le (hj.ran _ mb).1
        ((Nat.le_add_left _ (i s(v,x))).trans (Nat.le_add_right _ (g s(v,x))))
  · intro v hv
    obtain ⟨hk,hadj⟩ := hr v hv
    refine ⟨r v,hk,hadj,?_,?_⟩
    · rw [onR v hv,hc]
      simpa only [reserve_size hr] using (hg.ran _ ((reserve_at hr hv).mpr rfl)).2
    · intro y _ _ ne
      rw [early v hv]
      have hz := hg.off s(v,y) (fun m => ne ((reserve_at hr hv).mp m))
      change f s(v,y) + g s(v,y) ≤ a+b
      rw [hz, add_zero]
      by_cases h : s(v,y) ∈ I ∪ B
      · simpa only [zero_add,cf] using (hf.ran _ h).2
      · rw [hf.off _ h]; exact Nat.zero_le _
  · intro x hx y hy ne
    rw [onC x hx y hy ne]
    exact (ht.ran _ (core_iff.mpr ⟨ne,hx,hy⟩)).1
  · intro cl hk x hx y hy ne
    exact (onC x hx y hy (cl hx hy ne)).trans (hpair cl hk x hx y hy ne)
  · intro hn
    obtain ⟨v,hv,he,hw⟩ := hlast hn
    refine ⟨v,hv,r v,(hr v hv).1,(hr v hv).2,?_,?_⟩
    · rw [onR v hv, he, hc]
    · intro z hz
      rw [extW z hz,extW v hv]
      exact hw z hz

theorem factors_injective {f : V → ℕ}
    (ho : Set.InjOn f (Kᶜ : Finset V)) (hi : Set.InjOn f K)
    (hs : ∀ v ∉ K, ∀ u ∈ K, f v < f u) : Function.Injective f := by
  intro x y he
  by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
  · exact hi hx hy he
  · exact ((hs y hy x hx).ne he.symm).elim
  · exact ((hs x hx y hy).ne he).elim
  · exact ho (mem_compl.mpr hx) (mem_compl.mpr hy) he

end AntimagicGraph
open AntimagicGraph Finset SimpleGraph
theorem Conjectures.AntimagicGraphs.DominatingInducedSubgraphLift : (by
  let IsAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ f : (Sym2 V → ℕ),
        Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
        Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
  let IsWeightedZeroAntimagicZ : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∀ w : V → ℤ,
        ∃ f : (Sym2 V → ℕ),
          Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
          Function.Injective (fun v : V => w v + ∑ e ∈ G.incidenceFinset v, (f e : ℤ))
  let Cut : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Finset V → Prop :=
    fun {V} _ _ G _ K =>
      let a := (G.edgeFinset.filter (fun e => ∀ x ∈ K, x ∉ e)).card
      let t := fun x : V => (G.neighborFinset x ∩ K).card
      let b := ∑ v ∈ Kᶜ, (t v - 1)
      let c := Kᶜ.card
      2 ≤ K.card ∧ K ≠ Finset.univ ∧
      (∀ v ∉ K, 1 ≤ t v) ∧
      (G.IsClique (K : Set V) ∨ IsWeightedZeroAntimagicZ (G.induce (K : Set V))) ∧
      (∀ u ∈ K, ∀ v ∉ K,
        a * G.degree v + b * t v + c < (a + 1) * G.degree u + (b + c) * t u)
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → 3 ≤ Fintype.card V → ∀ K : Finset V, Cut G K → IsAntimagic G) := by
  classical
  intro _am _weighted _cut V _ _ G _ hconn hn K hcut
  obtain ⟨hk, hproper, hdom, hcore, hgap⟩ := hcut
  have pick : ∀ v : V, ∃ u, v ∉ K → G.Adj v u ∧ u ∈ K := by
    intro v
    by_cases hv : v ∈ K
    · exact ⟨v, fun h => (h hv).elim⟩
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (hdom v hv)
    exact ⟨u, fun _ => by simpa using hu⟩
  choose p hp using pick
  have dom : AntimagicGraph.Dominates G K := fun v hv => ⟨p v,(hp v hv).2,(hp v hv).1⟩
  have hr : ∀ v ∉ K, p v ∈ K ∧ G.Adj v (p v) := fun v hv => (hp v hv).symm
  have hne : K.Nonempty := card_pos.mp (by omega)
  obtain ⟨w,H⟩ := initial_exists (G := G) (K := K) hne hcore dom hk hr rfl rfl rfl
  let a := (internal G K).card
  let b := extras G K
  let c := Kᶜ.card
  have wr : ∀ e ∈ G.edgeFinset, 1 ≤ w e ∧ w e ≤ G.edgeFinset.card := by
    intro e he
    have h := H.block.ran e he
    omega
  have sep : ∀ v ∉ K, ∀ u ∈ K, weight G w v < G.degree u * (a+1) + (G.neighborFinset u ∩ K).card * (b+c) := by
    intro v hv u hu
    refine lt_of_le_of_lt (outside_upper H.small H.chosen v hv) ?_
    have e : a * G.degree v + b * (G.neighborFinset v ∩ K).card + c <
        (a+1) * G.degree u + (b+c) * (G.neighborFinset u ∩ K).card := hgap u hu v hv
    rw [Nat.mul_comm a, Nat.mul_comm b, Nat.mul_comm (a+1), Nat.mul_comm (b+c)] at e
    exact e
  have result : AntimagicGraph.IsAntimagic G := by
    by_cases ex : G.IsClique (K : Set V) ∧ K.card = 2
    · exact repairTwo hn ex.2 ex.1 rfl rfl H.block.inj wr H.outer H.cross (H.pair ex.1 ex.2) H.last sep
    refine ⟨w,H.block.inj,wr,factors_injective H.outer (H.inner ex) ?_⟩
    intro v hv u hu
    refine lt_of_lt_of_le (sep v hv u hu) (inside_lower ?_ H.large u hu)
    intro x hx y hy e
    rw [Sym2.eq_swap]
    exact H.cross y hy x hx e.symm
  obtain ⟨f,hf,hi⟩ := isAntimagic_iff_bijective.mp result
  refine ⟨f,?_,hi⟩
  have eq : (G.edgeFinset : Set (Sym2 V)) = G.edgeSet := Set.ext fun _ => mem_edgeFinset
  rw [eq] at hf
  exact hf

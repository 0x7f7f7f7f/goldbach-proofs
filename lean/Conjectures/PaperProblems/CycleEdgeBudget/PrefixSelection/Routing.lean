import Mathlib

namespace CyclePartitionProof

/-!
# Greedy routing in a graph with a supply of predecessors
Increasing sets follow Conlon, Fox and Sudakov. Group constraints in the
routing procedure come from the decomposition argument of OpenAI.
-/

open Finset SimpleGraph

namespace PrefixSelection.Routing

variable {V : Type*} {G : SimpleGraph V} {x y : V} [DecidableEq V]

def inside (p : G.Walk x y) : Finset V := (p.support.toFinset.erase x).erase y

def used (p : G.Walk x y) : Finset (Sym2 V) := p.edges.toFinset

@[simp] lemma mem_inside {p : G.Walk x y} {z : V} :
    z ∈ inside p ↔ z ≠ y ∧ z ≠ x ∧ z ∈ p.support := by simp [inside]

@[simp] lemma mem_used {p : G.Walk x y} {e : Sym2 V} :
    e ∈ used p ↔ e ∈ p.edges := List.mem_toFinset

lemma card_inside (p : G.Walk x y) : (inside p).card ≤ p.length := by
  have hx : x ∈ p.support.toFinset := List.mem_toFinset.mpr p.start_mem_support
  have hl := List.toFinset_card_le p.support
  rw [Walk.length_support] at hl
  unfold inside
  apply le_trans (card_le_card (erase_subset _ _))
  rw [card_erase_of_mem hx]
  omega

lemma card_used (p : G.Walk x y) : (used p).card ≤ p.length := by
  simpa [used] using List.toFinset_card_le p.edges

variable [Fintype V]

def adjacentIn (T : Finset (Sym2 V)) (z : V) : Finset V :=
  univ.filter fun w => s(z,w) ∈ T

@[simp] theorem mem_adjacentIn {T : Finset (Sym2 V)} {z w : V} :
    w ∈ adjacentIn T z ↔ s(z,w) ∈ T := by simp [adjacentIn]

/-- Rank 1 is joined directly to the root. Higher ranks always offer
many sampled neighbours at a smaller rank. -/
structure Supply (G : SimpleGraph V) [DecidableRel G.Adj] (Z : Finset V) (d L : ℕ) where
  rank : V → V → ℕ
  bound : ∀ x v, rank x v < L
  pos : ∀ x v, v ≠ x → 0 < rank x v
  direct : ∀ x v, rank x v = 1 → G.Adj v x
  first : ∀ v, d ≤ (Z.filter (G.Adj v)).card
  earlier : ∀ x v, 2 ≤ rank x v →
    d ≤ (Z.filter fun w => G.Adj v w ∧ rank x w < rank x v).card

structure Good (Z W : Finset V) (F : Finset (Sym2 V)) (L : ℕ) (p : G.Walk x y) : Prop where
  simple : p.IsPath
  low : 2 ≤ p.length
  high : p.length ≤ L
  sampled : inside p ⊆ Z
  avoids : Disjoint (inside p) W
  fresh : Disjoint (used p) F

variable [DecidableRel G.Adj] {Z : Finset V} {d L : ℕ}

/-- Route y to x by first moving into Z and then decreasing rank.
Avoid the neighbours of the root with a blocked final edge throughout. -/
theorem Supply.route (P : Supply G Z d L) (W : Finset V) (F : Finset (Sym2 V))
    (hne : y ≠ x)
    (budget : ∀ v, W.card + 2 + (adjacentIn F x).card + (adjacentIn F v).card < d) :
    ∃ p : G.Walk y x, Good Z W F L p := by
  let A : V → Prop := fun z => z ∈ Z ∧ z ∉ W ∧ z ≠ x ∧ z ≠ y ∧ s(x,z) ∉ F
  have pick (v : V) (T : Finset V) (ht : d ≤ T.card) :
      ∃ z ∈ T, z ∉ W ∧ z ≠ x ∧ z ≠ y ∧ s(x,z) ∉ F ∧ s(v,z) ∉ F := by
    let B := (insert x (insert y W)) ∪ adjacentIn F x ∪ adjacentIn F v
    have small : B.card < T.card := by
      have h₁ := card_insert_le y W
      have h₂ := card_insert_le x (insert y W)
      have h₃ := card_union_le (insert x (insert y W)) (adjacentIn F x)
      have h₄ := card_union_le (insert x (insert y W) ∪ adjacentIn F x) (adjacentIn F v)
      have := budget v
      unfold B
      omega
    obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card small
    refine ⟨z,hz,?_⟩
    simp only [B, mem_union, mem_insert, mem_adjacentIn] at hz'
    tauto
  have down (v : V) (hv : A v) :
      ∃ p : G.Walk v x, p.IsPath ∧ p.length ≤ P.rank x v ∧ 1 ≤ p.length ∧
        (∀ z ∈ p.support, z = x ∨ (A z ∧ P.rank x z ≤ P.rank x v)) ∧
        (∀ e ∈ p.edges, e ∉ F) := by
    induction v using (measure (P.rank x)).wf.induction with
    | h v ih =>
      have hpos := P.pos x v hv.2.2.1
      by_cases h1 : P.rank x v = 1
      · let h := P.direct x v h1
        refine ⟨h.toWalk, h.isPath_toWalk, by simp [h1], by simp, ?_, ?_⟩
        · intro z hz
          simp [SimpleGraph.Adj.toWalk] at hz
          rcases hz with rfl | rfl
          · exact Or.inr ⟨hv, le_rfl⟩
          · exact Or.inl rfl
        · intro e he
          simp [SimpleGraph.Adj.toWalk] at he
          rw [he, Sym2.eq_swap]
          exact hv.2.2.2.2
      obtain ⟨w,hw,hwW,hwx,hwy,hfx,hfv⟩ := pick v _ (P.earlier x v (by omega))
      obtain ⟨hwZ,hvw,hwlt⟩ := mem_filter.mp hw
      obtain ⟨p,hp,hl,_,hs,hf⟩ := ih w hwlt ⟨hwZ,hwW,hwx,hwy,hfx⟩
      have hvp : v ∉ p.support := by
        intro hvp'
        rcases hs v hvp' with h | ⟨_,h⟩
        · exact hv.2.2.1 h
        · exact (not_le_of_gt hwlt) h
      refine ⟨p.cons hvw, hp.cons hvp, ?_, ?_, ?_, ?_⟩
      · rw [Walk.length_cons]
        omega
      · simp
      · intro z hz
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact Or.inr ⟨hv,le_rfl⟩
        · exact (hs z hz).imp_right (fun h => ⟨h.1,h.2.trans hwlt.le⟩)
      · intro e he
        rw [Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | he
        · exact hfv
        · exact hf _ he
  obtain ⟨v,hv,hvW,hvx,hvy,hfx,hfy⟩ := pick y _ (P.first y)
  obtain ⟨hvZ,hyv⟩ := mem_filter.mp hv
  obtain ⟨p,hp,hl,hl',hs,hf⟩ := down v ⟨hvZ,hvW,hvx,hvy,hfx⟩
  have hyp : y ∉ p.support := by
    intro h
    rcases hs y h with h | ⟨h,_⟩
    · exact hne h
    · exact h.2.2.2.1 rfl
  have hmid {z : V} (hz : z ∈ inside (p.cons hyv)) : A z := by
    obtain ⟨hzx,hzy,hmem⟩ := mem_inside.mp hz
    rw [Walk.support_cons, List.mem_cons] at hmem
    exact ((hs z (hmem.resolve_left hzy)).resolve_left hzx).1
  refine ⟨p.cons hyv, hp.cons hyp, ?_, ?_, fun _ hz => (hmid hz).1,
    disjoint_left.mpr (fun _ hz => (hmid hz).2.1), ?_⟩
  · rw [Walk.length_cons]
    omega
  · have := P.bound x v
    rw [Walk.length_cons]
    omega
  · apply Finset.disjoint_left.mpr
    intro e he
    rw [mem_used, Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact hfy
    · exact hf _ he

lemma card_adjacent_union (E F : Finset (Sym2 V)) (v : V) :
    (adjacentIn (E ∪ F) v).card ≤ (adjacentIn E v).card + (adjacentIn F v).card := by
  have hu : adjacentIn (E ∪ F) v = adjacentIn E v ∪ adjacentIn F v := by ext; simp
  rw [hu]
  exact card_union_le _ _

lemma sum_adjacent (E : Finset (Sym2 V)) :
    (∑ v, (adjacentIn E v).card) ≤ 2 * E.card := by
  induction E using Finset.induction_on with
  | empty => simp [adjacentIn]
  | @insert e E he ih =>
    induction e using Sym2.ind with
    | _ x y =>
      have hs (v : V) : (adjacentIn {s(x,y)} v).card ≤
          (if v = x then 1 else 0) + (if v = y then 1 else 0) := by
        let U := if v = x then ({y} : Finset V) else ∅
        let W := if v = y then ({x} : Finset V) else ∅
        have sub : adjacentIn {s(x,y)} v ⊆ U ∪ W := by
          intro w hw
          simp only [mem_adjacentIn, mem_singleton, Sym2.eq_iff] at hw
          rcases hw with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact mem_union_left _ (by simp [U])
          · exact mem_union_right _ (by simp [W])
        apply (card_le_card sub).trans
        apply (card_union_le _ _).trans
        simp [U, W, apply_ite Finset.card]
      rw [card_insert_of_notMem he, ← singleton_union]
      calc
        _ ≤ ∑ v, ((if v = x then 1 else 0) + (if v = y then 1 else 0) +
            (adjacentIn E v).card) := Finset.sum_le_sum fun v _ =>
              (card_adjacent_union _ _ _).trans (Nat.add_le_add_right (hs v) _)
        _ ≤ _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', mem_univ, ite_true]
          omega

omit [DecidableRel G.Adj] in
lemma used_support {p : G.Walk x y} {w z : V} (h : w ∈ adjacentIn (used p) z) :
    z ∈ p.support := by
  rw [mem_adjacentIn, mem_used] at h
  exact Walk.mem_support_iff_exists_mem_edges.mpr (Or.inr ⟨s(z,w),h,by simp⟩)

omit [DecidableRel G.Adj] in
lemma used_degree {p : G.Walk x y} (hp : p.IsPath) (z : V) :
    (adjacentIn (used p) z).card ≤ 2 := by
  by_cases hz : z ∈ p.support
  · obtain ⟨q,r,hq,hr,rfl⟩ := hp.mem_support_iff_exists_append.mp hz
    apply le_trans _ (card_le_two (a := q.penultimate) (b := r.snd))
    apply card_le_card
    intro w hw
    rw [mem_adjacentIn, mem_used, Walk.edges_append, List.mem_append] at hw
    rcases hw with hw | hw
    · exact mem_insert.mpr (Or.inl (hq.eq_penultimate_of_mem_edges hw))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (hr.eq_snd_of_mem_edges hw)))
  · have hnil : adjacentIn (used p) z = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun _ h => hz (used_support h))
    simp [hnil]

omit [DecidableRel G.Adj] in
lemma used_outside {p : G.Walk x y} (hp : p.IsPath) {v : V} (hv : v ∉ inside p) :
    (adjacentIn (used p) v).card ≤ if v = x ∨ v = y then 1 else 0 := by
  split
  · rename_i h
    rcases h with rfl | rfl
    · apply card_le_one.mpr
      intro u hu w hw
      rw [mem_adjacentIn, mem_used] at hu hw
      exact (hp.eq_snd_of_mem_edges hu).trans (hp.eq_snd_of_mem_edges hw).symm
    · apply card_le_one.mpr
      intro u hu w hw
      rw [mem_adjacentIn, mem_used] at hu hw
      exact (hp.eq_penultimate_of_mem_edges hu).trans (hp.eq_penultimate_of_mem_edges hw).symm
  · rename_i h
    have hnil : adjacentIn (used p) v = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro _ hw
      exact hv (mem_inside.mpr ⟨(not_or.mp h).2, (not_or.mp h).1, used_support hw⟩)
    simp [hnil]

def busy (E : Finset (Sym2 V)) (d : ℕ) : Finset V :=
  univ.filter fun v => d ≤ 4*(adjacentIn E v).card

lemma busy_budget (E : Finset (Sym2 V)) (hd : 0 < d) (he : 64*E.card ≤ d*d) :
    8*(busy E d).card ≤ d := by
  have h : (busy E d).card*d ≤ 8*E.card := by
    calc
      _ = ∑ _ ∈ busy E d, d := by simp
      _ ≤ ∑ v ∈ busy E d, 4*(adjacentIn E v).card :=
        Finset.sum_le_sum fun _ hv => (mem_filter.mp hv).2
      _ ≤ ∑ v, 4*(adjacentIn E v).card :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := by rw [← Finset.mul_sum]; linarith [sum_adjacent E]
  apply Nat.le_of_mul_le_mul_right _ hd
  linarith

structure Demand (V T : Type*) where
  src : V
  dst : V
  ne : src ≠ dst
  avoid : Finset V
  team : T

variable {I T : Type*} [DecidableEq T]

abbrev Paths (G : SimpleGraph V) (q : I → Demand V T) :=
  ∀ i, G.Walk (q i).src (q i).dst

def hits (q : I → Demand V T) (S : Finset I) (v : V) :=
  (S.filter fun i => v = (q i).src ∨ v = (q i).dst).card

def edges {q : I → Demand V T} (S : Finset I) (Q : Paths G q) :=
  S.biUnion fun i => used (Q i)

def others {q : I → Demand V T} (S : Finset I) (Q : Paths G q) (i : I) :=
  (S.filter fun j => (q i).team = (q j).team).biUnion fun j => inside (Q j)

structure Packed (q : I → Demand V T) (Z : Finset V) (F : Finset (Sym2 V))
    (d L : ℕ) (S : Finset I) (Q : Paths G q) : Prop where
  valid : ∀ i ∈ S, Good Z (q i).avoid F L (Q i)
  separate : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (used (Q i)) (used (Q j))
  teams : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (q i).team = (q j).team →
    Disjoint (inside (Q i)) (inside (Q j))
  bound : ∀ v, 4*(adjacentIn (edges S Q) v).card ≤ d + 8 + 4*hits q S v

variable {q : I → Demand V T} {S : Finset I} {Q : Paths G q} {F : Finset (Sym2 V)}

omit [DecidableRel G.Adj] [DecidableEq T] in
lemma Packed.cost (h : Packed q Z F d L S Q) : (edges S Q).card ≤ S.card * L := by
  refine card_biUnion_le.trans (le_trans (Finset.sum_le_sum fun i hi =>
    (card_used (Q i)).trans (h.valid i hi).high) ?_)
  simp

omit [DecidableRel G.Adj] in
lemma Packed.team_cost (h : Packed q Z F d L S Q) (i : I) :
    (others S Q i).card ≤ (S.filter fun j => (q i).team = (q j).team).card * L := by
  refine card_biUnion_le.trans (le_trans (Finset.sum_le_sum fun j hj =>
    (card_inside (Q j)).trans (h.valid j (mem_filter.mp hj).1).high) ?_)
  simp

variable [DecidableEq I]

omit [DecidableEq T] [Fintype V] in
lemma hits_insert {i : I} (hi : i ∉ S) (q : I → Demand V T) (v : V) :
    hits q (insert i S) v = hits q S v + if v = (q i).src ∨ v = (q i).dst then 1 else 0 := by
  unfold hits
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (fun h => hi (mem_filter.mp h).1)]
  · simp

omit [DecidableRel G.Adj] in
lemma Packed.extend (h : Packed q Z F d L S Q) {i : I} (hi : i ∉ S)
    (p : G.Walk (q i).src (q i).dst)
    (hp : Good Z ((q i).avoid ∪ others S Q i ∪ busy (edges S Q) d)
      (F ∪ edges S Q) L p) : Packed q Z F d L (insert i S) (Function.update Q i p) := by
  have hgood : Good Z (q i).avoid F L p :=
    ⟨hp.simple, hp.low, hp.high, hp.sampled,
      Finset.disjoint_left.mpr fun _ hv h' => Finset.disjoint_left.mp hp.avoids hv
        (mem_union_left _ (mem_union_left _ h')),
      Finset.disjoint_left.mpr fun _ hv h' => Finset.disjoint_left.mp hp.fresh hv
        (mem_union_left _ h')⟩
  have fresh (j) (hj : j ∈ S) : Disjoint (used p) (used (Q j)) := by
    apply Finset.disjoint_left.mpr
    intro e he he'
    exact Finset.disjoint_left.mp hp.fresh he (mem_union_right _ (mem_biUnion.mpr ⟨j,hj,he'⟩))
  have team (j) (hj : j ∈ S) (he : (q i).team = (q j).team) :
      Disjoint (inside p) (inside (Q j)) := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    exact Finset.disjoint_left.mp hp.avoids hv
      (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨j,mem_filter.mpr ⟨hj,he⟩,hv'⟩)))
  have old (j) (hj : j ∈ S) : Function.update Q i p j = Q j :=
    Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
  have edge_eq : edges (insert i S) (Function.update Q i p) = used p ∪ edges S Q := by
    unfold edges
    rw [biUnion_insert, Function.update_self]
    congr 1
    exact biUnion_congr rfl (fun j hj => by rw [old j hj])
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · simpa only [Function.update_self] using hgood
    · rw [old j hj]
      exact h.valid j hj
  · intro j hj k hk hne
    rcases mem_insert.mp hj with rfl | hj
    · have hk' := (mem_insert.mp hk).resolve_left hne.symm
      rw [Function.update_self,old k hk']
      exact fresh k hk'
    · rw [old j hj]
      rcases mem_insert.mp hk with rfl | hk
      · rw [Function.update_self]
        exact (fresh j ((mem_insert.mp hj).resolve_left hne)).symm
      · rw [old k hk]
        exact h.separate j hj k hk hne
  · intro j hj k hk hne he
    rcases mem_insert.mp hj with rfl | hj
    · have hk' := (mem_insert.mp hk).resolve_left hne.symm
      rw [Function.update_self,old k hk']
      exact team k hk' he
    · rw [old j hj]
      rcases mem_insert.mp hk with rfl | hk
      · rw [Function.update_self]
        exact (team j ((mem_insert.mp hj).resolve_left hne) he.symm).symm
      · rw [old k hk]
        exact h.teams j hj k hk hne he
  · intro v
    rw [edge_eq, hits_insert hi]
    have hsum := card_adjacent_union (used p) (edges S Q) v
    by_cases hv : v ∈ inside p
    · have hlow : 4*(adjacentIn (edges S Q) v).card < d := by
        exact lt_of_not_ge fun h' => Finset.disjoint_left.mp hp.avoids hv
          (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h'⟩))
      have := used_degree hp.simple v
      omega
    · have := used_outside hp.simple hv
      have := h.bound v
      omega

/-- Route a finite family with bounded endpoint and group loads. Vertex
sets used by different groups may overlap, but edges never do. -/
theorem Supply.pack (P : Supply G Z d L) (q : I → Demand V T)
    (S : Finset I) (F : Finset (Sym2 V)) {k Δ z b : ℕ}
    (hmin : 32 ≤ d) (hwidth : 16*(k+Δ+z+b*L+1) ≤ d)
    (harea : 64*(S.card*L) ≤ d*d)
    (hload : ∀ v, hits q S v ≤ k) (hF : ∀ v, (adjacentIn F v).card ≤ Δ)
    (havoid : ∀ i ∈ S, (q i).avoid.card ≤ z)
    (hteam : ∀ i ∈ S, (S.filter fun j => (q i).team = (q j).team).card ≤ b) :
    ∃ Q : Paths G q, Packed q Z F d L S Q ∧
      ∀ v, 4*(adjacentIn (edges S Q) v).card ≤ d+8+4*k := by
  have aux : ∀ R : Finset I, R ⊆ S → ∃ Q : Paths G q, Packed q Z F d L R Q := by
    intro R
    induction R using Finset.induction_on with
    | empty =>
      intro _
      have hp (i : I) := P.route ∅ ∅ (q i).ne (by
        intro v
        simp [adjacentIn]
        omega)
      choose Q _ using hp
      exact ⟨Q, by constructor <;> simp [edges,adjacentIn]⟩
    | @insert i R hi ih =>
      intro hR
      have hiS := hR (mem_insert_self i R)
      have hs := (insert_subset_iff.mp hR).2
      obtain ⟨Q,h⟩ := ih hs
      have e1 := h.cost
      have e2 := Nat.mul_le_mul_right L (card_le_card hs)
      have e3 := busy_budget (edges R Q) (show 0 < d by omega) (by omega)
      have h1 := h.team_cost i
      have h2 := card_le_card (filter_subset_filter (fun j => (q i).team = (q j).team) hs)
      have h3 := Nat.mul_le_mul_right L (h2.trans (hteam i hiS))
      let W := (q i).avoid ∪ others R Q i ∪ busy (edges R Q) d
      have sw : 8*W.card ≤ 8*z + 8*(b*L) + d := by
        have := havoid i hiS
        have ex := card_union_le (q i).avoid (others R Q i)
        have ey := card_union_le ((q i).avoid ∪ others R Q i) (busy (edges R Q) d)
        unfold W
        omega
      have deg (v : V) :
          4*(adjacentIn (F ∪ edges R Q) v).card ≤ 4*Δ+d+8+4*k := by
        have hv : hits q R v ≤ k :=
          (card_le_card (filter_subset_filter _ hs)).trans (hload v)
        have hx := hF v
        have hy := h.bound v
        have := card_adjacent_union F (edges R Q) v
        omega
      obtain ⟨p,hp⟩ := P.route W (F ∪ edges R Q) (q i).ne (by
        intro v
        have hleft := deg (q i).dst
        have hright := deg v
        omega)
      exact ⟨_,h.extend hi p hp⟩
  obtain ⟨Q,h⟩ := aux S (by exact fun _ h' => h')
  refine ⟨Q,h,fun v => ?_⟩
  exact (h.bound v).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (hload v)) _)

/-! ## Producing a supply from actual cut expansion -/

namespace Growth

noncomputable section

def missing (S : Finset V) := univ \ S

def size (V : Type*) [Fintype V] : ℝ := Fintype.card V

def threshold (r h : ℝ) := h^2 / (2*r)

def stepCount (r h : ℝ) := ⌈(2*r/h)*Real.log (2*r/h)⌉₊

def width (r h : ℝ) := 8*(r/h)*Real.logb 2 (2*r/h)

/-- Expansion measured by summing the cut incidences on the complement. -/
def Expands (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℝ) : Prop :=
  ∀ S : Finset V, h * min (S.card : ℝ) ((missing S).card : ℝ) ≤
    ∑ v ∈ missing S, ((G.neighborFinset v ∩ S).card : ℝ)

/-- A constant threshold works at every stage. This gives contraction
from the first stage and avoids a separate argument at half the vertices. -/
def gain (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℝ) (S : Finset V) : Finset V :=
  (missing S).filter fun v => threshold (size V) h ≤ ((G.neighborFinset v ∩ S).card : ℝ)

def front (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℝ) (x : V) : ℕ → Finset V
  | 0 => insert x (G.neighborFinset x)
  | j+1 => front G h x j ∪ gain G h (front G h x j)

variable {h : ℝ}

lemma missing_count (S : Finset V) :
    (S.card : ℝ) + ((missing S).card : ℝ) = size V := by
  unfold size missing
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Nat.cast_sub (card_le_univ _)]
  ring

lemma Expands.degree (E : Expands G h) (hn : 2 ≤ Fintype.card V) (x : V) :
    h ≤ (G.degree x : ℝ) := by
  let S := univ.erase x
  have he : missing S = {x} := by ext; simp [missing,S]
  have hs : 1 ≤ (S.card : ℝ) := by
    have : S.card = Fintype.card V - 1 := by simp [S]
    exact_mod_cast (show 1 ≤ S.card by omega)
  have hi : G.neighborFinset x ∩ S = G.neighborFinset x := by
    apply inter_eq_left.mpr
    intro y hy
    have hy' : G.Adj x y := by simpa using hy
    exact mem_erase.mpr ⟨hy'.ne.symm, mem_univ _⟩
  have hc := E S
  rw [he, card_singleton, Nat.cast_one, min_eq_right hs, mul_one,
    Finset.sum_singleton, hi, G.card_neighborFinset_eq_degree] at hc
  exact hc

lemma contraction_scalar {s m r a : ℝ} (hh : 0 < h) (hs : h ≤ s) (hm : 0 ≤ m)
    (ht : s + m = r) (hg : h * min s m ≤ a*s + m*threshold r h) :
    m - a ≤ (1-h/(2*r))*m := by
  have hp : 0 < s := hh.trans_le hs
  have hr : 0 < r := by linarith
  have hb : (h+s)*m ≤ 2*r*min s m := by
    rcases le_total s m with hsm|hms
    · rw [min_eq_left hsm]
      nlinarith [mul_le_mul_of_nonneg_right hs hm,
        mul_le_mul_of_nonneg_right (show m ≤ r by linarith) hp.le]
    · rw [min_eq_right hms]
      exact mul_le_mul_of_nonneg_right (by linarith) hm
  have ht' : 2*r*(a*s + m*threshold r h) = 2*r*(a*s)+m*h^2 := by
    unfold threshold
    field_simp
  have ha : h*m ≤ a*(2*r) := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [ht', mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2*r),
      mul_le_mul_of_nonneg_left hb hh.le]
  have hdiv := (div_le_iff₀ (show 0 < 2*r by positivity)).mpr ha
  rw [mul_div_right_comm] at hdiv
  linarith

lemma Expands.contract (E : Expands G h) (hh : 0 < h) {S : Finset V}
    (hs : h ≤ (S.card : ℝ)) :
    ((missing (S ∪ gain G h S)).card : ℝ) ≤
      (1-h/(2*size V)) * ((missing S).card : ℝ) := by
  let A := gain G h S
  let T := missing S
  have hA : A ⊆ T := filter_subset _ _
  have hmissing : missing (S ∪ A) = T \ A := by ext; simp [T,missing,not_or]
  have hsize := missing_count S
  have hr : 0 < size V := by
    have : 0 ≤ ((missing S).card : ℝ) := by positivity
    linarith
  have hgood : (∑ v ∈ A, ((G.neighborFinset v ∩ S).card : ℝ)) ≤ A.card*(S.card:ℝ) := by
    apply le_trans (Finset.sum_le_sum fun v (_ : v ∈ A) =>
      Nat.cast_le (α := ℝ) |>.mpr (card_le_card (inter_subset_right (s₁ := G.neighborFinset v) (s₂ := S))))
    simp
  have hbad : (∑ v ∈ T \ A, ((G.neighborFinset v ∩ S).card : ℝ)) ≤
      T.card*threshold (size V) h := by
    have hb (v) (hv : v ∈ T \ A) :
        ((G.neighborFinset v ∩ S).card : ℝ) ≤ threshold (size V) h := by
      exact le_of_not_ge fun h' => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,h'⟩)
    apply le_trans (Finset.sum_le_sum hb)
    rw [Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset))
    unfold threshold
    positivity
  rw [hmissing, card_sdiff_of_subset hA, Nat.cast_sub (card_le_card hA)]
  apply contraction_scalar hh hs (by positivity) hsize
  have hcut := E S
  rw [← Finset.sum_sdiff hA] at hcut
  exact hcut.trans (by rw [add_comm]; exact add_le_add hgood hbad)

lemma shrink_power {r : ℝ} (hh : 0 < h) (hle : h ≤ r) :
    (1-h/(2*r)) ^ stepCount r h * r ≤ h/2 := by
  have hr := hh.trans_le hle
  have h0 : 0 ≤ 1-h/(2*r) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have hlog : Real.log (2*r/h) ≤ (stepCount r h : ℝ)*(h/(2*r)) := by
    have hc := Nat.le_ceil ((2*r/h)*Real.log (2*r/h))
    calc
      _ = (2*r/h)*Real.log (2*r/h)*(h/(2*r)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
  calc
    _ ≤ Real.exp (-(h/(2*r))) ^ stepCount r h * r := by
      apply mul_le_mul_of_nonneg_right _ hr.le
      exact pow_le_pow_left₀ h0 (by linarith [Real.add_one_le_exp (-(h/(2*r)))]) _
    _ = Real.exp (-((stepCount r h : ℝ)*(h/(2*r)))) * r := by
      rw [← Real.exp_nat_mul, mul_neg]
    _ ≤ Real.exp (-(Real.log (2*r/h))) * r :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hlog)) hr.le
    _ = _ := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp

lemma width_bound {r : ℝ} (hh : 0 < h) (hle : h ≤ r) :
    stepCount r h + 3 ≤ ⌊width r h⌋₊ := by
  have hr := hh.trans_le hle
  have h2 : (2:ℝ) ≤ 2*r/h := (le_div_iff₀ hh).mpr (by linarith)
  have hlog : 1 ≤ Real.logb 2 (2*r/h) := by
    convert Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num) h2 using 1
    norm_num
  have hlog' : Real.log (2*r/h) ≤ Real.logb 2 (2*r/h) := by
    have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold Real.logb
    apply (le_div_iff₀ l).mpr
    exact mul_le_of_le_one_right (Real.log_nonneg (by linarith))
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
  apply Nat.le_floor
  rw [Nat.cast_add, Nat.cast_ofNat]
  have hc : (stepCount r h : ℝ) < (2*r/h)*Real.log (2*r/h)+1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
  have hd := mul_le_mul_of_nonneg_left hlog' (show 0 ≤ 2*r/h by positivity)
  have hprod := mul_le_mul h2 hlog (by norm_num) (by positivity)
  unfold width
  rw [mul_div_assoc] at hc hd hprod ⊢
  linarith

lemma Expands.front_large (E : Expands G h) (hn : 2 ≤ Fintype.card V)
    (x : V) (j : ℕ) : h ≤ ((front G h x j).card : ℝ) := by
  induction j with
  | zero =>
    have hdeg := E.degree hn x
    rw [← G.card_neighborFinset_eq_degree] at hdeg
    exact hdeg.trans (Nat.cast_le.mpr (card_le_card (subset_insert _ _)))
  | succ j ih =>
    rw [front]
    exact ih.trans (Nat.cast_le.mpr (card_le_card subset_union_left))

lemma Expands.front_all (E : Expands G h) (hn : 2 ≤ Fintype.card V)
    (hh : 0 < h) (hr : h ≤ size V) (x v : V) :
    v ∈ front G h x (stepCount (size V) h + 1) := by
  have hp := hh.trans_le hr
  let r := size V
  let c := 1-h/(2*r)
  have hc : 0 ≤ c := sub_nonneg.mpr
    ((div_le_one (by unfold r; positivity)).mpr (by unfold r; linarith))
  have small (j : ℕ) : ((missing (front G h x j)).card : ℝ) ≤ c^j * r := by
    induction j with
    | zero =>
      rw [pow_zero, one_mul]
      exact Nat.cast_le.mpr (card_le_univ _)
    | succ j ih =>
      rw [front, pow_succ', mul_assoc]
      exact (E.contract hh (E.front_large hn x j)).trans (mul_le_mul_of_nonneg_left ih hc)
  let S := front G h x (stepCount r h)
  have hm : ((missing S).card : ℝ) ≤ h/2 := (small _).trans (shrink_power hh hr)
  rw [front]
  by_cases hv : v ∈ S
  · exact mem_union_left _ hv
  apply mem_union_right
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hv⟩,?_⟩
  have sub : G.neighborFinset v ⊆ (G.neighborFinset v ∩ S) ∪ missing S := by
    intro w hw
    by_cases h' : w ∈ S
    · exact mem_union_left _ (mem_inter.mpr ⟨hw,h'⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,h'⟩)
  have hdeg := E.degree hn v
  rw [← G.card_neighborFinset_eq_degree] at hdeg
  have hk : ((G.neighborFinset v).card : ℝ) ≤
      ((G.neighborFinset v ∩ S).card : ℝ) + (missing S).card := by
    exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
  have hth : threshold (size V) h ≤ h/2 := by
    unfold threshold
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hr hh.le]
  exact hth.trans (by change h/2 ≤ ((G.neighborFinset v ∩ S).card : ℝ); linarith)

/-- There are only |V|² fixed predecessor sets. Choosing a sample that
meets them and the ordinary neighbourhoods suffices for all later demands. -/
theorem Expands.frame (E : Expands G h) (hn : 2 ≤ Fintype.card V)
    (hh : 0 < h) (hr : h ≤ size V) :
    ∃ A : V → V → Finset V,
      (∀ x v, threshold (size V) h ≤ ((A x v).card : ℝ)) ∧
      ∀ (Z : Finset V) (d : ℕ),
        (∀ v, d ≤ (Z ∩ G.neighborFinset v).card) →
        (∀ x v, d ≤ (Z ∩ A x v).card) →
        Nonempty (Supply G Z d ⌊width (size V) h⌋₊) := by
  have enters (x v : V) : ∃ j, v ∈ front G h x j :=
    ⟨_, E.front_all hn hh hr x v⟩
  let atLevel (x v : V) := Nat.find (enters x v)
  have seen (x v : V) : v ∈ front G h x (atLevel x v) := Nat.find_spec (enters x v)
  have early {x v : V} {j} (hj : v ∈ front G h x j) : atLevel x v ≤ j :=
    Nat.find_min' (enters x v) hj
  have added {x v : V} (hxv : atLevel x v ≠ 0) :
      v ∈ gain G h (front G h x (atLevel x v - 1)) := by
    have hs := seen x v
    rw [show atLevel x v = (atLevel x v - 1) + 1 by omega, front] at hs
    apply (mem_union.mp hs).resolve_left
    intro hm
    have := early hm
    omega
  let rank (x v : V) := if v = x then 0 else atLevel x v + 1
  let A (x v : V) := if atLevel x v = 0 then G.neighborFinset v
    else G.neighborFinset v ∩ front G h x (atLevel x v - 1)
  refine ⟨A,?_,?_⟩
  · intro x v
    unfold A
    split
    · rw [G.card_neighborFinset_eq_degree]
      apply le_trans _ (E.degree hn v)
      unfold threshold
      have hp := hh.trans_le hr
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hr hh.le]
    · rename_i hz
      exact (mem_filter.mp (added hz)).2
  · intro Z d first earlier
    refine ⟨⟨rank, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro x v
      have := early (E.front_all hn hh hr x v)
      have := width_bound hh hr
      unfold rank
      split <;> omega
    · intro x v hv
      simp [rank,hv]
    · intro x v hv
      by_cases he : v = x
      · simp [he, rank] at hv
      have hzero : atLevel x v = 0 := by simpa [rank,he] using hv
      have hs := seen x v
      rw [hzero,front] at hs
      have hmem := (mem_insert.mp hs).resolve_left he
      exact (show G.Adj x v by simpa using hmem).symm
    · intro v
      apply (first v).trans
      exact card_le_card (by intro w hw; simpa using hw)
    · intro x v hv
      have hpos : atLevel x v ≠ 0 := by
        intro hz
        simp [rank,hz] at hv
        split at hv <;> omega
      apply (earlier x v).trans
      apply card_le_card
      intro w hw
      obtain ⟨hwZ,hwa⟩ := mem_inter.mp hw
      rw [show A x v = _ from ite_eq_right hpos] at hwa
      obtain ⟨hvw,hwf⟩ := mem_inter.mp hwa
      refine mem_filter.mpr ⟨hwZ, by simpa using hvw, ?_⟩
      have := early hwf
      unfold rank at hv ⊢
      split_ifs at hv ⊢ <;> omega

theorem Expands.supply (E : Expands G h) (hn : 2 ≤ Fintype.card V)
    (hh : 0 < h) (hr : h ≤ size V) (hsize : (d : ℝ) ≤ threshold (size V) h) :
    Nonempty (Supply G univ d ⌊width (size V) h⌋₊) := by
  obtain ⟨A,hA,build⟩ := E.frame hn hh hr
  refine build univ d ?_ ?_
  · intro v
    rw [univ_inter, G.card_neighborFinset_eq_degree]
    have hp := hh.trans_le hr
    have hth : threshold (size V) h ≤ h := by
      unfold threshold
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hr hh.le]
    exact Nat.cast_le (α := ℝ) |>.mp ((hsize.trans hth).trans (E.degree hn v))
  · intro x v
    rw [univ_inter]
    exact Nat.cast_le (α := ℝ) |>.mp (hsize.trans (hA x v))

end
end Growth
end PrefixSelection.Routing

end CyclePartitionProof

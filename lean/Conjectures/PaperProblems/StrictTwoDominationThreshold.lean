import Mathlib

/-!
# A sharp degree threshold for strict two-domination

This arose from the two versions of E. DeLaVina's Written on the Wall II,
Conjecture 389a. The theorem treats minimum degree. The full quartile
conjectures remain open here. Compare the upper bounds of C. Bujtás and S. Jaskó,
arXiv:1612.08301, in particular their strict estimate for minimum degree six.

The argument uses a maximum cut. If neither side can be improved, find
a minimal balanced pair by counting lost neighbours under deletion. A
shortest chain between two marked vertices then gives a simultaneous
exchange saving one vertex. A complete bipartite graph witnesses sharpness.
-/

open Finset
open scoped Classical

noncomputable section
namespace CrossDomination

variable {V : Type}

def near (r : V → V → Prop) (x : V) (D : Finset V) : Finset V := D.filter (r x)

@[simp] theorem mem_near {r : V → V → Prop} {x v : V} {D : Finset V} :
    v ∈ near r x D ↔ v ∈ D ∧ r x v := by simp [near]

def Dominates (r : V → V → Prop) (D : Finset V) : Prop :=
  ∀ x, x ∉ D → 2 ≤ (near r x D).card

def Rigid (r : V → V → Prop) (A B : Finset V) : Prop :=
  (∀ x ∈ A, 4 ≤ (near r x B).card) ∧
  (∀ x ∈ A, ∀ y ∈ A, x ≠ y → (near r x B).card = 4 → (near r y B).card = 4 →
    (∃ z ∈ B, r x z ∧ r y z) → r x y) ∧
  (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ((near r x B) ∩ (near r y B)).card ≤ 2)

def link (r : V → V → Prop) (A B : Finset V) (x y : V) : Prop :=
  x ∈ A ∧ y ∈ A ∧ ∃ z ∈ B, r x z ∧ r y z

namespace Cut

variable {r : V → V → Prop} {A B : Finset V}

theorem split_near (hd : Disjoint A B) (x : V) :
    (near r x (A ∪ B)).card = (near r x A).card + (near r x B).card := by
  have hs : Disjoint (near r x A) (near r x B) :=
    hd.mono (filter_subset _ _) (filter_subset _ _)
  rw [← card_union_of_disjoint hs]
  simp only [near, filter_union]

def score (r : V → V → Prop) (A B : Finset V) : ℕ :=
  ∑ x ∈ A, (near r x B).card

theorem score_sym (sym : ∀ x y, r x y → r y x) (A B : Finset V) :
    score r A B = score r B A := by
  simp only [score, near, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp only [show r x y ↔ r y x from ⟨sym x y, sym y x⟩]

variable [Fintype V]

/-- Flipping one vertex in a maximum cut cannot increase its crossing degree. -/
theorem three (sym : ∀ x y, r x y → r y x) (irr : ∀ x, ¬ r x x)
    (deg : ∀ x, 5 ≤ (near r x univ).card)
    (best : ∀ S, score r S Sᶜ ≤ score r A Aᶜ) (x : V) (hx : x ∈ A) :
    3 ≤ (near r x Aᶜ).card := by
  have noLoop : near r x (A.erase x) = near r x A := by
    ext w
    rw [mem_near, mem_near, mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h =>
      ⟨⟨fun e => irr x (e ▸ h.2), h.1⟩, h.2⟩⟩
  have old : score r A Aᶜ = (near r x Aᶜ).card + score r (A.erase x) Aᶜ :=
    (add_sum_erase A (fun y => (near r y Aᶜ).card) hx).symm
  have moved : score r (insert x Aᶜ) (A.erase x) =
      (near r x (A.erase x)).card + score r Aᶜ (A.erase x) := by
    unfold score
    rw [sum_insert (show x ∉ Aᶜ by simp [hx])]
  have cmp := best (A.erase x)
  rw [compl_erase, score_sym sym (A.erase x), moved, noLoop,
    score_sym sym Aᶜ (A.erase x), old] at cmp
  have total := deg x
  rw [← union_compl A, split_near disjoint_compl_right] at total
  omega

/-- Both sides of this balanced cut have minimum size among two-dominating sets. -/
structure Half (r : V → V → Prop) (A B : Finset V) : Prop where
  sym : ∀ x y, r x y → r y x
  irr : ∀ x, ¬ r x x
  deg : ∀ x, 5 ≤ (near r x univ).card
  sep : Disjoint A B
  cover : A ∪ B = univ
  tie : A.card = B.card
  least : ∀ D, Dominates r D → A.card ≤ D.card
  across : ∀ x ∈ A, 3 ≤ (near r x B).card
  back : ∀ x ∈ B, 3 ≤ (near r x A).card

theorem Half.flip (p : Half r A B) : Half r B A :=
  ⟨p.sym, p.irr, p.deg, p.sep.symm, (union_comm _ _).trans p.cover, p.tie.symm,
    fun D hD => p.tie.symm.le.trans (p.least D hD), p.back, p.across⟩

theorem exists_half (r : V → V → Prop)
    (sym : ∀ x y, r x y → r y x) (irr : ∀ x, ¬ r x x)
    (deg : ∀ x, 5 ≤ (near r x univ).card)
    (bad : ∀ D, Dominates r D → Fintype.card V ≤ 2 * D.card) :
    ∃ A B, Half r A B := by
  obtain ⟨A, _, top⟩ := exists_max_image (univ : Finset (Finset V))
    (fun S => score r S Sᶜ) univ_nonempty
  have fwd : ∀ x ∈ A, 3 ≤ (near r x Aᶜ).card :=
    three sym irr deg (fun S => top S (mem_univ _))
  have rev : ∀ x ∈ Aᶜ, 3 ≤ (near r x A).card := by
    have best : ∀ S, score r S Sᶜ ≤ score r Aᶜ Aᶜᶜ := by
      rw [compl_compl, score_sym sym Aᶜ A]
      exact fun S => top S (mem_univ _)
    simpa only [compl_compl] using three sym irr deg best
  have da : Dominates r A := fun x hx => le_trans (by decide : 2 ≤ 3)
    (rev x (mem_compl.mpr hx))
  have db : Dominates r Aᶜ := fun x hx => le_trans (by decide : 2 ≤ 3)
    (fwd x (by simpa using hx))
  have total : A.card + Aᶜ.card = Fintype.card V := by
    rw [← card_union_of_disjoint disjoint_compl_right, union_compl, card_univ]
  have ha := bad A da
  have hb := bad Aᶜ db
  refine ⟨A, Aᶜ, sym, irr, deg, disjoint_compl_right, union_compl A, by omega,
    ?_, fwd, rev⟩
  intro D hD
  have := bad D hD
  omega

/-- Drop X from A and add Y. Each unselected vertex of B must retain two
neighbors in A, while a dropped vertex may also use the new selections. -/
theorem Half.exchange (p : Half r A B) {X Y : Finset V}
    (sub : X ⊆ A) (save : Y.card < X.card)
    (dropped : ∀ x ∈ X, 2 ≤ (near r x ((A \ X) ∪ Y)).card)
    (retained : ∀ z ∈ B, z ∉ Y → (near r z X).card + 2 ≤ (near r z A).card) :
    False := by
  have dom : Dominates r ((A \ X) ∪ Y) := by
    intro z hz
    by_cases ha : z ∈ A
    · apply dropped z
      by_contra h
      exact hz (mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨ha, h⟩)))
    have hb : z ∈ B := (mem_union.mp (p.cover.symm ▸ mem_univ z :
      z ∈ A ∪ B)).resolve_left ha
    have left := retained z hb (fun h => hz (mem_union.mpr (Or.inr h)))
    have cnt := split_near (r := r) (show Disjoint (A \ X) X from sdiff_disjoint) z
    rw [sdiff_union_of_subset sub] at cnt
    have inc : near r z (A \ X) ⊆ near r z ((A \ X) ∪ Y) :=
      filter_subset_filter _ subset_union_left
    exact le_trans (by omega) (card_le_card inc)
  have lower := (p.least _ dom).trans (card_union_le _ _)
  have count := card_sdiff_add_card_eq_card sub
  omega

/-- Step 1. A vertex with two neighbors on its own side could be omitted. -/
theorem Half.internal (p : Half r A B) (x : V) (hx : x ∈ A) :
    (near r x A).card ≤ 1 := by
  by_contra! tooMany
  apply p.exchange (X := {x}) (Y := ∅) (by simpa using hx) (by simp)
  · intro u hu
    have ueq := mem_singleton.mp hu
    subst u
    apply le_trans tooMany
    apply card_le_card
    intro w hw
    obtain ⟨ha, e⟩ := mem_near.mp hw
    have ne : w ≠ x := fun eq => p.irr x (eq ▸ e)
    exact mem_near.mpr ⟨mem_union.mpr (Or.inl (mem_sdiff.mpr
      ⟨ha, by simpa using ne⟩)), e⟩
  · intro z hz _
    have loss : (near r z {x}).card ≤ 1 :=
      (card_le_card (filter_subset _ _)).trans (card_singleton x).le
    have := p.back z hz
    omega

theorem Half.total (p : Half r A B) (x : V) :
    5 ≤ (near r x A).card + (near r x B).card := by
  rw [← split_near p.sep, p.cover]
  exact p.deg x

theorem Half.four (p : Half r A B) (x : V) (hx : x ∈ A) :
    4 ≤ (near r x B).card := by
  have := p.total x
  have := p.internal x hx
  omega

/-- Step 2. Two vertices of crossing degree four sharing a neighbor must be
adjacent. Otherwise they could trade places with that common neighbor. -/
theorem Half.mates (p : Half r A B) (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ A)
    (ne : x ≠ y) (cx : (near r x B).card = 4) (cy : (near r y B).card = 4)
    (common : ∃ z ∈ B, r x z ∧ r y z) : r x y := by
  obtain ⟨z, hz, ex, ey⟩ := common
  by_contra hxy
  have size : ({x, y} : Finset V).card = 2 := card_pair_eq_two_iff.mpr ne
  have sub : ({x, y} : Finset V) ⊆ A := by
    intro w hw
    rcases mem_insert.mp hw with h | h
    · exact h.symm ▸ hx
    · exact (mem_singleton.mp h).symm ▸ hy
  apply p.exchange (Y := {z}) sub (by simp [size])
  · intro u hu
    have hu' : (near r u B).card = 4 ∧ r u z ∧ ¬ r u x ∧ ¬ r u y := by
      rcases mem_insert.mp hu with h | h
      · subst u
        exact ⟨cx, ex, p.irr x, hxy⟩
      · have eq := mem_singleton.mp h
        subst u
        exact ⟨cy, ey, fun e => hxy (p.sym _ _ e), p.irr y⟩
    obtain ⟨cu, ez, nx, ny⟩ := hu'
    have := p.total u
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (near r u A).card by omega)
    obtain ⟨wa, ew⟩ := mem_near.mp hw
    have wx : w ≠ x := fun eq => nx (eq ▸ ew)
    have wy : w ≠ y := fun eq => ny (eq ▸ ew)
    have wz : w ≠ z := fun eq => disjoint_left.mp p.sep wa (eq.symm ▸ hz)
    have survives : w ∈ A \ {x, y} := mem_sdiff.mpr ⟨wa, by simp [wx, wy]⟩
    exact one_lt_card.mpr ⟨w, mem_near.mpr ⟨mem_union.mpr (Or.inl survives), ew⟩,
      z, mem_near.mpr ⟨mem_union.mpr (Or.inr (mem_singleton_self z)), ez⟩, wz⟩
  · intro w hw _
    have loss : (near r w {x, y}).card ≤ 2 :=
      (card_le_card (filter_subset _ _)).trans size.le
    have := p.flip.four w hw
    omega

/-- Among the common neighbors of a nonempty set across the cut, at most
two have crossing degree four. Each must be a mate of any other one. -/
theorem Half.few (p : Half r A B) {X : Finset V} (sub : X ⊆ B) (pos : X.Nonempty)
    {Z : Finset V} (good : ∀ w ∈ Z, w ∈ A ∧ (near r w B).card = 4 ∧
      ∀ u ∈ X, r w u) : Z.card ≤ 2 := by
  obtain ⟨u, hu⟩ := pos
  rcases Z.eq_empty_or_nonempty with empty | ⟨w, hw⟩
  · simp [empty]
  obtain ⟨wa, cw, ew⟩ := good w hw
  have inc : Z ⊆ insert w (near r w A) := by
    intro v hv
    by_cases eq : v = w
    · exact mem_insert.mpr (Or.inl eq)
    obtain ⟨va, cv, ev⟩ := good v hv
    exact mem_insert.mpr (Or.inr (mem_near.mpr ⟨va, p.mates w wa v va (Ne.symm eq)
      cw cv ⟨u, sub hu, ew u hu, ev u hu⟩⟩))
  have bound := (card_le_card inc).trans (card_insert_le _ _)
  have := p.internal w wa
  omega

/-- Step 3. If x and y shared three neighbors X, drop X from B. Add two
common neighbors of X, including all those of crossing degree four. -/
theorem Half.codegree (p : Half r A B) (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ A)
    (ne : x ≠ y) : ((near r x B) ∩ (near r y B)).card ≤ 2 := by
  by_contra! many
  obtain ⟨X, hX, size⟩ := exists_subset_card_eq
    (show 3 ≤ ((near r x B) ∩ (near r y B)).card from many)
  have xb : X ⊆ B := fun _ hu => (mem_near.mp (mem_inter.mp (hX hu)).1).1
  let Z := A.filter fun w => ∀ u ∈ X, r w u
  let W := Z.filter fun w => (near r w B).card = 4
  have room : 2 ≤ Z.card := by
    apply one_lt_card.mpr
    refine ⟨x, mem_filter.mpr ⟨hx, ?_⟩, y, mem_filter.mpr ⟨hy, ?_⟩, ne⟩
    · exact fun u hu => (mem_near.mp (mem_inter.mp (hX hu)).1).2
    · exact fun u hu => (mem_near.mp (mem_inter.mp (hX hu)).2).2
  have few : W.card ≤ 2 := by
    apply p.few xb (card_pos.mp (by omega))
    intro w hw
    obtain ⟨wZ, cw⟩ := mem_filter.mp hw
    obtain ⟨wa, ew⟩ := mem_filter.mp wZ
    exact ⟨wa, cw, ew⟩
  obtain ⟨Y, must, allY, cnt⟩ := exists_subsuperset_card_eq
    (show W ⊆ Z from filter_subset _ _) few room
  apply p.flip.exchange (Y := Y) xb (by omega)
  · intro u hu
    have inc : Y ⊆ near r u ((B \ X) ∪ Y) := by
      intro w hw
      have ew := (mem_filter.mp (allY hw)).2 u hu
      exact mem_near.mpr ⟨mem_union.mpr (Or.inr hw), p.sym w u ew⟩
    exact cnt.ge.trans (card_le_card inc)
  · intro w hw notY
    have loss : near r w X ⊆ X := filter_subset _ _
    have bound := card_le_card loss
    have cw := p.four w hw
    by_contra! large
    have eq := eq_of_subset_of_card_le loss (by omega)
    have ew : ∀ u ∈ X, r w u := fun u hu =>
      (mem_near.mp (eq.symm ▸ hu : u ∈ near r w X)).2
    exact notY (must (mem_filter.mpr ⟨mem_filter.mpr ⟨hw, ew⟩, by omega⟩))

theorem Half.rigid (p : Half r A B) : Rigid r A B :=
  ⟨p.four, p.mates, p.codegree⟩

end Cut

theorem rigid_cut [Fintype V] [Nonempty V] (r : V → V → Prop)
    (sym : ∀ x y, r x y → r y x) (irr : ∀ x, ¬ r x x)
    (deg : ∀ x, 5 ≤ (near r x univ).card)
    (bad : ∀ D, Dominates r D → Fintype.card V ≤ 2 * D.card) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = univ ∧ A.card = B.card ∧
      Rigid r A B ∧ Rigid r B A := by
  obtain ⟨A, B, p⟩ := Cut.exists_half r sym irr deg bad
  exact ⟨A, B, p.sep, p.cover, p.tie, p.rigid, p.flip.rigid⟩

namespace Ear

/-- Record both length and support, so deleting a suffix never needs reindexing. -/
inductive Route (r : V → V → Prop) (A B : Finset V) (s : V) :
    V → ℕ → Finset V → Prop
  | start : Route r A B s s 0 {s}
  | step {y t : V} {n : ℕ} {P : Finset V} :
      Route r A B s y n P → link r A B y t →
      Route r A B s t (n + 1) (insert t P)

variable {r : V → V → Prop} {A B P D : Finset V} {s y t : V} {n : ℕ} {L : V → Prop}

def Shortest (r : V → V → Prop) (A B : Finset V) (s t : V) (n : ℕ) : Prop :=
  ∀ m Q, Route r A B s t m Q → n ≤ m

theorem shortest_route (h : Relation.ReflTransGen (link r A B) s t) :
    ∃ n P, Route r A B s t n P ∧ Shortest r A B s t n := by
  have ex : ∃ n P, Route r A B s t n P := by
    induction h with
    | refl => exact ⟨0, {s}, .start⟩
    | tail _ e ih =>
      obtain ⟨m, Q, q⟩ := ih
      exact ⟨_, _, q.step e⟩
  obtain ⟨P, p⟩ := Nat.find_spec ex
  exact ⟨_, P, p, fun m Q q => Nat.find_min' ex (show ∃ U, Route r A B s t m U from ⟨Q, q⟩)⟩

theorem earlier (p : Route r A B s y n P) {u : V} (hu : u ∈ P) :
    u = y ∨ ∃ m < n, ∃ Q, Route r A B s u m Q := by
  induction p with
  | start => exact Or.inl (mem_singleton.mp hu)
  | @step y t n P p _ ih =>
    rcases mem_insert.mp hu with h | h
    · exact Or.inl h
    right
    rcases ih h with he | ⟨k, hk, Q, q⟩
    · subst u
      exact ⟨n, Nat.lt_succ_self n, P, p⟩
    exact ⟨k, Nat.lt_succ_of_lt hk, Q, q⟩

/-- A shortest route can only link its new endpoint to its old endpoint. -/
theorem no_shortcut (p : Route r A B s y n P) (e : link r A B y t)
    (best : Shortest r A B s t (n + 1)) :
    Shortest r A B s y n ∧ t ∉ P ∧ ∀ u ∈ P, link r A B u t → u = y := by
  refine ⟨fun m Q q => Nat.le_of_succ_le_succ (best _ _ (q.step e)), ?_, ?_⟩
  · intro ht
    rcases earlier p ht with he | ⟨m, hm, Q, q⟩
    · subst t
      exact (Nat.lt_succ_self n).not_ge (best n P p)
    exact (Nat.lt_succ_of_lt hm).not_ge (best m Q q)
  · intro u hu f
    rcases earlier p hu with he | ⟨m, hm, Q, q⟩
    · exact he
    exact ((Nat.succ_lt_succ hm).not_ge (best _ _ (q.step f))).elim

theorem prefer (e : link r A B y t) (L : V → Prop) :
    ∃ w ∈ B, r y w ∧ r t w ∧ (∀ z ∈ B, r y z → r t z → L z → L w) := by
  by_cases h : ∃ z ∈ B, r y z ∧ r t z ∧ L z
  · obtain ⟨w, hw, hy, ht, hl⟩ := h
    exact ⟨w, hw, hy, ht, fun _ _ _ _ _ => hl⟩
  obtain ⟨w, hw, hy, ht⟩ := e.2.2
  exact ⟨w, hw, hy, ht, fun z hz a b c => (h ⟨z, hz, a, b, c⟩).elim⟩

/-- The endpoint exceptions also accommodate the route of length zero. -/
structure Picks (r : V → V → Prop) (A B : Finset V) (L : V → Prop)
    (s y : V) (P D : Finset V) : Prop where
  sub : P ⊆ A
  last : y ∈ P
  chosen : D ⊆ B
  size : P.card = D.card + 1
  prior : ∀ w ∈ D, ∃ u ∈ P, u ≠ y ∧ r u w
  cover : ∀ u ∈ P, ((u ≠ s ∨ u ≠ y) → 1 ≤ (near r u D).card) ∧
    (u ≠ s → u ≠ y → 2 ≤ (near r u D).card)
  control : ∀ z ∈ B, (near r z P).card ≤ 2 ∧
    (L z → 2 ≤ (near r z P).card → ∃ w ∈ D, L w ∧ ∃ u ∈ P, r z u ∧ r w u)

theorem extend (sym : ∀ x y, r x y → r y x) (d : Picks r A B L s y P D)
    (e : link r A B y t) (out : t ∉ P)
    (unique : ∀ u ∈ P, link r A B u t → u = y) :
    ∃ F, Picks r A B L s t (insert t P) F := by
  obtain ⟨w, wb, yw, tw, pref⟩ := prefer e L
  have only_y (z : V) (zb : z ∈ B) (tz : r t z) (u : V) (hu : u ∈ P)
      (uz : r u z) : u = y := unique u hu ⟨d.sub hu, e.2.1, z, zb, uz, tz⟩
  have fresh : w ∉ D := by
    intro hw
    obtain ⟨u, hu, hne, h⟩ := d.prior w hw
    exact hne (only_y w wb tw u hu h)
  refine ⟨insert w D, insert_subset e.2.1 d.sub, mem_insert_self _ _,
    insert_subset wb d.chosen, ?_, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem out, card_insert_of_notMem fresh, d.size]
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact ⟨y, mem_insert_of_mem d.last, fun h => out (h ▸ d.last), yw⟩
    obtain ⟨u, hu, _, h⟩ := d.prior a ha
    exact ⟨u, mem_insert_of_mem hu, fun e' => out (e' ▸ hu), h⟩
  · intro u hu
    have hit (a : V) (h : r a w) : 1 ≤ (near r a (insert w D)).card :=
      one_le_card.mpr ⟨w, mem_near.mpr ⟨mem_insert_self _ _, h⟩⟩
    rcases mem_insert.mp hu with rfl | hu
    · exact ⟨fun _ => hit _ tw, fun _ h => (h rfl).elim⟩
    by_cases eq : u = y
    · subst u
      refine ⟨fun _ => hit _ yw, fun h _ => ?_⟩
      have add : near r y (insert w D) = insert w (near r y D) := by
        simp [near, filter_insert, yw]
      rw [add, card_insert_of_notMem (by simp [fresh])]
      exact Nat.succ_le_succ ((d.cover y hu).1 (.inl h))
    have grow : (near r u D).card ≤ (near r u (insert w D)).card :=
      card_le_card (filter_subset_filter _ (subset_insert w D))
    exact ⟨fun _ => ((d.cover u hu).1 (.inr eq)).trans grow,
      fun h _ => ((d.cover u hu).2 h eq).trans grow⟩
  · intro z zb
    by_cases zt : r z t
    · have sub : near r z (insert t P) ⊆ {t, y} := by
        intro u hu
        obtain ⟨hu, zu⟩ := mem_near.mp hu
        rcases mem_insert.mp hu with h | h
        · exact mem_insert.mpr (.inl h)
        exact mem_insert.mpr (.inr (mem_singleton.mpr
          (only_y z zb (sym z t zt) u h (sym z u zu))))
      refine ⟨(card_le_card sub).trans card_le_two, fun l h => ?_⟩
      have eq := eq_of_subset_of_card_le sub (card_le_two.trans h)
      have zy : r z y := (mem_near.mp (show y ∈ near r z (insert t P) by rw [eq]; simp)).2
      exact ⟨w, mem_insert_self _ _, pref z zb (sym z y zy) (sym z t zt) l,
        t, mem_insert_self _ _, zt, sym t w tw⟩
    have unchanged : near r z (insert t P) = near r z P := by simp [near, filter_insert, zt]
    rw [unchanged]
    refine ⟨(d.control z zb).1, fun l h => ?_⟩
    obtain ⟨a, ha, la, u, hu, zu, au⟩ := (d.control z zb).2 l h
    exact ⟨a, mem_insert_of_mem ha, la, u, mem_insert_of_mem hu, zu, au⟩

theorem build (sym : ∀ x y, r x y → r y x) (hs : s ∈ A) (L : V → Prop)
    (p : Route r A B s y n P) (best : Shortest r A B s y n) :
    ∃ D, Picks r A B L s y P D := by
  induction p with
  | start =>
    refine ⟨∅, singleton_subset_iff.mpr hs, mem_singleton_self _, empty_subset _,
      by simp, by simp, ?_, ?_⟩
    · simp
    · intro z _
      have b : (near r z {s}).card ≤ 1 :=
        (card_le_card (filter_subset _ _)).trans (by simp)
      exact ⟨b.trans (by decide), fun _ h => (by omega)⟩
  | step p e ih =>
    obtain ⟨pre, out, unique⟩ := no_shortcut p e best
    obtain ⟨D, d⟩ := ih pre
    exact extend sym d e out unique

end Ear

theorem connector (r : V → V → Prop) (sym : ∀ x y, r x y → r y x)
    (A B M : Finset V) (hm : M ⊆ A) (L : V → Prop)
    (conn : ∃ x ∈ M, ∃ y ∈ M, x ≠ y ∧ Relation.ReflTransGen (link r A B) x y) :
    ∃ P ⊆ A, ∃ D ⊆ B, P.card = D.card + 1 ∧
      (∀ x ∈ P, 2 ≤ (near r x D).card ∨ (x ∈ M ∧ 1 ≤ (near r x D).card)) ∧
      (∀ z ∈ B, (near r z P).card ≤ 2 ∧
        (L z → 2 ≤ (near r z P).card →
          ∃ w ∈ D, L w ∧ ∃ x ∈ P, r z x ∧ r w x)) := by
  obtain ⟨s, hs, t, ht, ne, h⟩ := conn
  obtain ⟨n, P, p, best⟩ := Ear.shortest_route h
  obtain ⟨D, d⟩ := Ear.build sym (hm hs) L p best
  refine ⟨P, d.sub, D, d.chosen, d.size, ?_, d.control⟩
  intro u hu
  obtain ⟨one, two⟩ := d.cover u hu
  by_cases a : u = s
  · subst u
    exact Or.inr ⟨hs, one (.inr ne)⟩
  by_cases b : u = t
  · exact Or.inr ⟨b.symm ▸ ht, one (.inl a)⟩
  exact Or.inl (two a b)

namespace Core

variable {r : V → V → Prop} {A B a b : Finset V}

theorem near_sum (sym : ∀ x y, r x y → r y x) (S T : Finset V) :
    ∑ x ∈ S, (near r x T).card = ∑ y ∈ T, (near r y S).card := by
  simp only [near, Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ =>
    by simp only [show r x y ↔ r y x from ⟨sym x y, sym y x⟩]

theorem near_mono (x : V) (h : a ⊆ A) : near r x a ⊆ near r x A :=
  filter_subset_filter _ h

theorem near_sub (x : V) (h : a ⊆ A) :
    (near r x (A \ a)).card + (near r x a).card = (near r x A).card := by
  have h' : near r x (A \ a) = near r x A \ near r x a := by
    ext w
    simp only [mem_near, mem_sdiff]
    tauto
  rw [h', card_sdiff_add_card_eq_card (near_mono x h)]

def targets (r : V → V → Prop) (X b : Finset V) : Finset V :=
  b.filter fun y => 2 ≤ (near r y X).card

@[simp] theorem mem_targets {X : Finset V} {y : V} :
    y ∈ targets r X b ↔ y ∈ b ∧ 2 ≤ (near r y X).card := by simp [targets]

def seeds (r : V → V → Prop) (a b : Finset V) : Finset (Finset V) :=
  a.powerset.filter fun X => X.Nonempty ∧ X.card ≤ (targets r X b).card

@[simp] theorem mem_seeds {X : Finset V} :
    X ∈ seeds r a b ↔ X ⊆ a ∧ X.Nonempty ∧ X.card ≤ (targets r X b).card := by
  simp [seeds]

structure Small (r : V → V → Prop) (a b X : Finset V) : Prop where
  sub : X ⊆ a
  pos : X.Nonempty
  large : X.card ≤ (targets r X b).card
  least : ∀ W ∈ seeds r a b, X.card ≤ W.card

/-- Erasing a seed vertex costs at least two active targets, and an additional
target for each unit of excess. -/
theorem erase_loss {X : Finset V} (s : Small r a b X)
    (sym : ∀ x y, r x y → r y x) (x : V) (hx : x ∈ X) :
    (targets r X b).card + 2 ≤ X.card +
      (near r x ((targets r X b).filter fun y => (near r y X).card = 2)).card := by
  have x2 : 2 ≤ X.card := by
    obtain ⟨y, hy⟩ := card_pos.mp (lt_of_lt_of_le (card_pos.mpr s.pos) s.large)
    exact (mem_targets.mp hy).2.trans (card_le_card (filter_subset _ _))
  have er : (X.erase x).card + 1 = X.card := card_erase_add_one hx
  have low : (targets r (X.erase x) b).card < (X.erase x).card := by
    by_contra! h
    have hh := s.least (X.erase x) (mem_seeds.mpr
      ⟨(erase_subset _ _).trans s.sub, card_pos.mp (by omega), h⟩)
    omega
  have sub : targets r X b ⊆ targets r (X.erase x) b ∪
      near r x ((targets r X b).filter fun y => (near r y X).card = 2) := by
    intro y hy
    apply mem_union.mpr
    rcases mem_targets.mp hy with ⟨yb, y2⟩
    have eq : near r y (X.erase x) = (near r y X).erase x := by
      ext z
      simp [and_assoc]
    by_cases e : r y x
    · have e' := card_erase_add_one (mem_near.mpr (show x ∈ X ∧ r y x from ⟨hx, e⟩))
      by_cases f : (near r y X).card = 2
      · exact Or.inr (mem_near.mpr ⟨mem_filter.mpr ⟨hy, f⟩, sym y x e⟩)
      exact Or.inl (mem_targets.mpr ⟨yb, by rw [eq]; omega⟩)
    · exact Or.inl (mem_targets.mpr ⟨yb, by
        rw [eq, erase_eq_of_notMem (by simp [e])]
        exact y2⟩)
  have bnd := (card_le_card sub).trans (card_union_le _ _)
  omega

theorem seed_size {X : Finset V} (s : Small r a b X)
    (sym : ∀ x y, r x y → r y x) (h : Rigid r A B) (ia : a ⊆ A) (ib : b ⊆ B) :
    (targets r X b).card = X.card := by
  let Y := targets r X b
  let Z := Y.filter fun y => (near r y X).card = 2
  have x2 : 2 ≤ X.card := by
    obtain ⟨y, hy⟩ := card_pos.mp (lt_of_lt_of_le (card_pos.mpr s.pos) s.large)
    exact (mem_targets.mp hy).2.trans (card_le_card (filter_subset _ _))
  apply Nat.le_antisymm _ s.large
  by_cases h2 : X.card = 2
  · obtain ⟨u, hu, v, hv, uv⟩ := one_lt_card.mp x2
    have inc : Y ⊆ near r u B ∩ near r v B := by
      intro y hy
      obtain ⟨yb, d⟩ := mem_targets.mp hy
      have eq := eq_of_subset_of_card_le (show near r y X ⊆ X from filter_subset _ _)
        (h2.le.trans d)
      rw [mem_inter, mem_near, mem_near]
      exact ⟨⟨ib yb, sym _ _ (mem_near.mp (eq.symm ▸ hu : u ∈ near r y X)).2⟩,
        ib yb, sym _ _ (mem_near.mp (eq.symm ▸ hv : v ∈ near r y X)).2⟩
    exact (card_le_card inc).trans ((h.2.2 u (ia (s.sub hu)) v (ia (s.sub hv)) uv).trans h2.ge)
  have bound : X.card * (Y.card + 2) ≤ X.card * X.card + Y.card * 2 := by
    have le : ∑ _ ∈ X, (Y.card + 2) ≤ ∑ x ∈ X, (X.card + (near r x Z).card) :=
      sum_le_sum (fun x hx => erase_loss s sym x hx)
    have count : ∑ x ∈ X, (near r x Z).card = Z.card * 2 := by
      rw [near_sum sym]
      simpa only [sum_const, smul_eq_mul] using
        sum_congr (s₁ := Z) (s₂ := Z) rfl (f := fun y => (near r y X).card)
          (g := fun _ => 2) (fun y hy => (mem_filter.mp hy).2)
    conv_rhs at le => rw [sum_add_distrib, count]
    simp only [sum_const, smul_eq_mul] at le
    exact le.trans (Nat.add_le_add_left (Nat.mul_le_mul_right 2
      (card_le_card (show Z ⊆ Y from filter_subset _ _))) _)
  change Y.card ≤ X.card
  by_contra! ha
  have : 0 < (X.card - 2 : ℤ) * ((Y.card : ℤ) - X.card) :=
    mul_pos (by omega) (by omega)
  have bound' : (X.card : ℤ) * (Y.card + 2) ≤ (X.card : ℤ) * X.card + (Y.card : ℤ) * 2 := by
    exact_mod_cast bound
  linarith

structure RingSide (r : V → V → Prop) (a X Y : Finset V) : Prop where
  sub : X ⊆ a
  two : 2 ≤ X.card
  inside : ∀ v ∈ X, (near r v Y).card = 2
  outside : ∀ v ∈ a \ X, (near r v Y).card ≤ 1

theorem seed_reverse {X : Finset V} (s : Small r a b X)
    (sym : ∀ x y, r x y → r y x) (eq : (targets r X b).card = X.card) :
    X ⊆ targets r (targets r X b) a := by
  intro x hx
  refine mem_targets.mpr ⟨s.sub hx, ?_⟩
  have loss := erase_loss s sym x hx
  have le := card_le_card (near_mono (r := r) x
    (filter_subset (fun y => (near r y X).card = 2) (targets r X b)))
  omega

theorem seed_tight {X : Finset V} (s : Small r a b X)
    (sym : ∀ x y, r x y → r y x) (eq : (targets r X b).card = X.card)
    (cl : targets r (targets r X b) a = X) :
    RingSide r a X (targets r X b) := by
  let Y := targets r X b
  let Z := Y.filter fun y => (near r y X).card = 2
  have bnd (x) (hx : x ∈ X) : 2 ≤ (near r x Z).card := by
    have h := erase_loss s sym x hx
    rw [eq] at h
    exact Nat.le_of_add_le_add_left h
  have all : Z = Y := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    have e : ∑ y ∈ Z, (near r y X).card = Z.card * 2 := by
      simpa only [sum_const, smul_eq_mul] using
        sum_congr (s₁ := Z) (s₂ := Z) rfl (f := fun y => (near r y X).card)
          (g := fun _ => 2) (fun y hy => (mem_filter.mp hy).2)
    have le := sum_le_sum bnd
    rw [near_sum sym, e, sum_const, smul_eq_mul] at le
    change Y.card = _ at eq
    change Y.card ≤ Z.card
    omega
  have x2 : 2 ≤ X.card := by
    obtain ⟨y, hy⟩ := card_pos.mp (lt_of_lt_of_le (card_pos.mpr s.pos) s.large)
    exact (mem_targets.mp hy).2.trans (card_le_card (filter_subset _ _))
  refine ⟨s.sub, x2, ?_, ?_⟩
  · have total : (∑ x ∈ X, (near r x Y).card) = ∑ _ ∈ X, 2 := by
      rw [near_sum sym, sum_const, smul_eq_mul]
      have e : ∀ y ∈ Y, (near r y X).card = 2 :=
        fun y hy => (mem_filter.mp (show y ∈ Z by rw [all]; exact hy)).2
      have p := sum_congr (s₁ := Y) (s₂ := Y) rfl e
      rw [p, sum_const, smul_eq_mul, show Y.card = X.card from eq]
    simp_rw [all] at bnd
    exact fun x hx => ((sum_eq_sum_iff_of_le bnd).mp total.symm x hx).symm
  · intro v hv
    obtain ⟨hv, n⟩ := mem_sdiff.mp hv
    by_contra! hd
    exact n (cl ▸ mem_targets.mpr ⟨hv, hd⟩)

def RingPair (r : V → V → Prop) (a b : Finset V) :=
  ∃ X Y : Finset V, X.card = Y.card ∧ RingSide r a X Y ∧ RingSide r b Y X

theorem ring_of_min {X : Finset V}
    (s : Small r a b X) (s' : ∀ U ∈ seeds r b a, X.card ≤ U.card)
    (sym : ∀ x y, r x y → r y x)
    (ha : Rigid r A B) (hb : Rigid r B A) (ia : a ⊆ A) (ib : b ⊆ B) :
    RingPair r a b := by
  let Y := targets r X b
  have yx : Y.card = X.card := seed_size s sym ha ia ib
  have cl : X ⊆ targets r Y a := seed_reverse s sym yx
  have t : Small r b a Y := ⟨filter_subset _ _,
    card_pos.mp (by rw [yx]; exact card_pos.mpr s.pos),
    yx.le.trans (card_le_card cl), fun W hw => yx.le.trans (s' W hw)⟩
  have z : (targets r Y a).card = Y.card := seed_size t sym hb ib ia
  have e := (eq_of_subset_of_card_le cl (z.trans yx).le).symm
  refine ⟨X, Y, yx.symm, seed_tight s sym yx e, ?_⟩
  have u : targets r (targets r Y a) b = Y := by rw [e]
  have h := seed_tight t sym z u
  rw [e] at h
  exact h

theorem full_seed (na : a.Nonempty) (le : a.card ≤ b.card)
    (deg : ∀ x ∈ b, 2 ≤ (near r x a).card) : a ∈ seeds r a b :=
  mem_seeds.mpr ⟨Subset.rfl, na, le.trans (card_le_card
    fun x hx => mem_targets.mpr ⟨hx, deg x hx⟩)⟩

/-- A minimal balanced pair plays the role of a shortest induced cycle. -/
theorem find_ring (sym : ∀ x y, r x y → r y x)
    (ha : Rigid r A B) (hb : Rigid r B A) (ia : a ⊆ A) (ib : b ⊆ B)
    (na : a.Nonempty) (nb : b.Nonempty)
    (da : ∀ x ∈ a, 2 ≤ (near r x b).card) (db : ∀ x ∈ b, 2 ≤ (near r x a).card) :
    RingPair r a b := by
  have ne : (seeds r a b ∪ seeds r b a).Nonempty := by
    rcases le_total a.card b.card with h|h
    · exact ⟨a, mem_union_left _ (full_seed na h db)⟩
    · exact ⟨b, mem_union_right _ (full_seed nb h da)⟩
  obtain ⟨X, hX, hleast⟩ := exists_min_image _ Finset.card ne
  have l (W) (hw : W ∈ seeds r a b) := hleast W (mem_union_left _ hw)
  have l' (W) (hw : W ∈ seeds r b a) := hleast W (mem_union_right _ hw)
  rcases mem_union.mp hX with h|h
  · obtain ⟨h1,h2,h3⟩ := mem_seeds.mp h
    exact ring_of_min (X := X) ⟨h1,h2,h3,l⟩ l' sym ha hb ia ib
  · obtain ⟨h1,h2,h3⟩ := mem_seeds.mp h
    obtain ⟨U,W,e,f,g⟩ := ring_of_min (X := X) ⟨h1,h2,h3,l'⟩ l sym hb ha ib ia
    exact ⟨W,U,e.symm,g,f⟩

def spend (r : V → V → Prop) (S T : Finset V) := ∑ x ∈ S, (near r x T).card

theorem spend_sym (sym : ∀ x y, r x y → r y x) (S T : Finset V) :
    spend r S T = spend r T S := near_sum sym S T

theorem spend_mono (hs : a ⊆ A) (ht : b ⊆ B) : spend r a b ≤ spend r A B :=
  (sum_le_sum (s := a) fun x _ => card_le_card (near_mono (r := r) x ht)).trans
    (sum_le_sum_of_subset hs)

theorem near_le_spend {x : V} (hx : x ∈ a) (r : V → V → Prop) (b : Finset V) :
    (near r x b).card ≤ spend r a b := single_le_sum (f := fun x => (near r x b).card)
      (fun _ _ => Nat.zero_le _) hx

theorem spend_sub (r : V → V → Prop) (S : Finset V) (h : b ⊆ B) :
    spend r S (B \ b) + spend r S b = spend r S B := by
  unfold spend
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => near_sub _ h

theorem spend_split (sym : ∀ x y, r x y → r y x) (T : Finset V) (h : a ⊆ A) :
    spend r (A \ a) T + spend r a T = spend r A T := by
  rw [spend_sym sym, spend_sym sym a T, spend_sym sym A T, spend_sub r T h]

def boundary (r : V → V → Prop) (A B a b : Finset V) :=
  spend r a (B \ b) + spend r b (A \ a)

theorem boundary_swap (r : V → V → Prop) (A B a b : Finset V) :
    boundary r A B a b = boundary r B A b a := Nat.add_comm _ _

structure Block (r : V → V → Prop) (A B a b : Finset V) : Prop where
  ia : a ⊆ A
  ib : b ⊆ B
  pos : 0 < a.card + b.card
  few : boundary r A B a b ≤ 2
  proper : ∀ u ⊆ a, ∀ v ⊆ b, 0 < u.card + v.card →
    u.card + v.card < a.card + b.card → 3 ≤ boundary r A B u v

theorem Block.swap (p : Block r A B a b) : Block r B A b a := by
  refine ⟨p.ib, p.ia, by rw [add_comm]; exact p.pos, ?_, ?_⟩
  · rw [boundary_swap]; exact p.few
  intro u hu v hv hpos hlt
  rw [boundary_swap]
  exact p.proper v hv u hu (by omega) (by omega)

theorem find_block (h : 0 < A.card + B.card) (r : V → V → Prop) :
    ∃ a b, Block r A B a b := by
  let all := (A.powerset ×ˢ B.powerset).filter fun p =>
    0 < p.1.card + p.2.card ∧ boundary r A B p.1 p.2 ≤ 2
  have ne : all.Nonempty := ⟨(A,B), by
    simp [all, boundary, spend, near]
    simpa using h⟩
  obtain ⟨⟨a,b⟩, hmem, hn⟩ := exists_min_image all (fun p => p.1.card + p.2.card) ne
  simp only [all, mem_filter, mem_product, mem_powerset] at hmem
  obtain ⟨⟨ia,ib⟩,p,few⟩ := hmem
  refine ⟨a,b,ia,ib,p,few,?_⟩
  intro u hu v hv uv less
  by_contra! low
  exact (Nat.not_le.mpr less) (hn (u,v) (mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_powerset.mpr (hu.trans ia), mem_powerset.mpr (hv.trans ib)⟩, uv, by dsimp; omega⟩))

theorem Block.deg (p : Block r A B a b) (h : Rigid r A B) (x) (hx : x ∈ a) :
    2 ≤ (near r x b).card := by
  have high := h.1 x (p.ia hx)
  have eq := near_sub (r := r) x p.ib
  have bound := near_le_spend hx r (B \ b)
  have f := p.few
  unfold boundary at f
  omega

theorem Block.left (p : Block r A B a b) (h : Rigid r B A) : a.Nonempty := by
  by_contra em
  have he := not_nonempty_iff_eq_empty.mp em
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < b.card by simpa [he] using p.pos)
  have bad := p.swap.deg h y hy
  simp [he, near] at bad

/-- Marks are vertices that touch a fixed part of the ring. -/
def marks (r : V → V → Prop) (U Y : Finset V) :=
  U.filter fun x => (near r x Y).Nonempty

theorem marks_sub (r : V → V → Prop) (U Y : Finset V) : marks r U Y ⊆ U :=
  filter_subset _ _

def Joined (r : V → V → Prop) (U W M : Finset V) : Prop :=
  ∃ x ∈ M, ∃ y ∈ M, x ≠ y ∧ Relation.ReflTransGen (link r U W) x y

def part (r : V → V → Prop) (U W : Finset V) (x : V) :=
  U.filter fun y => Relation.ReflTransGen (link r U W) x y

def other (r : V → V → Prop) (U W : Finset V) (x : V) :=
  W.filter fun v => ∃ y ∈ part r U W x, r v y

variable {U W X Y M : Finset V} {x y u v : V}

theorem back (h : Relation.ReflTransGen (link r U W) x y) :
    Relation.ReflTransGen (link r U W) y x := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨i,j,z,k,h1,h2⟩ := e
    exact .head ⟨j,i,z,k,h2,h1⟩ ih

theorem invert (sym : ∀ x y, r x y → r y x)
    (h : Relation.ReflTransGen (link r U W) x y)
    (hx : x ∈ U) (hu : u ∈ W) (hv : v ∈ W) (e : r u x) (f : r v y) :
    Relation.ReflTransGen (link r W U) u v := by
  induction h generalizing v with
  | refl => exact .single ⟨hu,hv,x,hx,e,f⟩
  | tail _ d ih =>
    obtain ⟨_,hy,z,hz,g,i⟩ := d
    exact .tail (ih hz (sym _ _ g)) ⟨hz,hv,_,hy,sym _ _ i,f⟩

theorem same_part (hu : u ∈ part r U W x) (hv : v ∈ part r U W x) :
    Relation.ReflTransGen (link r U W) u v :=
  (back (mem_filter.mp hu).2).trans (mem_filter.mp hv).2

theorem same_other (sym : ∀ x y, r x y → r y x)
    (hu : u ∈ other r U W x) (hv : v ∈ other r U W x) :
    Relation.ReflTransGen (link r W U) u v := by
  obtain ⟨uW, i,hi,eu⟩ := mem_filter.mp hu
  obtain ⟨vW, j,hj,ev⟩ := mem_filter.mp hv
  exact invert sym (same_part hi hj) (mem_filter.mp hi).1 uW vW eu ev

theorem disj_part (no : ¬ Joined r U W M) (hx : x ∈ M) (hy : y ∈ M) (ne : x ≠ y) :
    Disjoint (part r U W x) (part r U W y) := by
  refine disjoint_left.mpr fun z hx' hy' => ?_
  exact no ⟨x,hx,y,hy,ne,(mem_filter.mp hx').2.trans (back (mem_filter.mp hy').2)⟩

theorem disj_other (sym : ∀ x y, r x y → r y x)
    (no : ¬ Joined r U W M) (hx : x ∈ M) (hy : y ∈ M) (ne : x ≠ y) :
    Disjoint (other r U W x) (other r U W y) := by
  refine disjoint_left.mpr fun z hx' hy' => ?_
  obtain ⟨hz,i,hi,ei⟩ := mem_filter.mp hx'
  obtain ⟨_,j,hj,ej⟩ := mem_filter.mp hy'
  have l : link r U W i j :=
    ⟨(mem_filter.mp hi).1,(mem_filter.mp hj).1,z,hz,sym _ _ ei,sym _ _ ej⟩
  exact no ⟨x,hx,y,hy,ne,((mem_filter.mp hi).2.tail l).trans (back (mem_filter.mp hj).2)⟩

theorem marks_count (S : Finset V) (one : ∀ x ∈ S, (near r x Y).card ≤ 1) :
    spend r S Y = (marks r S Y).card := by
  unfold spend marks
  rw [card_filter]
  refine sum_congr rfl fun x hx => ?_
  have o := one x hx
  split
  · rename_i h
    have := card_pos.mpr h
    omega
  · rename_i h
    rw [not_nonempty_iff_eq_empty.mp h, card_empty]

theorem one_charge (no : ¬ Joined r U W (marks r U Y)) (S : Finset V) (sub : S ⊆ U)
    (one : ∀ x ∈ U, (near r x Y).card ≤ 1)
    (connect : ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (link r U W) x y) :
    spend r S Y ≤ 1 := by
  rw [marks_count S (fun x hx => one x (sub hx))]
  refine card_le_one.mpr ?_
  intro x hx y hy
  obtain ⟨xS, xM⟩ := mem_filter.mp hx
  obtain ⟨yS, yM⟩ := mem_filter.mp hy
  exact of_not_not fun ne => no ⟨x,mem_filter.mpr ⟨sub xS,xM⟩,
    y,mem_filter.mpr ⟨sub yS,yM⟩,ne,connect x xS y yS⟩

theorem outgoing (S T : Finset V)
    (closed : ∀ x ∈ S, ∀ y ∈ b \ Y, r x y → y ∈ T) :
    spend r S (B \ T) ≤ spend r S (B \ b) + spend r S Y := by
  unfold spend
  rw [← sum_add_distrib]
  refine sum_le_sum fun x hx => (card_le_card ?_).trans
    (card_union_le (near r x (B \ b)) (near r x Y))
  intro y hy
  obtain ⟨h, e⟩ := mem_near.mp hy
  obtain ⟨yB, n⟩ := mem_sdiff.mp h
  by_cases hY : y ∈ Y
  · exact mem_union_right _ (mem_near.mpr ⟨hY,e⟩)
  exact mem_union_left _ (mem_near.mpr ⟨mem_sdiff.mpr
    ⟨yB,fun yy => n (closed x hx y (mem_sdiff.mpr ⟨yy,hY⟩) e)⟩,e⟩)

theorem component_cost (sym : ∀ x y, r x y → r y x)
    (j : Block r A B a b) (l : RingSide r a X Y) (m : RingSide r b Y X)
    (na : ¬ Joined r (a \ X) (b \ Y) (marks r (a \ X) Y))
    (nb : ¬ Joined r (b \ Y) (a \ X) (marks r (b \ Y) X))
    (hx : x ∈ a \ X) :
    1 ≤ spend r (part r (a \ X) (b \ Y) x) (B \ b) +
      spend r (other r (a \ X) (b \ Y) x) (A \ a) := by
  let S := part r (a \ X) (b \ Y) x
  let T := other r (a \ X) (b \ Y) x
  have sub : S ⊆ a \ X := filter_subset _ _
  have sub' : T ⊆ b \ Y := filter_subset _ _
  have hi : S ⊆ a := sub.trans sdiff_subset
  have hi' : T ⊆ b := sub'.trans sdiff_subset
  have xS : x ∈ S := mem_filter.mpr ⟨hx,.refl⟩
  have fin : S.card + T.card < a.card + b.card := by
    have hr := (card_le_card sub).trans_eq (card_sdiff_of_subset l.sub)
    have er := l.two
    have tr := card_le_card hi'
    have := card_le_card l.sub
    omega
  have lower := j.proper S hi T hi' (by
    have := card_pos.mpr ⟨x,xS⟩
    omega) fin
  have e₁ : spend r S Y ≤ 1 := one_charge na S sub l.outside
    (fun _ f _ g => same_part f g)
  have e₂ : spend r T X ≤ 1 := one_charge nb T sub' m.outside
    (fun _ f _ g => same_other sym f g)
  have p := outgoing (r:=r) (B:=B) (b:=b) (Y:=Y) S T
    (fun u hu v hv e => mem_filter.mpr ⟨hv,u,hu,sym _ _ e⟩)
  have q := outgoing (r:=r) (B:=A) (b:=a) (Y:=X) T S (by
    intro u hu v hv e
    obtain ⟨uw, y, hy, ye⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hv, (mem_filter.mp hy).2.tail
      ⟨sub hy, hv, u, uw, sym _ _ ye, sym _ _ e⟩⟩)
  unfold boundary at lower
  change 1 ≤ spend r S (B \ b) + spend r T (A \ a)
  omega

theorem union_budget {F : V → Finset V}
    (r : V → V → Prop) (T : Finset V) (small : ∀ i ∈ M, F i ⊆ a)
    (pair : ∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint (F i) (F j)) :
    ∑ i ∈ M, spend r (F i) T ≤ spend r a T := by
  have sub : M.biUnion F ⊆ a := by
    intro v hv
    obtain ⟨i, hi, hv⟩ := mem_biUnion.mp hv
    exact small i hi hv
  have dij : (M : Set V).PairwiseDisjoint F :=
    fun i hi j hj => pair i hi j hj
  have bd := spend_mono (r := r) sub (Subset.rfl : T ⊆ T)
  unfold spend at *
  rw [sum_biUnion dij] at bd
  exact bd

theorem no_join_bound (sym : ∀ x y, r x y → r y x)
    (j : Block r A B a b) (l : RingSide r a X Y) (m : RingSide r b Y X)
    (na : ¬ Joined r (a \ X) (b \ Y) (marks r (a \ X) Y))
    (nb : ¬ Joined r (b \ Y) (a \ X) (marks r (b \ Y) X)) :
    spend r (a \ X) Y ≤ 2 := by
  let M := marks r (a \ X) Y
  have low : ∑ _ ∈ M, 1 ≤ ∑ x ∈ M, (spend r (part r (a \ X) (b \ Y) x) (B \ b) +
        spend r (other r (a \ X) (b \ Y) x) (A \ a)) :=
    sum_le_sum fun _ hx => component_cost sym j l m na nb (marks_sub _ _ _ hx)
  have p := union_budget (M:=M) (F:=part r (a \ X) (b \ Y)) (a:=a)
    r (B \ b) (fun _ _ => (filter_subset _ _).trans sdiff_subset)
    (fun _ i _ k => disj_part na i k)
  have q := union_budget (M:=M) (F:=other r (a \ X) (b \ Y)) (a:=b)
    r (A \ a) (fun _ _ => (filter_subset _ _).trans sdiff_subset)
    (fun _ i _ k => disj_other sym na i k)
  rw [sum_const, smul_eq_mul, mul_one, sum_add_distrib] at low
  rw [marks_count _ l.outside]
  exact low.trans ((Nat.add_le_add p q).trans j.few)

theorem cost_if_few (sym : ∀ x y, r x y → r y x)
    (j : Block r A B a b) (h : Rigid r A B)
    (l : RingSide r a X Y) (m : RingSide r b Y X)
    (p : spend r (b \ Y) X ≤ 2) :
    2 ≤ spend r a (B \ b) := by
  have lower : X.card * 4 ≤ spend r X B := by
    simpa only [spend, sum_const, smul_eq_mul] using
      sum_le_sum (s:=X) (f := fun _ => 4) (g := fun x => (near r x B).card)
        (fun x hx => h.1 x (j.ia (l.sub hx)))
  have internal : spend r X Y = X.card * 2 := by
    simpa only [spend, sum_const, smul_eq_mul] using sum_congr (s₁:=X) (s₂:=X) rfl l.inside
  have part₁ := spend_sub r X m.sub
  have part₂ := spend_sub r X j.ib
  have hi := spend_mono (r:=r) l.sub (Subset.rfl : B \ b ⊆ B \ b)
  rw [spend_sym sym] at p
  have := l.two
  omega

theorem must_join (sym : ∀ x y, r x y → r y x)
    (j : Block r A B a b) (h : Rigid r A B) (g : Rigid r B A)
    (l : RingSide r a X Y) (m : RingSide r b Y X) :
    Joined r (a \ X) (b \ Y) (marks r (a \ X) Y) ∨
    Joined r (b \ Y) (a \ X) (marks r (b \ Y) X) := by
  by_contra! miss
  have p := cost_if_few sym j h l m (no_join_bound sym j.swap m l miss.2 miss.1)
  have q := cost_if_few sym j.swap g m l (no_join_bound sym j l m miss.1 miss.2)
  have f := j.few
  unfold boundary at f
  omega

theorem near_union {S T : Finset V} (x : V) (dj : Disjoint S T) :
    (near r x (S ∪ T)).card = (near r x S).card + (near r x T).card := by
  unfold near
  rw [filter_union, card_union_of_disjoint
    (dj.mono (filter_subset _ _) (filter_subset _ _))]

theorem hit_y {P D : Finset V} (l : RingSide r a X Y)
    (hd : D ⊆ b \ Y) (x : V) (hx : x ∈ X ∪ P)
    (cover : ∀ x ∈ P, 2 ≤ (near r x D).card ∨
      (x ∈ marks r (a \ X) Y ∧ 1 ≤ (near r x D).card)) :
    2 ≤ (near r x (Y ∪ D)).card := by
  have di : Disjoint Y D :=
    disjoint_left.mpr fun _ hy hv => (mem_sdiff.mp (hd hv)).2 hy
  rw [near_union x di]
  rcases mem_union.mp hx with xi|pi
  · rw [l.inside x xi]
    omega
  rcases cover x pi with h|⟨h,h'⟩
  · omega
  · have e : 0 < (near r x Y).card := card_pos.mpr (mem_filter.mp h).2
    omega

/-- Only a vertex of cross degree four can need a replacement neighbour.
The connector favours such vertices at each step. -/
theorem hit_out {P D : Finset V} (sym : ∀ x y, r x y → r y x)
    (j : Block r A B a b) (g : Rigid r B A)
    (l : RingSide r a X Y) (m : RingSide r b Y X)
    (hp : P ⊆ a \ X) (hd : D ⊆ b \ Y)
    (short : ∀ z ∈ b \ Y, (near r z P).card ≤ 2 ∧
      ((near r z A).card = 4 → 2 ≤ (near r z P).card →
        ∃ w ∈ D, (near r w A).card = 4 ∧ ∃ x ∈ P, r z x ∧ r w x))
    (z : V) (hz : z ∈ B) (hn : z ∉ Y ∪ D) :
    2 ≤ (near r z (A \ (X ∪ P))).card + (near r z (Y ∪ D)).card := by
  have su : X ∪ P ⊆ a := union_subset l.sub (hp.trans sdiff_subset)
  have de := near_sub (r:=r) z (su.trans j.ia)
  have ge := g.1 z hz
  by_cases bz : z ∈ b
  · have by' : z ∈ b \ Y := mem_sdiff.mpr ⟨bz, fun i => hn (mem_union_left _ i)⟩
    have c := m.outside z by'
    obtain ⟨f,k⟩ := short z by'
    have split := near_union (r:=r) (S:=X) (T:=P) z
      (disjoint_left.mpr fun _ ix ip => (mem_sdiff.mp (hp ip)).2 ix)
    by_cases t : (near r z A).card = 4 ∧ 2 ≤ (near r z P).card
    · obtain ⟨w, wd, wh, x, xp, zx, wx⟩ := k t.1 t.2
      have ne : z ≠ w := fun h => hn (mem_union_right _ (h ▸ wd))
      have h := g.2.1 z hz w (j.ib (mem_sdiff.mp (hd wd)).1) ne t.1 wh
        ⟨x, j.ia (mem_sdiff.mp (hp xp)).1, zx, wx⟩
      have v := card_pos.mpr (show (near r z (Y ∪ D)).Nonempty from
        ⟨w,mem_near.mpr ⟨mem_union_right _ wd,h⟩⟩)
      omega
    · omega
  · have t := near_le_spend (mem_sdiff.mpr (show z ∈ B ∧ z ∉ b from ⟨hz,bz⟩)) r a
    rw [spend_sym sym] at t
    have e := card_le_card (near_mono (r:=r) z su)
    have small := j.few
    unfold boundary at small
    omega

theorem exchange [Fintype V] (sym : ∀ x y, r x y → r y x)
    (sep : Disjoint A B) (all : A ∪ B = univ) (bal : A.card = B.card)
    (j : Block r A B a b) (g : Rigid r B A)
    (l : RingSide r a X Y) (m : RingSide r b Y X) (eq : X.card = Y.card)
    (linked : Joined r (a \ X) (b \ Y) (marks r (a \ X) Y)) :
    ∃ S, Dominates r S ∧ 2 * S.card < Fintype.card V := by
  obtain ⟨P,hp,D,hd,len,cover,short⟩ :=
    connector r sym _ _ _ (marks_sub _ _ _) (fun z => (near r z A).card = 4) linked
  have ip : X ∪ P ⊆ A := (union_subset l.sub (hp.trans sdiff_subset)).trans j.ia
  have id' : Y ∪ D ⊆ B := (union_subset m.sub (hd.trans sdiff_subset)).trans j.ib
  have di : Disjoint (A \ (X ∪ P)) (Y ∪ D) := sep.mono sdiff_subset id'
  refine ⟨A \ (X ∪ P) ∪ (Y ∪ D),?_,?_⟩
  · intro z hz
    rw [near_union z di]
    have zu : z ∈ A ∪ B := by rw [all]; exact mem_univ _
    rcases mem_union.mp zu with h|h
    · have inP : z ∈ X ∪ P := by
        by_contra hn
        exact hz (mem_union_left _ (mem_sdiff.mpr ⟨h, hn⟩))
      have c := hit_y l hd z inP cover
      omega
    · exact hit_out sym j g l m hp hd short z h (fun h => hz (mem_union_right _ h))
  · have tot := card_union_of_disjoint sep
    rw [all, card_univ] at tot
    have xa : Disjoint X P :=
      disjoint_left.mpr fun _ ix i => (mem_sdiff.mp (hp i)).2 ix
    have yb : Disjoint Y D :=
      disjoint_left.mpr fun _ iy i => (mem_sdiff.mp (hd i)).2 iy
    have le := card_le_card ip
    rw [card_union_of_disjoint xa] at le
    rw [card_union_of_disjoint di, card_sdiff_of_subset ip, card_union_of_disjoint xa,
      card_union_of_disjoint yb]
    omega

end Core

open CrossDomination.Core

/-- A two-dominating set strictly below half the order. -/
theorem strict_half [Fintype V] [Nonempty V] (r : V → V → Prop)
    (sym : ∀ x y, r x y → r y x) (irr : ∀ x, ¬ r x x)
    (deg : ∀ x, 5 ≤ (near r x univ).card) :
    ∃ S, Dominates r S ∧ 2 * S.card < Fintype.card V := by
  by_contra! bad
  obtain ⟨A,B,sep,all,bal,h,g⟩ := rigid_cut r sym irr deg bad
  have pos : 0 < A.card + B.card := by
    rw [← card_union_of_disjoint sep, all, card_univ]
    exact Fintype.card_pos
  obtain ⟨a,b,j⟩ := find_block pos r
  obtain ⟨X,Y,eq,l,m⟩ := find_ring sym h g j.ia j.ib
    (j.left g) (j.swap.left h) (j.deg h) (j.swap.deg g)
  rcases must_join sym j h g l m with v|v
  · obtain ⟨S,d,t⟩ := exchange sym sep all bal j g l m eq v
    exact t.not_ge (bad S d)
  · obtain ⟨S,d,t⟩ := exchange sym sep.symm ((union_comm _ _).trans all) bal.symm
      j.swap h m l eq.symm v
    exact t.not_ge (bad S d)

/-- Graph version, using the local decidability of adjacency in both places. -/
theorem graph_strict {W : Type} [Fintype W] [Nonempty W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (h : ∀ v, 5 ≤ G.degree v) :
    ∃ D : Finset W, 2 * D.card < Fintype.card W ∧
      ∀ v ∉ D, 2 ≤ (D.filter (G.Adj v)).card := by
  have eq (S : Finset W) (x : W) : near G.Adj x S = S.filter (G.Adj x) := by
    ext
    simp
  have deg (x) : 5 ≤ (near G.Adj x univ).card := by
    rw [eq, ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]
    exact h x
  obtain ⟨D,good,small⟩ :=
    strict_half G.Adj (fun _ _ a => G.symm.symm _ _ a) (fun x => G.loopless.irrefl x) deg
  exact ⟨D,small,fun x hx => by rw [← eq]; exact good x hx⟩

namespace Sharp

abbrev Vertex := Bool × Fin 4

def graph : SimpleGraph Vertex where
  Adj x y := x.1 ≠ y.1
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

instance graphDec : DecidableRel graph.Adj :=
  fun x y => inferInstanceAs (Decidable (x.1 ≠ y.1))

def wall (i : Bool) : Finset Vertex := univ.filter fun x => x.1 = i

theorem wall_four (i : Bool) : (wall i).card = 4 := by
  cases i <;> decide

theorem four (x : Vertex) : graph.degree x = 4 := by
  rw [← graph.card_neighborFinset_eq_degree]
  have h : graph.neighborFinset x = wall (!x.1) := by
    ext y
    rw [SimpleGraph.mem_neighborFinset]
    simp only [graph, wall, mem_filter, mem_univ, true_and]
    cases x.1 <;> cases y.1 <;> decide
  rw [h, wall_four]

theorem no_small (D : Finset Vertex) (small : 2 * D.card < Fintype.card Vertex)
    (good : ∀ v ∉ D, 2 ≤ (D.filter (graph.Adj v)).card) : False := by
  have lim : D.card < 4 := by
    have n : Fintype.card Vertex = 8 := by decide
    omega
  have lower (i : Bool) : 2 ≤ (D.filter fun x => x.1 = i).card := by
    have h : ¬ wall (!i) ⊆ D :=
      fun h => lim.not_ge ((wall_four _).symm.le.trans (card_le_card h))
    obtain ⟨x,hi,hx⟩ := not_subset.mp h
    have xi : x.1 = !i := (mem_filter.mp hi).2
    apply (good x hx).trans
    apply card_le_card
    intro y hy
    obtain ⟨yd, dy⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨yd, ?_⟩
    change x.1 ≠ y.1 at dy
    rw [xi] at dy
    cases i <;> simpa using dy
  have e := card_filter_add_card_filter_not (s := D) (fun x => x.1 = true)
  simp only [Bool.not_eq_true] at e
  have := lower false
  have := lower true
  omega

end Sharp

/-- The least minimum degree that forces an outside-only two-dominating set
strictly below half the number of vertices is five. -/
theorem exact_threshold (d : ℕ) :
    5 ≤ d ↔ ∀ (W : Type) [Fintype W] [Nonempty W] (G : SimpleGraph W)
      [DecidableRel G.Adj], (∀ v, d ≤ G.degree v) →
        ∃ D : Finset W, 2 * D.card < Fintype.card W ∧
          ∀ v ∉ D, 2 ≤ (D.filter (G.Adj v)).card := by
  constructor
  · intro h W _ _ G _ ge
    exact graph_strict G (fun x => h.trans (ge x))
  intro h
  by_contra! low
  obtain ⟨D, small, good⟩ := h Sharp.Vertex Sharp.graph (fun x => by
    rw [Sharp.four]; omega)
  exact Sharp.no_small D small good

end CrossDomination
end

theorem Conjectures.PaperProblems.StrictTwoDominationThreshold : (by
  classical
  exact ∀ d : ℕ, 5 ≤ d ↔ (∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∀ v, d ≤ G.degree v) →
      ∃ D : Finset V, 2 * D.card < Fintype.card V ∧
        ∀ v ∉ D, 2 ≤ (D.filter (G.Adj v)).card)) := by
  exact CrossDomination.exact_threshold

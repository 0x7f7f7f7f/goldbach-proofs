import Mathlib

namespace CyclePartitionProof

/-!
# Deterministic folding of many vertex classes without lost edges

Following the quotient strategy of OpenAI, this construction minimizes
the image of a legal vertex map to control the cost of recursive calls.
-/

open Finset

namespace PrefixSelection.Folding

variable {V I : Type*} [Fintype V] [DecidableEq I]

def fibre (f : V → I) (x : I) : Finset V := univ.filter fun u => f u = x

@[simp] lemma mem_fibre {f : V → I} {x : I} {v : V} :
    v ∈ fibre f x ↔ f v = x := by simp [fibre]

variable [DecidableEq V]

/-- Only colours in C are folded. The last two conditions make every
original edge survive and give every oriented image edge a unique source. -/
structure Legal (G : SimpleGraph V) (c : V → I) (C : Finset I) (g : ℕ)
    (f : V → V) : Prop where
  colour : ∀ v, c (f v) = c v
  outside : ∀ v, c v ∉ C → f v = v
  size : ∀ z, (fibre f z).card ≤ 2*g
  apart : ∀ {u v}, G.Adj u v → f u ≠ f v
  left : ∀ {u v w z}, G.Adj u v → G.Adj w z → f u = f w → f v = f z → u = w

variable {G : SimpleGraph V} {c : V → I} {C : Finset I} {g : ℕ} {f : V → V}

omit [DecidableEq I] in
theorem legal_id (G : SimpleGraph V) (c : V → I) (C : Finset I) (hg : 0 < g) :
    Legal G c C g id := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, ?_, fun h => h.ne, fun _ _ h _ => h⟩
  intro z
  have hz : fibre id z = {z} := by ext; simp
  rw [hz, card_singleton]
  omega

def join (x y z : V) : V := if z = y then x else z

omit [Fintype V] in
lemma join_cases {x y u v : V} (h : join x y u = join x y v) :
    u = v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  unfold join at h
  split_ifs at h <;> grind

lemma image_join_lt {x y : V} (hx : x ∈ univ.image f) (hy : y ∈ univ.image f)
    (hne : x ≠ y) :
    (univ.image (join x y ∘ f)).card < (univ.image f).card := by
  apply card_lt_card
  refine ssubset_iff_exists_subset_erase.mpr ⟨y, hy, ?_⟩
  intro z hz
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
  simp only [Function.comp_apply, join, mem_erase]
  split
  · exact ⟨hne, hx⟩
  · exact ⟨by assumption, mem_image_of_mem _ hu⟩

omit [DecidableEq I] in
/-- A merge is safe when the two labels are neither adjacent nor joined
through a common label in the current image graph. -/
theorem Legal.merge (h : Legal G c C g f) {x y : V}
    (hx : (fibre f x).card ≤ g) (hy : (fibre f y).card ≤ g)
    (hc : c x = c y) (hY : c y ∈ C)
    (far : ∀ {u v}, G.Adj u v → f u = x → f v ≠ y)
    (disj : ∀ {u v w z}, G.Adj u v → G.Adj w z → f u = x → f w = y → f v ≠ f z) :
    Legal G c C g (join x y ∘ f) := by
  have separate {u v} (huv : G.Adj u v) : join x y (f u) ≠ join x y (f v) := by
    intro he
    rcases join_cases he with heq | ⟨hu,hv⟩ | ⟨hu,hv⟩
    · exact h.apart huv heq
    · exact far huv hu hv
    · exact far huv.symm hv hu
  have same {u v w z} (huv : G.Adj u v) (hwz : G.Adj w z)
      (huw : join x y (f u) = join x y (f w))
      (hvz : join x y (f v) = join x y (f z)) : f u = f w := by
    rcases join_cases huw with heq | ⟨hu, hw⟩ | ⟨hu, hw⟩
    · exact heq
    · exfalso
      rcases join_cases hvz with heq | ⟨hv, _⟩ | ⟨hv, _⟩
      · exact disj huv hwz hu hw heq
      · exact h.apart huv (hu.trans hv.symm)
      · exact far huv hu hv
    · exfalso
      rcases join_cases hvz with heq | ⟨hv, _⟩ | ⟨hv, _⟩
      · exact disj hwz huv hw hu heq.symm
      · exact far huv.symm hv hu
      · exact h.apart huv (hu.trans hv.symm)
  refine ⟨?_, ?_, ?_, fun h' => separate h', ?_⟩
  · intro v
    rw [Function.comp_apply, ← h.colour v]
    unfold join
    split
    · rename_i hv
      exact hc.trans (congrArg c hv.symm)
    · rfl
  · intro v hv
    have hvy : v ≠ y := fun e => hv (e ▸ hY)
    simp [h.outside v hv, join, hvy]
  · intro z
    by_cases hz : z = x
    · subst z
      have sub : fibre (join x y ∘ f) x ⊆ fibre f x ∪ fibre f y := by
        intro v hv
        simp only [mem_fibre, Function.comp_apply, join] at hv
        simp only [mem_union, mem_fibre]
        split at hv
        · exact Or.inr (by assumption)
        · exact Or.inl hv
      exact (card_le_card sub).trans ((card_union_le _ _).trans (by omega))
    · apply le_trans _ (h.size z)
      apply card_le_card
      intro v hv
      simp only [mem_fibre, Function.comp_apply, join] at hv
      apply mem_fibre.mpr
      split at hv
      · exact (hz hv.symm).elim
      · exact hv
  · intro u v w z huv hwz huw hvz
    exact h.left huv hwz (same huv hwz huw hvz) (same huv.symm hwz.symm hvz huw)

variable [DecidableRel G.Adj]

def neighbours (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V) (x : V) : Finset V :=
  (fibre f x).biUnion fun u => (G.neighborFinset u).image f

def neighboursIn (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V)
    (c : V → I) (i : I) (x : V) : Finset V :=
  (fibre f x).biUnion fun u => ((G.neighborFinset u).filter fun v => c v = i).image f

def blocked (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V)
    (c : V → I) (i : I) (x : V) : Finset V :=
  insert x ((neighbours G f x).biUnion fun z => insert z (neighboursIn G f c i z))

lemma near {u v x : V} (huv : G.Adj u v) (hu : f u = x) :
    f v ∈ neighbours G f x :=
  mem_biUnion.mpr ⟨u, mem_fibre.mpr hu, mem_image_of_mem _ (by simpa using huv : v ∈ G.neighborFinset u)⟩

lemma nearIn {u v x : V} {i : I} (huv : G.Adj u v) (hu : f u = x) (hv : c v = i) :
    f v ∈ neighboursIn G f c i x :=
  mem_biUnion.mpr ⟨u, mem_fibre.mpr hu, mem_image_of_mem _
    (mem_filter.mpr ⟨(by simpa using huv : v ∈ G.neighborFinset u), hv⟩)⟩

omit [Fintype V] in
lemma card_union_bound (S : Finset V) (T : V → Finset V) {m k : ℕ}
    (hs : S.card ≤ m) (h : ∀ x ∈ S, (T x).card ≤ k) :
    (S.biUnion T).card ≤ m*k := by
  apply card_biUnion_le.trans
  exact (Finset.sum_le_sum h).trans (by simpa using Nat.mul_le_mul_right k hs)

lemma Legal.blocked_bound (h : Legal G c C g f) {x : V} {i : I} {a b : ℕ}
    (hx : (fibre f x).card ≤ g) (hc : c x = i)
    (hd : ∀ u, c u = i → G.degree u ≤ a)
    (hb : ∀ u, ((G.neighborFinset u).filter fun v => c v = i).card ≤ b) :
    (blocked G f c i x).card ≤ g*a*(2*g*b+1)+1 := by
  have hn : (neighbours G f x).card ≤ g*a := by
    apply card_union_bound _ _ hx
    intro u hu
    apply card_image_le.trans
    rw [G.card_neighborFinset_eq_degree]
    exact hd u ((h.colour u).symm.trans ((congrArg c (mem_fibre.mp hu)).trans hc))
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply card_union_bound _ _ hn
  intro z _
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply card_union_bound _ _ (h.size z)
  intro u _
  exact card_image_le.trans (hb u)

def light (c : V → I) (f : V → V) (i : I) (g : ℕ) : Finset V :=
  ((fibre c i).image f).filter fun z => (fibre f z).card ≤ g

theorem Legal.light_bound (h : Legal G c C g f)
    (least : ∀ f', Legal G c C g f' → (univ.image f).card ≤ (univ.image f').card)
    {i : I} {a b : ℕ} (hi : i ∈ C)
    (hd : ∀ u, c u = i → G.degree u ≤ a)
    (hb : ∀ u, ((G.neighborFinset u).filter fun v => c v = i).card ≤ b) :
    (light c f i g).card ≤ g*a*(2*g*b+1)+1 := by
  have data {x : V} (hx : x ∈ light c f i g) :
      x ∈ univ.image f ∧ c x = i ∧ (fibre f x).card ≤ g := by
    obtain ⟨hx',hxsize⟩ := mem_filter.mp hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx'
    exact ⟨mem_image_of_mem f (mem_univ u), (h.colour u).trans (mem_fibre.mp hu), hxsize⟩
  by_cases hne : (light c f i g).Nonempty
  · obtain ⟨x,hx⟩ := hne
    obtain ⟨hxim,hxc,hxs⟩ := data hx
    apply le_trans _ (h.blocked_bound hxs hxc hd hb)
    apply card_le_card
    intro y hy
    obtain ⟨hyim,hyc,hys⟩ := data hy
    by_contra hnot
    have hxy : x ≠ y := by
      intro e
      exact hnot (mem_insert.mpr (Or.inl e.symm))
    have far {u v} (huv : G.Adj u v) (hu : f u = x) (hv : f v = y) : False := by
      exact hnot (mem_insert_of_mem (mem_biUnion.mpr
        ⟨f v, near huv hu, mem_insert.mpr (Or.inl hv.symm)⟩))
    have disj {u v w z} (huv : G.Adj u v) (hwz : G.Adj w z)
        (hu : f u = x) (hw : f w = y) (he : f v = f z) : False := by
      have hwc : c w = i := (h.colour w).symm.trans ((congrArg c hw).trans hyc)
      have hm := nearIn hwz.symm he.symm hwc
      rw [hw] at hm
      exact hnot (mem_insert_of_mem (mem_biUnion.mpr
        ⟨f v, near huv hu, mem_insert_of_mem hm⟩))
    have better := h.merge hxs hys (hxc.trans hyc.symm) (hyc.symm ▸ hi)
      (fun h₁ hu hv => far h₁ hu hv) (fun h₁ h₂ hu hw he => disj h₁ h₂ hu hw he)
    exact (not_lt_of_ge (least _ better)) (image_join_lt hxim hyim hxy)
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
    exact Nat.zero_le _

omit [DecidableRel G.Adj] in
lemma Legal.class_bound (h : Legal G c C g f) (i : I) :
    (g+1)*((fibre c i).image f).card ≤
      (fibre c i).card + g*(light c f i g).card := by
  let S := (fibre c i).image f
  have hsum : ∑ z ∈ S, (fibre f z).card = (fibre c i).card := by
    rw [card_eq_sum_card_image f (fibre c i)]
    apply Finset.sum_congr rfl
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    have hcv := (h.colour v).trans (mem_fibre.mp hv)
    congr 1
    ext u
    simp only [mem_fibre, mem_filter]
    exact ⟨fun hu => ⟨(h.colour u).symm.trans ((congrArg c hu).trans hcv), hu⟩,
      fun hu => hu.2⟩
  have aux : ∀ z ∈ S, g+1 ≤ (fibre f z).card +
      (if (fibre f z).card ≤ g then g else 0) := by
    intro z hz
    obtain ⟨v,_,rfl⟩ := mem_image.mp hz
    have hf := card_pos.mpr (show (fibre f (f v)).Nonempty from ⟨v, mem_fibre.mpr rfl⟩)
    split <;> omega
  have hsum' := Finset.sum_le_sum aux
  rw [Finset.sum_const, Finset.sum_add_distrib, hsum, ← Finset.sum_filter,
    Finset.sum_const, smul_eq_mul, smul_eq_mul] at hsum'
  simpa only [light, S, Nat.mul_comm] using hsum'

/-- Uniform deterministic graph compression. In a permitted class every
vertex has degree at most a and every vertex of the graph sees at most
b members of that class. All classes are processed simultaneously. -/
theorem exists_fold (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → I)
    (C : Finset I) {a b g : ℕ} (hg : 0 < g)
    (hd : ∀ i ∈ C, ∀ u, c u = i → G.degree u ≤ a)
    (hb : ∀ i ∈ C, ∀ u, ((G.neighborFinset u).filter fun v => c v = i).card ≤ b) :
    ∃ f : V → V, Legal G c C g f ∧ ∀ i ∈ C,
      (g+1)*((fibre c i).image f).card ≤
        (fibre c i).card + g*(g*a*(2*g*b+1)+1) := by
  classical
  let S := (univ : Finset (V → V)).filter (Legal G c C g)
  have hn : S.Nonempty := ⟨id, mem_filter.mpr ⟨mem_univ _, legal_id G c C hg⟩⟩
  obtain ⟨f,hf,hmin⟩ := exists_min_image S (fun p => (univ.image p).card) hn
  have h := (mem_filter.mp hf).2
  have least (p : V → V) (hp : Legal G c C g p) :=
    hmin p (mem_filter.mpr ⟨mem_univ p, hp⟩)
  refine ⟨f, h, ?_⟩
  intro i hi
  exact (h.class_bound i).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left g (h.light_bound least hi (hd i hi) (hb i hi))) _)

/-- An honest quotient vertex type, dropping all unused labels. -/
def carrier (f : V → V) : Finset V := univ.image f

def project (f : V → V) (u : V) : ↥(carrier f) := ⟨f u, mem_image_of_mem f (mem_univ u)⟩

def quotient (G : SimpleGraph V) (f : V → V) : SimpleGraph ↥(carrier f) := G.map (project f)

omit [DecidableRel G.Adj] [DecidableEq I] in
lemma Legal.projects (h : Legal G c C g f) {u v : V} (h₁ : G.Adj u v) :
    (quotient G f).Adj (project f u) (project f v) := by
  exact SimpleGraph.map_adj_apply' h₁ (fun he => h.apart h₁ (congrArg Subtype.val he))

omit [DecidableRel G.Adj] [DecidableEq I] in
/-- Projection bijects the genuine undirected edge sets. -/
theorem Legal.edge_bijective (h : Legal G c C g f) :
    Set.BijOn (Sym2.map (project f)) G.edgeSet (quotient G f).edgeSet := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
      exact h.projects he
  · intro e he e' he' hh
    induction e using Sym2.ind with
    | _ u v =>
      induction e' using Sym2.ind with
      | _ w z =>
        simp only [SimpleGraph.mem_edgeSet] at he he'
        simp only [Sym2.map_mk, Sym2.eq_iff] at hh ⊢
        rcases hh with ⟨huw, hvz⟩ | ⟨huz, hvw⟩
        · have hx : f u = f w := congrArg Subtype.val huw
          have hy : f v = f z := congrArg Subtype.val hvz
          exact Or.inl ⟨h.left he he' hx hy, h.left he.symm he'.symm hy hx⟩
        · have hx : f u = f z := congrArg Subtype.val huz
          have hy : f v = f w := congrArg Subtype.val hvw
          exact Or.inr ⟨h.left he he'.symm hx hy, h.left he.symm he' hy hx⟩
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet, quotient, SimpleGraph.map_adj'] at he
      obtain ⟨_, w, z, hwz, rfl, rfl⟩ := he
      exact ⟨s(w,z), by simpa using hwz, rfl⟩

def active (c : V → I) (C : Finset I) := univ.filter fun v => c v ∈ C

omit [DecidableRel G.Adj] in
lemma Legal.total_saved (h : Legal G c C g f)
    (hs : ∀ i ∈ C, 1000*((fibre c i).image f).card ≤ 64*(fibre c i).card) :
    1000 * Fintype.card ↥(carrier f) + 936 * (active c C).card ≤
      1000 * Fintype.card V := by
  have cls (i : I) : (fibre c i).image f = (carrier f).filter fun v => c v = i := by
    ext v
    constructor
    · intro hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      exact mem_filter.mpr ⟨(project f u).property, (h.colour u).trans (mem_fibre.mp hu)⟩
    · intro hv
      obtain ⟨hv',hi⟩ := mem_filter.mp hv
      obtain ⟨u,_,rfl⟩ := mem_image.mp hv'
      exact mem_image.mpr ⟨u, mem_fibre.mpr ((h.colour u).symm.trans hi), rfl⟩
  have hsum := Finset.sum_le_sum hs
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
  simp_rw [cls] at hsum
  unfold fibre at hsum
  rw [sum_card_fiberwise_eq_card_filter, sum_card_fiberwise_eq_card_filter] at hsum
  let R := (carrier f).filter fun v => c v ∈ C
  have sub : carrier f \ R ⊆ univ \ active c C := by
    intro v hv
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨mem_univ _, fun hv' => h₂
      (mem_filter.mpr ⟨h₁, (mem_filter.mp hv').2⟩)⟩
  have hn := card_le_card sub
  rw [card_sdiff_of_subset (show R ⊆ carrier f from filter_subset _ _),
    card_sdiff_of_subset (subset_univ _), card_univ] at hn
  have hc := card_le_univ (active c C)
  change 1000*R.card ≤ 64*(active c C).card at hsum
  rw [Fintype.card_coe]
  omega

/-- At the batch parameters the quotient saves at least 93.6 percent of the
active population. The original graph may contain arbitrary inactive edges. -/
theorem batch_fold (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → I)
    (C : Finset I) {a : ℕ} (ha : 1 ≤ a)
    (hd : ∀ i ∈ C, ∀ u, c u = i → G.degree u ≤ a)
    (hb : ∀ i ∈ C, ∀ u, ((G.neighborFinset u).filter fun v => c v = i).card ≤ 33*a)
    (wide : ∀ i ∈ C, 16384000*a^2 ≤ (fibre c i).card) :
    ∃ f : V → V, Legal G c C 15 f ∧
      Set.BijOn (Sym2.map (project f)) G.edgeSet (quotient G f).edgeSet ∧
      1000 * Fintype.card ↥(carrier f) + 936 * (active c C).card ≤
        1000 * Fintype.card V := by
  obtain ⟨f, legal, small⟩ := exists_fold G c C (show 0 < 15 by decide) hd hb
  refine ⟨f, legal, legal.edge_bijective, legal.total_saved ?_⟩
  intro i hi
  have budget : 1000*(15*a*(2*15*(33*a)+1)+1) ≤ 16384000*a^2 := by
    nlinarith [Nat.mul_le_mul_right a ha]
  have hlim := budget.trans (wide i hi)
  have hint := small i hi
  omega

/-- High incidence with one active class. -/
def heavy (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → I) (a : ℕ) (i : I) :
    Finset V :=
  univ.filter fun v => 32*a < ((G.neighborFinset v).filter fun u => c u = i).card

omit [DecidableEq V] in
lemma incidence_count (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → I) (i : I) :
    (∑ v, ((G.neighborFinset v).filter fun u => c u = i).card) =
      ∑ u ∈ fibre c i, G.degree u := by
  have row (v : V) :
      ((G.neighborFinset v).filter fun u => c u = i).card =
        ∑ u ∈ fibre c i, if G.Adj u v then 1 else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext u
    simp [SimpleGraph.adj_comm, and_comm]
  simp_rw [row]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
    ← G.card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp

omit [DecidableEq V] in
lemma heavy_bound {a : ℕ} (ha : 1 ≤ a) {i : I}
    (hd : ∀ u, c u = i → G.degree u ≤ a) :
    32 * (heavy G c a i).card ≤ (fibre c i).card := by
  apply Nat.le_of_mul_le_mul_right _ ha
  calc
    _ = ∑ _ ∈ heavy G c a i, 32*a := by simp; ring
    _ ≤ ∑ v ∈ heavy G c a i, ((G.neighborFinset v).filter fun u => c u = i).card :=
      Finset.sum_le_sum fun _ hv => (mem_filter.mp hv).2.le
    _ ≤ ∑ v, ((G.neighborFinset v).filter fun u => c u = i).card :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = ∑ u ∈ fibre c i, G.degree u := incidence_count G c i
    _ ≤ ∑ _ ∈ fibre c i, a := Finset.sum_le_sum fun u hu => hd u (mem_fibre.mp hu)
    _ = _ := by simp

omit [DecidableEq V] in
lemma heavy_inactive {a : ℕ} (hd : ∀ i ∈ C, ∀ u, c u = i → G.degree u ≤ a)
    {i : I} {v : V} (hv : v ∈ heavy G c a i) : c v ∉ C := by
  intro hcv
  have hhi := (mem_filter.mp hv).2
  have hlo := hd _ hcv v rfl
  rw [← G.card_neighborFinset_eq_degree] at hlo
  exact (not_lt_of_ge ((card_filter_le _ _).trans (hlo.trans
    (show a ≤ 32*a by omega)))) hhi

def side (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → I) (a : ℕ) (i : I) :
    SimpleGraph V where
  Adj u v := G.Adj u v ∧
    ((c u = i ∧ v ∈ heavy G c a i) ∨ (c v = i ∧ u ∈ heavy G c a i))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def retained (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → I) (C : Finset I)
    (a : ℕ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ∀ i ∈ C, ¬(side G c a i).Adj u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun i hi h' => h.2 i hi h'.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- The sides may share vertices. Each side joins one active class to a
small inactive set, and distinct sides have disjoint edge sets. -/
structure Partition (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → I)
    (C : Finset I) (a : ℕ) : Prop where
  split : ∀ u v, G.Adj u v ↔ (retained G c C a).Adj u v ∨ ∃ i ∈ C, (side G c a i).Adj u v
  excluded : ∀ i ∈ C, ∀ u v, (side G c a i).Adj u v → ¬(retained G c C a).Adj u v
  unique : ∀ i ∈ C, ∀ j ∈ C, ∀ u v, (side G c a i).Adj u v → (side G c a j).Adj u v → i = j
  outside : ∀ i ∈ C, ∀ v ∈ heavy G c a i, c v ∉ C
  size : ∀ i ∈ C, 32 * (heavy G c a i).card ≤ (fibre c i).card

omit [DecidableEq V] in
theorem partition {a : ℕ} (ha : 1 ≤ a)
    (hd : ∀ i ∈ C, ∀ u, c u = i → G.degree u ≤ a) : Partition G c C a := by
  refine ⟨?_, fun i hi _ _ hs hr => hr.2 i hi hs, ?_,
    fun _ _ _ hv => heavy_inactive hd hv, fun i hi => heavy_bound ha (hd i hi)⟩
  · intro u v
    constructor
    · intro h
      by_cases hs : ∃ i ∈ C, (side G c a i).Adj u v
      · exact Or.inr hs
      · exact Or.inl ⟨h, fun i hi he => hs ⟨i,hi,he⟩⟩
    · rintro (h | ⟨_,_,h⟩) <;> exact h.1
  · intro i hi j hj u v h₁ h₂
    rcases h₁.2 with ⟨hu,hv⟩ | ⟨hv,hu⟩ <;> rcases h₂.2 with ⟨hu',hv'⟩ | ⟨hv',hu'⟩
    · exact hu.symm.trans hu'
    · exact (heavy_inactive hd hv (hv'.symm ▸ hj)).elim
    · exact (heavy_inactive hd hu (hu'.symm ▸ hj)).elim
    · exact hv.symm.trans hv'

/-- Input to the lifting step. Only the active degree bound and class
sizes are required. A bound on common neighbours is derived internally. -/
theorem prepare (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → I)
    (C : Finset I) {a : ℕ} (ha : 1 ≤ a)
    (hd : ∀ i ∈ C, ∀ u, c u = i → G.degree u ≤ a)
    (wide : ∀ i ∈ C, 16384000*a^2 ≤ (fibre c i).card) :
    Partition G c C a ∧
    ∃ f : V → V, Legal (retained G c C a) c C 15 f ∧
      Set.BijOn (Sym2.map (project f)) (retained G c C a).edgeSet
        (quotient (retained G c C a) f).edgeSet ∧
      1000 * Fintype.card ↥(carrier f) + 936 * (active c C).card ≤
        1000 * Fintype.card V := by
  classical
  refine ⟨partition ha hd, batch_fold (retained G c C a) c C ha ?_ ?_ wide⟩
  · intro i hi u hu
    apply le_trans _ (hd i hi u hu)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact card_le_card (fun v hv => by
      simp only [SimpleGraph.mem_neighborFinset] at hv ⊢
      exact hv.1)
  · intro i hi u
    by_cases heavyU : u ∈ heavy G c a i
    · have empty : ((retained G c C a).neighborFinset u).filter (fun v => c v = i) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨hadj,hv'⟩ := mem_filter.mp hv
        rw [SimpleGraph.mem_neighborFinset] at hadj
        exact hadj.2 i hi ⟨hadj.1, Or.inr ⟨hv', heavyU⟩⟩
      rw [empty, card_empty]
      exact Nat.zero_le _
    · have small : ((G.neighborFinset u).filter fun v => c v = i).card ≤ 32*a := by
        exact le_of_not_gt fun h => heavyU (mem_filter.mpr ⟨mem_univ _,h⟩)
      apply le_trans _ (small.trans (show 32*a ≤ 33*a by omega))
      apply card_le_card
      intro v hv
      simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hv ⊢
      exact ⟨hv.1.1, hv.2⟩

end PrefixSelection.Folding

end CyclePartitionProof

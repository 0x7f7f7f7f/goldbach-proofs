import Conjectures.ArxivProblems.FourHomogeneous.Part19
import Conjectures.ArxivProblems.FourHomogeneous.Part23
import Conjectures.ArxivProblems.FourHomogeneous.Part24
import Conjectures.ArxivProblems.FourHomogeneous.Part25

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- LawComplete -/
section
namespace Chroma.Law.Net
open Finset OS
variable {X J : Type} [DecidableEq X] [DecidableEq J] {A : Net X J} {n i k : ℕ}
    {v : ℕ → X} {r : ℕ → J} {j : J}

/-- Each variable has a matched partner or a single forbidden colour. -/
def Reserved (A : Net X J) : Prop :=
  ∀ x ∈ A.pts, ∃ j ∈ A.touch x, A.isM j = true ∨ (A.line j).card = 1

namespace Belt
variable (h : A.Belt n v r)
include h

theorem separate (hs : A.Shortest n) (hb : A.NoBox) (hg : 3 ≤ n) : A.Separate n v r := by
  intro i j a q k t b w u d he
  obtain ⟨ha,hb',hc,hd⟩ := Tail.separate h u d he
  exact h.parallel hg hs (shortest_orbit hs) hb u.bow d.bow u.right_j d.right_j ha hb' hc hd
    (h.orbit.bow_separate u.bow d.bow ha hb' hc hd)

theorem reject_parallel (hs : A.Shortest n) (hg : 3 ≤ n) (ht : A.Separate n v r)
    (hn : ¬ A.Break ((range n).image v)) (hi : i < n) (hj : j ∈ A.rows)
    (ho : j ∉ (range n).image r) (hx : v i ∈ A.line j) (hy : v (roll n i) ∈ A.line j) :
    False := by
  have a := mem_image_of_mem v (mem_range.mpr hi)
  have b := mem_image_of_mem v (mem_range.mpr (h.after hi))
  have p := h.step_ne hi
  have hq : A.PairAt ((range n).image v) j (v i) (v (roll n i)) := by
    refine ⟨hj,p,Eq.symm (eq_of_subset_of_card_le
      (insert_subset (mem_inter.mpr ⟨hx,a⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy,b⟩))) ?_)⟩
    rw [card_pair p]
    exact h.no_triple (shortest_orbit hs) hg hj ho
  have f := h.free_of_spare (spare_ext hj ho hi hx) (h.after hi) (roll_diff h.size hi).symm hy
  exact hn ⟨_,a,_,b,f,_,hq,.inr ⟨_,h.clean_belt ht hn hi,h.pole_kinds hs hg hj ho hi hx hy⟩⟩

theorem all_alone (hs : A.Shortest n) (hg : 3 ≤ n) (ht : A.Separate n v r)
    (hn : ¬ A.Break ((range n).image v)) (hi : i < n) :
    ∃ j, A.Alone ((range n).image v) j (v i) := by
  by_contra! hf
  obtain ⟨j,p⟩ := h.spare hi
  have ho : j ∉ (range n).image r := by
    intro hmem
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hmem
    exact h.no_spike ht hn (mem_range.mp hk) p
  have hnxt := h.free_adjacent hi hf (h.clean_belt ht hn hi) hn
  obtain ⟨t,q⟩ := h.spare (h.after hi)
  by_cases eq : j = t
  · subst t
    exact h.reject_parallel hs hg ht hn hi p.row ho p.mem q.mem
  obtain ⟨a,u,hu⟩ := h.has_tail p hf
  obtain ⟨b,w,hw⟩ := h.has_tail q hnxt
  have hm := (ht hu hw eq).2
  rcases hu.tip with ⟨l,hl,_,he,_⟩ | ⟨l,hl,rfl,sp,_⟩
  · exact ho (mem_image.mpr ⟨l,mem_range.mpr hl,he⟩)
  unfold ShortGap at hm
  have hside : l = roll n i ∨ i = roll n l := by
    unfold roll
    split_ifs <;> omega
  rcases hside with he | he
  · exact h.reject_parallel hs hg ht hn hi p.row ho p.mem (he ▸ sp.mem)
  exact h.reject_parallel hs hg ht hn hl p.row ho sp.mem (he ▸ p.mem)

theorem split (hs : A.Shortest n) (hb : A.NoBox) (he : A.Reserved) :
    A.Smooth n v r ∨ A.Break ((range n).image v) := by
  by_cases hn : A.Break ((range n).image v)
  · exact .inr hn
  by_cases e : n = 2
  · subst n
    exact h.pair_cases he
  have hg : 3 ≤ n := by have := h.size; omega
  have ht : A.Separate n v r := h.separate hs hb hg
  exact .inl ⟨fun _ hi => h.clean_belt ht hn hi,fun _ hi => h.all_alone hs hg ht hn hi⟩

end Belt

theorem solve (hc : A.Linked A.pts) (hb : A.NoBox) (he : A.Reserved)
    (hex : ∃ n, A.Contains n) : A.Solves := by
  classical
  obtain ⟨v,r,h⟩ := Nat.find_spec hex
  have hs : A.Shortest (Nat.find hex) := fun _ hl => Nat.find_min hex hl
  rcases h.split hs hb he with hg|hu
  · obtain ⟨c,ht⟩ := A.good_outside h.sub h.inhabited hc
    exact h.smooth_solve hg c ht
  exact A.solves_of_break hc h.sub h.erase_linked hu

end Chroma.Law.Net
end

/- ZoneAtlas -/
section
/-! From a noncircular block to an ordered port list on one of the
twenty-seven tables. -/
namespace Chroma
open Finset PortAtlas

theorem PortAtlas.Atlas.realized (a : Atlas) (ha : a.checked) (P : Finset ℕ) (d : ℕ)
    (hd : d ∈ [1,2]) (hp : ∀ z ∈ P, z < a.s.length ∧ (typed a.s z).card = 2)
    (hr : 4 ≤ P.card) (hg : GapBound a.s P d)
    (hx : ∀ W U, (∀ z ∈ W, realMark a.s P z) → U.Nonempty →
      (∀ z ∈ U, z < a.s.length ∧ (typed a.s z).card = 3) → 3 ≤ exitBound a.s W U) :
    ∃ p ∈ a.choices P.card d, p.toFinset = P ∧ p.Pairwise (· < ·) := by
  have sub (z) (hz : z ∈ P) : z ∈ a.slots :=
    (ha.2.2.1 z (hp _ hz).1).mpr (hp _ hz).2
  apply a.choose P d ha.2.1 sub
  intro i hi
  rcases ha.2.2.2 d hd i hi with h|⟨hw,h⟩
  · exact .inl h
  right
  by_contra hn
  let W := Icc (a.threshold d i) i
  have hm (z) (hz : z ∈ W) : realMark a.s P z :=
    ⟨(hw z hz).2,fun e => hn ⟨z,e,mem_Icc.mp hz⟩⟩
  rcases h with ⟨he,h⟩|h|⟨hU,hu,h⟩
  · have le : ((typed a.s (i-1)).filter (· ∈ W)).card ≤
        ((typed a.s (i-1)).filter (realMark a.s P)).card := by
      apply card_le_card
      intro z hz
      exact mem_filter.mpr ⟨(mem_filter.mp hz).1,hm z (mem_filter.mp hz).2⟩
    exact (not_lt.mpr ((Nat.add_le_add_left le _).trans (hg _ (hw _ he).1 (hm _ he)))) h
  · have hs : P ⊆ a.slots.toFinset \ W := by
      intro z hz
      exact mem_sdiff.mpr ⟨List.mem_toFinset.mpr (sub z hz),fun e => (hm z e).2 hz⟩
    exact not_lt.mpr (hr.trans (card_le_card hs)) h
  exact not_lt.mpr (hx W _ hm hU hu) h

namespace Frame.Routes.Region
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes} {D T : Finset V}

theorem four_of_nonring (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (b : G.BelowLarge) (ht : (R.skeleton D).Block T) (hn : 1 < T.card)
    (hr : ¬ (G.restrict (R.zone T)).OddRing) : 4 ≤ R.crossing T := by
  have he : R.crossing T ≠ 3 := fun e => hd.no_special h kc b T ⟨hd,ht,hn,e,hr⟩
  have := (hd.shore h ht).2.1
  omega

theorem diagram_ports (hd : R.Region D) (h : LargeBad R)
    (ht : (R.skeleton D).Block T) (hn : 1 < T.card) (hc : 4 ≤ R.crossing T)
    {a : Atlas} (ha : a ∈ diagrams) {f : ℕ → V} (m : (G.restrict (R.zone T)).Models a.s f)
    (d : ℕ) (hd' : d ∈ [1,2]) (hb : ∀ ⦃u v : V⦄ ⦃l : List V⦄, G.Arm u v l → l.length ≤ d) :
    ∃ p ∈ a.choices (R.crossing T) d, p.toFinset = R.portIndices T a.s f ∧
      p.Pairwise (· < ·) := by
  have hs := (hd.shore h ht).1
  have hg := checked_diagrams a ha
  have he := hd.portIndices_card h ht hn m
  have hp (z) (hz : z ∈ R.portIndices T a.s f) :
      z < a.s.length ∧ (typed a.s z).card = 2 :=
    ⟨mem_range.mp (mem_filter.mp hz).1,hd.portIndices_degree h ht hn m hg.1 hz⟩
  rw [← he]
  exact a.realized hg _ d hd' hp (he.symm ▸ hc) (R.table_gaps hs.1 m hg.1 d hb)
    (fun _ _ => R.table_exits m hg.1 h.stable hs)

theorem zone_atlas_of_bound (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (b : G.BelowLarge) (ht : (R.skeleton D).Block T) (hn : 1 < T.card)
    (hr : ¬ (G.restrict (R.zone T)).OddRing)
    (d : ℕ) (hd' : d ∈ [1,2]) (hb : ∀ ⦃u v : V⦄ ⦃l : List V⦄, G.Arm u v l → l.length ≤ d) :
    ∃ a ∈ diagrams, ∃ (f : ℕ → V) (p : List ℕ),
      (G.restrict (R.zone T)).Models a.s f ∧ p ∈ a.choices (R.crossing T) d ∧
      p.toFinset = R.portIndices T a.s f ∧ p.Nodup ∧ p.length = R.crossing T := by
  obtain ⟨s,hs,f,m⟩ := hd.zone_special_tables h kc b ht hn hr
  rw [← tables] at hs
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
  obtain ⟨p,hp,he,ho⟩ := hd.diagram_ports h ht hn (hd.four_of_nonring h kc b ht hn hr)
    ha m d hd' hb
  have nd : p.Nodup := ho.imp fun e => ne_of_lt e
  exact ⟨a,ha,f,p,m,hp,he,nd,by
    rw [← List.toFinset_card_of_nodup nd,he,hd.portIndices_card h ht hn m]⟩

theorem zone_atlas (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (b : G.BelowLarge) (ht : (R.skeleton D).Block T) (hn : 1 < T.card)
    (hr : ¬ (G.restrict (R.zone T)).OddRing) :
    ∃ d, ((d = 2 ∧ R.crossing T = 4 ∧ R.crossing D = 4 ∧ R.LongMove D) ∨
      (d = 1 ∧ 4 ≤ R.crossing T ∧ R.crossing T ≤ R.crossing D ∧
        G.ShortArms ∧ (R.StarMove D ∨ R.TriangleMove D))) ∧
      ∃ a ∈ diagrams, ∃ (f : ℕ → V) (p : List ℕ),
      (G.restrict (R.zone T)).Models a.s f ∧ p ∈ a.choices (R.crossing T) d ∧
      p.toFinset = R.portIndices T a.s f ∧ p.Nodup ∧ p.length = R.crossing T := by
  have hc := hd.four_of_nonring h kc b ht hn hr
  have hu := hd.cross_bound h ht
  rcases hd.shape with hm|⟨hs,hm⟩
  · have he : R.crossing D = 4 := by
      obtain ⟨_,_,_,e,q,_,hR⟩ := hm
      rw [e,R.crossing_arm hR q]
    exact ⟨2,.inl ⟨rfl,by omega,he,hm⟩,
      hd.zone_atlas_of_bound h kc b ht hn hr 2 (by decide) (fun _ _ _ => h.short_arm b)⟩
  exact ⟨1,.inr ⟨rfl,hc,hu,hs,hm⟩,hd.zone_atlas_of_bound h kc b ht hn hr 1 (by decide) hs⟩

end Frame.Routes.Region
end Chroma
end

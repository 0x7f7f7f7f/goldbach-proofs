import Conjectures.ArxivProblems.FourHomogeneous.Part01
import Conjectures.ArxivProblems.FourHomogeneous.Part04
import Conjectures.ArxivProblems.FourHomogeneous.Part06
import Conjectures.ArxivProblems.FourHomogeneous.Part07
import Conjectures.ArxivProblems.FourHomogeneous.Part09
import Conjectures.ArxivProblems.FourHomogeneous.Part12
import Conjectures.ArxivProblems.FourHomogeneous.Part13
import Conjectures.ArxivProblems.FourHomogeneous.Part15
import Conjectures.ArxivProblems.FourHomogeneous.Part16

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- HouseBridge -/
section
/-! A bridge in a bad four-hole shore separates two bad three-hole shores.
When large three-hole shores are filled, each side is a point or a triangle. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {S W : Finset V} {x y : V}

def FourRoom (G : Frame V) : Prop :=
  G.Has sixTheta ∨ G.Has eightQuad ∨ G.Has tenTwin ∨
  G.Has House.pp ∨ G.Has House.pt ∨ G.Has House.tt

private def EndRoom (G : Frame V) (S : Finset V) (x y : V) : Prop :=
  (S = {x} ∧ G.nb x = {y}) ∨
  (S.card = 3 ∧ ∃ u v, S = {x,u,v} ∧ G.nb x = {y,u,v} ∧
    G.nb u = {x,v} ∧ G.nb v = {x,u})

private theorem Bridge.room (h : G.Bridge S x y)
    (hs : S.card < 5) (ht : (G.restrict S).ThreeFault) : EndRoom G S x y := by
  rcases ht with he|⟨f,hf⟩|he
  · rw [G.restrict_verts h.sub] at he
    obtain ⟨z,hz⟩ := card_eq_one.mp he
    have hx := h.src
    rw [hz,mem_singleton] at hx
    subst z
    refine .inl ⟨hz,?_⟩
    rw [h.nb_eq,G.restrict_nb h.src,hz]
    simp [G.loop x]
  · have hc : S.card = 3 := by
      rw [← G.restrict_verts h.sub]
      exact Has.verts_card ⟨f,hf⟩
    have hv := hf.verts
    rw [G.restrict_verts h.sub,show range threeRing.length = {0,1,2} by decide,
      image_insert,image_insert,image_singleton] at hv
    have e₀ := hf.nb 0 (by decide)
    have e₁ := hf.nb 1 (by decide)
    have e₂ := hf.nb 2 (by decide)
    rw [show typed threeRing 0 = {1,2} by decide,image_insert,image_singleton] at e₀
    rw [show typed threeRing 1 = {0,2} by decide,image_insert,image_singleton] at e₁
    rw [show typed threeRing 2 = {0,1} by decide,image_insert,image_singleton] at e₂
    have aux : ∃ u v, S = {x,u,v} ∧ (G.restrict S).nb x = {u,v} ∧
        (G.restrict S).nb u = {x,v} ∧ (G.restrict S).nb v = {x,u} := by
      have hx := h.src
      rw [hv,mem_insert,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact ⟨_,_,hv,e₀,e₁,e₂⟩
      · exact ⟨f 0,f 2,hv.trans (insert_comm _ _ _),e₁,e₀,e₂.trans (pair_comm _ _)⟩
      · refine ⟨f 0,f 1,?_,e₂,e₀.trans (pair_comm _ _),e₁.trans (pair_comm _ _)⟩
        rw [hv,insert_comm (f 2),pair_comm (f 2)]
    obtain ⟨u,v,hu,hx,he,hv⟩ := aux
    have mu : u ∈ S := by rw [hu]; simp
    have mv : v ∈ S := by rw [hu]; simp
    refine .inr ⟨hc,u,v,hu,h.nb_eq.trans (by rw [hx]),?_,?_⟩
    · exact (h.nb_else mu (G.ne (G.restrict_sub S u (by rw [he]; simp)))).trans he
    · exact (h.nb_else mv (G.ne (G.restrict_sub S v (by rw [hv]; simp)))).trans hv
  · have hm := he.verts_card
    rw [G.restrict_verts h.sub] at hm
    change S.card = 9 at hm
    omega

private theorem Bridge.point_room (h : G.Bridge S x y)
    (ha : S = {x}) (hx : G.nb x = {y}) (hb : EndRoom G (G.verts \ S) y x) :
    G.Has House.pp ∨ G.Has House.pt := by
  have hv := (union_sdiff_of_subset h.sub).symm
  have hc := card_sdiff_add_card_eq_card h.sub
  rcases hb with ⟨hb,hy⟩|⟨hn,u,v,hb,hy,hu,hv'⟩
  · rw [hb,ha,singleton_union] at hv
    rw [hb,ha,card_singleton,card_singleton] at hc
    let f := fun i : ℕ => ([x,y][i]?).getD x
    have he : G.verts = (range House.pp.length).image f := by
      rw [show range House.pp.length = {0,1} by decide,image_insert,image_singleton]
      exact hv
    refine .inl ⟨f,he,card_image_iff.mp (by rw [← he,← hc,card_range]; rfl),?_⟩
    intro i hi
    change i < 2 at hi
    interval_cases i
    · rw [show typed House.pp 0 = {1} by decide,image_singleton]; exact hx
    · rw [show typed House.pp 1 = {0} by decide,image_singleton]; exact hy
  rw [hb,ha,singleton_union] at hv
  rw [hn,ha,card_singleton] at hc
  let f := fun i : ℕ => ([x,y,u,v][i]?).getD x
  have he : G.verts = (range House.pt.length).image f := by
    rw [show range House.pt.length = {0,1,2,3} by decide,
      image_insert,image_insert,image_insert,image_singleton]
    exact hv
  refine .inr ⟨f,he,card_image_iff.mp (by rw [← he,← hc,card_range]; rfl),?_⟩
  intro i hi
  change i < 4 at hi
  interval_cases i
  · rw [show typed House.pt 0 = {1} by decide,image_singleton]; exact hx
  · rw [show typed House.pt 1 = {0,2,3} by decide,image_insert,image_insert,image_singleton]
    exact hy
  · rw [show typed House.pt 2 = {1,3} by decide,image_insert,image_singleton]; exact hu
  · rw [show typed House.pt 3 = {1,2} by decide,image_insert,image_singleton]; exact hv'

private theorem Bridge.join_rooms (h : G.Bridge S x y)
    (ha : EndRoom G S x y) (hb : EndRoom G (G.verts \ S) y x) :
    G.Has House.pp ∨ G.Has House.pt ∨ G.Has House.tt := by
  rcases ha with ⟨ha,hx⟩|⟨hn,u,v,ha,hx,hu,hv⟩
  · exact (h.point_room ha hx hb).imp_right .inl
  rcases hb with ⟨hb,hy⟩|⟨hm,w,z,hb,hy,hw,hz⟩
  · apply Or.imp_right Or.inl
    apply h.swap.point_room hb hy
    rw [h.compl_compl]
    exact .inr ⟨hn,u,v,ha,hx,hu,hv⟩
  have he := (union_sdiff_of_subset h.sub).symm
  rw [hb,ha,insert_union,insert_union,singleton_union] at he
  have hc := card_sdiff_add_card_eq_card h.sub
  rw [hm,hn] at hc
  let f := fun i : ℕ => ([x,u,v,y,w,z][i]?).getD x
  have eq : G.verts = (range House.tt.length).image f := by
    rw [show range House.tt.length = {0,1,2,3,4,5} by decide,
      image_insert,image_insert,image_insert,image_insert,image_insert,image_singleton]
    exact he
  refine .inr (.inr ⟨f,eq,card_image_iff.mp (by rw [← eq,← hc,card_range]; rfl),?_⟩)
  intro i hi
  change i < 6 at hi
  interval_cases i
  · rw [show typed House.tt 0 = {3,1,2} by decide,image_insert,image_insert,image_singleton]
    exact hx
  · rw [show typed House.tt 1 = {0,2} by decide,image_insert,image_singleton]; exact hu
  · rw [show typed House.tt 2 = {0,1} by decide,image_insert,image_singleton]; exact hv
  · rw [show typed House.tt 3 = {0,4,5} by decide,image_insert,image_insert,image_singleton]
    exact hy
  · rw [show typed House.tt 4 = {3,5} by decide,image_insert,image_singleton]; exact hw
  · rw [show typed House.tt 5 = {3,4} by decide,image_insert,image_singleton]; exact hz

theorem Linked.four_room (hl : G.Linked 3) (kc : G.Below) (hc : G.Cubic)
    (ht : ∀ T ⊆ G.verts, G.cross T = 3 → 5 ≤ T.card → 5 ≤ (G.verts \ T).card →
      (G.restrict T).Filled)
    (hw : W ⊆ G.verts) (hz : 5 ≤ (G.verts \ W).card) (he : G.cross W = 4)
    (hb : ¬ (G.restrict W).Filled) : (G.restrict W).FourRoom := by
  have hs : W ⊂ G.verts := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (G.verts \ W).card by omega)
    exact ⟨hw,fun h => (mem_sdiff.mp hx).2 (h (mem_sdiff.mp hx).1)⟩
  rcases (hl.four_shore kc hc hs he).resolve_left hb with h|h|h|⟨S,x,y,h,ha,hc'⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  have p := kc.proper hl.p3_of_three hs
  have hh : (G.restrict W).holes = 4 := by
    rw [G.holes_restrict hw,hc.boundary hw,he]
  have small {T : Finset V} {u v : V} (e : (G.restrict W).Bridge T u v) : T.card < 5 := by
    have htw : T ⊆ W := e.sub.trans inter_subset_right
    have ht' := htw.trans hw
    have h3 := (e.boundary_of_four p.p3 hh.le).2.1
    rw [G.boundary_restrict htw,hc.boundary ht'] at h3
    by_contra! hn
    have hf := ht _ ht' h3 hn (hz.trans (card_le_card (sdiff_subset_sdiff (Subset.refl _) htw)))
    apply e.not_filled (hl.restrict_small_cross hw (by omega)) p.live hb
    rwa [G.restrict_restrict htw]
  exact .inr (.inr (.inr (h.join_rooms (h.room (small h) ha)
    (h.swap.room (small h.swap) hc'))))

end Chroma.Frame
end

/- HouseChanges -/
section
/-! Reindex each possible ordered pair of remaining ports. The two neighbours
of the deleted port are then forced by the degrees. -/
namespace Chroma.House
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {s t : Table} {f : ℕ → V}
  {r : Row} {l : List ℕ} {x y : V}

def atIndex (l : List ℕ) (i : ℕ) := l[i]?.getD 0

def Renames (s t : Table) (l : List ℕ) : Prop :=
  s.length = t.length ∧ (range t.length).image (atIndex l) = range s.length ∧
  ∀ i < t.length, (typed t i).image (atIndex l) = typed s (atIndex l i)

theorem rename (h : G.Models s f) (he : Renames s t l) :
    G.Models t (f ∘ atIndex l) := by
  have hv : G.verts = (range t.length).image (f ∘ atIndex l) := by
    rw [← image_image,he.2.1,h.verts]
  refine ⟨hv,card_image_iff.mp ?_,?_⟩
  · rw [← hv,Frame.Has.verts_card (show G.Has s from ⟨f,h⟩),card_range,he.1]
  intro i hi
  have hi' := mem_image_of_mem (atIndex l) (mem_range.mpr hi)
  rw [he.2.1,mem_range] at hi'
  rw [Function.comp_apply,h.nb _ hi',← he.2.2 i hi,image_image]

def Row.Sound (r : Row) : Prop :=
  WellFormed r.s ∧ r.c < r.s.length ∧ r.e < r.s.length ∧
  r.p < r.s.length ∧ r.q < r.s.length ∧ r.p ≠ r.q ∧
  ∀ i < r.s.length, (typed r.s i).card + (if i = r.p ∨ i = r.q then 1 else 0) =
    if i = r.c ∨ i = r.e then 2 else 3

theorem sound : ∀ r ∈ rows, r.Sound := by
  unfold Row.Sound WellFormed
  decide +kernel

private def changes : List (Table × List (Row × List ℕ)) := [
  (sixTheta, [(a23,[4,5,0,1,2,3]),
    (a24,[4,5,0,1,2,3]),
    (a25,[4,5,0,1,2,3]),
    (a23,[5,4,1,0,3,2]),
    (a25,[5,4,1,0,3,2]),
    (a24,[5,4,1,0,3,2]),
    (a24,[4,5,2,3,0,1]),
    (a25,[4,5,2,3,0,1]),
    (a23,[4,5,2,3,0,1]),
    (a25,[5,4,3,2,1,0]),
    (a24,[5,4,3,2,1,0]),
    (a23,[5,4,3,2,1,0])]),
  (eightQuad, [(q45,[4,5,6,7,0,1,2,3]),
    (q45,[6,7,4,5,0,2,1,3]),
    (q47,[4,5,6,7,0,1,2,3]),
    (q45,[4,5,7,6,1,0,3,2]),
    (q47,[4,5,7,6,1,0,3,2]),
    (q45,[7,6,4,5,1,3,0,2]),
    (q45,[6,7,5,4,2,0,3,1]),
    (q47,[5,4,6,7,2,3,0,1]),
    (q45,[5,4,6,7,2,3,0,1]),
    (q47,[5,4,7,6,3,2,1,0]),
    (q45,[7,6,5,4,3,1,2,0]),
    (q45,[5,4,7,6,3,2,1,0])]),
  (tenTwin, [(d67,[4,5,6,7,8,9,0,1,2,3]),
    (d68,[4,5,6,7,8,9,0,1,2,3]),
    (d69,[4,5,6,7,8,9,0,1,2,3]),
    (d67,[6,5,4,7,8,9,1,0,2,3]),
    (d68,[6,5,4,7,8,9,1,0,2,3]),
    (d69,[6,5,4,7,8,9,1,0,2,3]),
    (d86,[4,5,6,7,8,9,0,1,2,3]),
    (d86,[6,5,4,7,8,9,1,0,2,3]),
    (d89,[4,5,6,7,8,9,0,1,2,3]),
    (d96,[4,5,6,7,8,9,0,1,2,3]),
    (d96,[6,5,4,7,8,9,1,0,2,3]),
    (d98,[4,5,6,7,8,9,0,1,2,3])]),
  (pt, [(pt02,[0,1,2,3]),
    (pt02,[0,1,3,2]),
    (pt20,[0,1,2,3]),
    (pt20,[0,1,3,2])]),
  (tt, [(tt12,[0,1,2,3,4,5]),
    (tt14,[0,1,2,3,4,5]),
    (tt14,[0,1,2,3,5,4]),
    (tt12,[0,2,1,3,4,5]),
    (tt14,[0,2,1,3,4,5]),
    (tt14,[0,2,1,3,5,4]),
    (tt14,[3,4,5,0,1,2]),
    (tt14,[3,4,5,0,2,1]),
    (tt12,[3,4,5,0,1,2]),
    (tt14,[3,5,4,0,1,2]),
    (tt14,[3,5,4,0,2,1]),
    (tt12,[3,5,4,0,1,2])])]

private def Eligible (s : Table) (i j : ℕ) : Prop :=
  i ≠ j ∧ (typed s i).card ≤ 2 ∧ (typed s j).card ≤ 2 ∧
  ∀ k < s.length, (typed s k).card ≤ 1 → k = i ∨ k = j

private instance {i j : ℕ} : Decidable (Eligible s i j) := by
  unfold Eligible
  infer_instance

private theorem all_typed : ∀ z ∈ changes, WellFormed z.1 := by
  unfold WellFormed
  decide +kernel

private theorem all_changes : ∀ z ∈ changes,
    ∀ p ∈ z.2, p.1 ∈ rows ∧ Renames z.1 p.1.s p.2 := by
  unfold Renames
  decide +kernel

private theorem all_pairs : ∀ z ∈ changes, ∀ i j : Fin z.1.length, Eligible z.1 i.val j.val →
      (i.val,j.val) ∈ z.2.map fun p => (atIndex p.2 p.1.c,atIndex p.2 p.1.e) := by
  decide +kernel

private theorem has_changes (h : G.FourRoom) (hn : 4 ≤ G.verts.card) :
    ∃ z ∈ changes, G.Has z.1 := by
  suffices ∃ s ∈ changes.map Prod.fst, G.Has s by
    obtain ⟨s,hs,hg⟩ := this
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hs
    exact ⟨z,hz,hg⟩
  rcases h with h|h|h|h|h|h
  · exact ⟨sixTheta,by decide,h⟩
  · exact ⟨eightQuad,by decide,h⟩
  · exact ⟨tenTwin,by decide,h⟩
  · rw [h.verts_card] at hn
    exact False.elim ((by decide : ¬ 4 ≤ pp.length) hn)
  · exact ⟨pt,by decide,h⟩
  · exact ⟨tt,by decide,h⟩

theorem canonical (h : G.FourRoom) (hn : 4 ≤ G.verts.card)
    (hx : x ∈ G.verts) (hy : y ∈ G.verts) (hne : x ≠ y)
    (ha : (G.nb x).card ≤ 2) (hb : (G.nb y).card ≤ 2)
    (hd : ∀ z ∈ G.verts, (G.nb z).card ≤ 1 → z = x ∨ z = y) :
    ∃ r ∈ rows, ∃ f, G.Models r.s f ∧ f r.c = x ∧ f r.e = y := by
  obtain ⟨z,hz,f,hf⟩ := has_changes h hn
  have hw := all_typed z hz
  have ht := all_changes z hz
  have hc := all_pairs z hz
  rw [hf.verts] at hx hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have ei := mem_range.mp hi
  have ej := mem_range.mp hj
  rw [hf.nb i ei,hf.copy.card ei hw] at ha
  rw [hf.nb j ej,hf.copy.card ej hw] at hb
  have he : Eligible z.1 i j := by
    refine ⟨fun e => hne (congrArg f e),ha,hb,fun k hk h₁ => ?_⟩
    have hm := mem_range.mpr hk
    have hv : f k ∈ G.verts := hf.copy.verts (mem_image_of_mem f hm)
    have hd' : (G.nb (f k)).card ≤ 1 := by rw [hf.nb k hk,hf.copy.card hk hw]; exact h₁
    exact (hd _ hv hd').imp (hf.inj hm hi) (hf.inj hm hj)
  obtain ⟨p,hp,hh⟩ := List.mem_map.mp (hc ⟨i,ei⟩ ⟨j,ej⟩ he)
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hh
  obtain ⟨hr,hr'⟩ := ht p hp
  exact ⟨p.1,hr,_,rename hf hr',congrArg f h₁,congrArg f h₂⟩

end Chroma.House
end

/- HouseRecovery -/
section
/-! After a port is removed, degrees one and two record the lost edges.
The two surviving ports are distinguished before the missing one is restored. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}
  {a b : Fin 3 → V} {f : ℕ → V} {r : House.Row} {x d : V}

structure Restores (G : Frame V) (S : Finset V) (a : Fin 3 → V)
    (r : House.Row) (f : ℕ → V) : Prop where
  row : r ∈ House.rows
  model : (G.restrict (S.erase (a 1))).Models r.s f
  left : f r.c = a 0
  right : f r.e = a 2
  tips : (G.restrict S).nb (a 1) = {f r.p,f r.q}

theorem restrict_erase_nb (G : Frame V) (S : Finset V) (hx : x ≠ d) :
    (G.restrict (S.erase d)).nb x = ((G.restrict S).nb x).erase d := by
  ext y
  simp only [restrict_mem,mem_erase]
  tauto

theorem PortCut.house_cross (h : G.PortCut S a b) (i : Fin 3) :
    G.cross (S.erase (a i)) = 4 := by
  have he := G.cross_insert_balance ((erase_subset (a i) S).trans h.sub)
    (h.sub (h.left i)) (notMem_erase _ _)
  have ei : G.nb (a i) ∩ S.erase (a i) = (G.restrict S).nb (a i) := by
    rw [G.restrict_nb (h.left i)]
    ext y
    rw [mem_inter,mem_inter,mem_erase]
    exact ⟨fun m => ⟨m.1,m.2.2⟩,fun m => ⟨m.1,(G.ne m.1).symm,m.2⟩⟩
  rw [insert_erase (h.left i),h.count,ei,h.port_card,h.left3] at he
  omega

private theorem PortCut.house_degree (h : G.PortCut S a b) (hc : G.Cubic)
    (hx : x ∈ S.erase (a 1)) :
    ((G.restrict S).nb x).card = if x = a 0 ∨ x = a 2 then 2 else 3 := by
  obtain ⟨hne,hx⟩ := mem_erase.mp hx
  split
  next he =>
    rcases he with rfl|rfl
    · exact h.port_card 0
    · exact h.port_card 2
  next he =>
    apply h.full_else hc _ (mem_inter.mpr ⟨h.sub hx,hx⟩)
    intro i
    fin_cases i
    · exact fun e => he (.inl e)
    · exact hne
    · exact fun e => he (.inr e)

private theorem PortCut.survivors (h : G.PortCut S a b) (hc : G.Cubic)
    (hn : 5 ≤ S.card) (ht : (G.restrict (S.erase (a 1))).FourRoom) :
    ∃ r ∈ House.rows, ∃ f, (G.restrict (S.erase (a 1))).Models r.s f ∧
      f r.c = a 0 ∧ f r.e = a 2 := by
  have hv := G.restrict_verts ((erase_subset (a 1) S).trans h.sub)
  have hi : 4 ≤ (G.restrict (S.erase (a 1))).verts.card := by
    rw [hv,card_erase_of_mem (h.left 1)]
    omega
  have hv' (i : Fin 3) (hne : i ≠ 1) :
      a i ∈ (G.restrict (S.erase (a 1))).verts := by
    rw [hv]
    exact mem_erase.mpr ⟨h.injA.ne hne,h.left i⟩
  have hd (i : Fin 3) (hne : i ≠ 1) :
      ((G.restrict (S.erase (a 1))).nb (a i)).card ≤ 2 := by
    rw [G.restrict_erase_nb _ (h.injA.ne hne)]
    exact (card_le_card (erase_subset _ _)).trans (h.port_card i).le
  refine House.canonical ht hi (hv' 0 (by decide)) (hv' 2 (by decide))
    (h.injA.ne (by decide)) (hd 0 (by decide)) (hd 2 (by decide)) ?_
  intro z hz hd'
  rw [hv] at hz
  rw [G.restrict_erase_nb _ (mem_erase.mp hz).1] at hd'
  have he := h.house_degree hc hz
  by_contra he'
  rw [ite_eq_right he'] at he
  by_cases hm : a 1 ∈ (G.restrict S).nb z
  · rw [card_erase_of_mem hm] at hd'
    omega
  rw [erase_eq_of_notMem hm] at hd'
  omega

private theorem PortCut.tips_of_row (h : G.PortCut S a b) (hc : G.Cubic)
    (hr : r ∈ House.rows) (hm : (G.restrict (S.erase (a 1))).Models r.s f)
    (hl : f r.c = a 0) (he : f r.e = a 2) :
    (G.restrict S).nb (a 1) = {f r.p,f r.q} := by
  obtain ⟨hw,hc',he',hp,hq,hne,hs⟩ := House.sound r hr
  have hf {i j : ℕ} (hi : i < r.s.length) (hj : j < r.s.length) :
      f i = f j ↔ i = j :=
    ⟨hm.inj (mem_range.mpr hi) (mem_range.mpr hj),congrArg f⟩
  have htip (i : ℕ) (hi : i < r.s.length) (hit : i = r.p ∨ i = r.q) :
      f i ∈ (G.restrict S).nb (a 1) := by
    have hx : f i ∈ S.erase (a 1) :=
      (mem_inter.mp (hm.copy.verts (mem_image_of_mem f (mem_range.mpr hi)))).2
    have hd := h.house_degree hc hx
    simp only [← hl,← he,hf hi hc',hf hi he'] at hd
    have hs' := hs i hi
    rw [ite_eq_left hit,← hd] at hs'
    have ht := hm.nb i hi
    rw [G.restrict_erase_nb _ (mem_erase.mp hx).1] at ht
    apply (G.restrict S).symm
    by_contra hn
    rw [erase_eq_of_notMem hn] at ht
    rw [ht,hm.copy.card hi hw] at hs'
    omega
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset (htip _ hp (.inl rfl)) (singleton_subset_iff.mpr (htip _ hq (.inr rfl)))
  · rw [h.port_card,card_pair (fun e => hne ((hf hp hq).mp e))]

theorem PortCut.restores_of_room (h : G.PortCut S a b) (hc : G.Cubic)
    (hn : 5 ≤ S.card) (ht : (G.restrict (S.erase (a 1))).FourRoom) :
    ∃ r f, G.Restores S a r f := by
  obtain ⟨r,hr,f,hm,hl,he⟩ := h.survivors hc hn ht
  exact ⟨r,f,hr,hm,hl,he,h.tips_of_row hc hr hm hl he⟩

theorem PortCut.restores_of_bad (h : G.PortCut S a b) (hc : G.Cubic) (hl : G.Linked 3)
    (kc : G.Below)
    (ht : ∀ T ⊆ G.verts, G.cross T = 3 → 5 ≤ T.card → 5 ≤ (G.verts \ T).card →
      (G.restrict T).Filled)
    (hs : 5 ≤ S.card) (hz : 5 ≤ (G.verts \ S).card)
    (hb : ¬ (G.restrict (S.erase (a 1))).Filled) : ∃ r f, G.Restores S a r f := by
  apply h.restores_of_room hc hs
  apply hl.four_room kc hc ht ((erase_subset _ _).trans h.sub) _ (h.house_cross 1) hb
  exact hz.trans (card_le_card (sdiff_subset_sdiff (Subset.refl _) (erase_subset _ _)))

end Chroma.Frame
end

/- HouseShore -/
section
/-! The restored shore carries the prescribed numbering of the three ports. -/
namespace Chroma.Frame
open Finset House
variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}
  {a b : Fin 3 → V} {r : House.Row} {f : ℕ → V} {i j : ℕ}

theorem Restores.loc (e : G.Restores S a r f) (hi : i < r.s.length) :
    f i ∈ S.erase (a 1) :=
  (mem_inter.mp (e.model.copy.verts (mem_image_of_mem f (mem_range.mpr hi)))).2

theorem Restores.label (e : G.Restores S a r f) (hi : i < r.s.length) (hj : j < r.s.length) :
    f i = f j ↔ i = j :=
  ⟨e.model.inj (mem_range.mpr hi) (mem_range.mpr hj),congrArg f⟩

theorem Restores.nb_iff (e : G.Restores S a r f) (hi : i < r.s.length) (y : V) :
    y ∈ (G.restrict S).nb (f i) ↔ y ∈ (G.restrict (S.erase (a 1))).nb (f i) ∨
      (i = r.p ∨ i = r.q) ∧ y = a 1 := by
  obtain ⟨_,_,_,hp,hq,_,_⟩ := sound r e.row
  have ht : a 1 ∈ (G.restrict S).nb (f i) ↔ i = r.p ∨ i = r.q := by
    rw [(G.restrict S).mem_swap,e.tips,mem_insert,mem_singleton,e.label hi hp,e.label hi hq]
  rw [G.restrict_erase_nb S (mem_erase.mp (e.loc hi)).1,mem_erase]
  by_cases hy : y = a 1
  · subst y
    simp [ht]
  · simp [hy]

theorem Restores.shore (e : G.Restores S a r f) (h : G.PortCut S a b) :
    ∃ g, (G.restrict S).Models r.shore g ∧ g ∘ r.ports = a := by
  obtain ⟨hw,hc,he,hp,hq,_,_⟩ := sound r e.row
  let u : ℕ → V := fun _ => a 1
  refine ⟨joined r.s.length f u,?_,?_⟩
  · have hv := G.restrict_verts ((erase_subset (a 1) S).trans h.sub)
    refine patch_model (extra := r.toTip r.s.length) (t := [[r.p,r.q]]) e.model hw ?_ ?_ ?_ ?_
    · change _ = _ ∪ (range 1).image u
      rw [G.restrict_verts h.sub,hv,show range 1 = {0} by decide,image_singleton,
        union_singleton,insert_erase (h.left 1)]
    · have ht := Has.verts_card (show (G.restrict (S.erase (a 1))).Has r.s from ⟨f,e.model⟩)
      rw [hv] at ht
      rw [G.restrict_verts h.sub,← ht]
      exact (card_erase_add_one (h.left 1)).symm
    · intro i hi
      ext y
      rw [e.nb_iff hi,mem_union]
      simp only [Row.toTip,List.toFinset_append,image_union,mem_union,mem_pin,joined_at,u]
      tauto
    · intro j hj
      change j < 1 at hj
      have : j = 0 := by omega
      subst j
      have ht : typed [[r.p,r.q]] 0 = {r.p,r.q} := by simp [typed]
      rw [ht,image_insert,image_singleton,joined_old hp,joined_old hq]
      exact e.tips
  funext i
  fin_cases i
  · exact (joined_old hc).trans e.left
  · exact joined_at r.s.length f u
  · exact (joined_old he).trans e.right

theorem PortCut.restored_shore (h : G.PortCut S a b) (hc : G.Cubic) (hl : G.Linked 3)
    (kc : G.Below)
    (ht : ∀ T ⊆ G.verts, G.cross T = 3 → 5 ≤ T.card → 5 ≤ (G.verts \ T).card →
      (G.restrict T).Filled)
    (hs : 5 ≤ S.card) (hz : 5 ≤ (G.verts \ S).card)
    (hb : ¬ (G.restrict (S.erase (a 1))).Filled) :
    ∃ r ∈ rows, ∃ g, (G.restrict S).Models r.shore g ∧ g ∘ r.ports = a := by
  obtain ⟨r,f,e⟩ := h.restores_of_bad hc hl kc ht hs hz hb
  exact ⟨r,e.row,e.shore h⟩

end Chroma.Frame
end

/- HouseWhole -/
section
/-! Insert the opposite five-vertex house, then the deleted port. -/
namespace Chroma.Frame
open Finset House
variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}
  {a b : Fin 3 → V} {r : House.Row} {f g : ℕ → V} {i : ℕ}

private def houseTail (g : ℕ → V) (d : V) (i : ℕ) := if i = 5 then d else g i

private theorem Restores.outer (e : G.Restores S a r f) (h : G.PortCut S a b)
    (hi : i < r.s.length) (y : V) :
    y ∈ G.nb (f i) ↔ y ∈ (G.restrict S).nb (f i) ∨
      (i = r.c ∧ y = b 0) ∨ (i = r.e ∧ y = b 2) := by
  obtain ⟨_,hc,he,_,_,_,_⟩ := sound r e.row
  obtain ⟨hn,hs⟩ := mem_erase.mp (e.loc hi)
  have ec : f i = a 0 ↔ i = r.c := by rw [← e.left,e.label hi hc]
  have ee : f i = a 2 ↔ i = r.e := by rw [← e.right,e.label hi he]
  constructor
  · intro hy
    by_cases hy' : y ∈ S
    · exact .inl (G.restrict_mem.mpr ⟨hs,hy,hy'⟩)
    obtain ⟨j,hj,rfl⟩ := h.only hs hy hy'
    fin_cases j
    · exact .inr (.inl ⟨ec.mp hj,rfl⟩)
    · exact (hn hj).elim
    · exact .inr (.inr ⟨ee.mp hj,rfl⟩)
  · rintro (hy|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact G.restrict_sub S _ hy
    · rw [e.left]; exact h.adj 0
    · rw [e.right]; exact h.adj 2

private theorem Restores.whole_old (e : G.Restores S a r f) (h : G.PortCut S a b)
    (hb : g ∘ ![2,3,4] = b) (i : ℕ) (hi : i < r.s.length) :
    G.nb (f i) = (G.restrict (S.erase (a 1))).nb (f i) ∪
      (r.out i).toFinset.image (joined r.s.length f (houseTail g (a 1))) := by
  have h₂ : houseTail g (a 1) 2 = b 0 := congrFun hb 0
  have h₄ : houseTail g (a 1) 4 = b 2 := congrFun hb 2
  have h₅ : houseTail g (a 1) 5 = a 1 := rfl
  ext y
  rw [e.outer h hi,e.nb_iff hi,mem_union]
  simp only [Row.out,Row.toTip,List.toFinset_append,image_union,mem_union,
    mem_pin,joined_new,h₂,h₄,h₅]
  tauto

private theorem Restores.whole_new (e : G.Restores S a r f) (h : G.PortCut S a b)
    (hg : (G.restrict (G.verts \ S)).Models home g) (hb : g ∘ ![2,3,4] = b)
    (j : ℕ) (hj : j < r.rest.length) :
    G.nb (houseTail g (a 1) j) =
      (typed r.rest j).image (joined r.s.length f (houseTail g (a 1))) := by
  have hw : WellFormed home := by unfold WellFormed; decide
  have inn (i : ℕ) (hi : i < home.length) (hd : (typed home i).card = 3) :
      G.nb (g i) = (typed home i).image g := by
    rw [← G.restrict_full (x := g i) (S := G.verts \ S) (by
      rw [hg.nb i hi,hg.copy.card hi hw,hd]),hg.nb i hi]
  have out (i : Fin 3) (k : ℕ) (hk : k < home.length) (he : g k = b i) :
      G.nb (g k) = insert (a i) ((typed home k).image g) := by
    rw [← hg.nb k hk,he,h.swap.port_nb]
  obtain ⟨_,hc,he,hp,hq,_,_⟩ := sound r e.row
  change j < 6 at hj
  interval_cases j
  · change G.nb (g 0) = _
    rw [inn 0 (by decide) (by decide)]
    simp [typed,home,Row.rest,joined_new,houseTail]
  · change G.nb (g 1) = _
    rw [inn 1 (by decide) (by decide)]
    simp [typed,home,Row.rest,joined_new,joined_at,houseTail]
  · change G.nb (g 2) = _
    rw [out 0 2 (by decide) (congrFun hb 0)]
    ext y
    simp [typed,home,Row.rest,joined_new,joined_at,joined_old hc,e.left,houseTail]
    tauto
  · change G.nb (g 3) = _
    rw [out 1 3 (by decide) (congrFun hb 1)]
    ext y
    simp [typed,home,Row.rest,joined_new,houseTail]
    tauto
  · change G.nb (g 4) = _
    rw [out 2 4 (by decide) (congrFun hb 2)]
    ext y
    simp [typed,home,Row.rest,joined_new,joined_at,joined_old he,e.right,houseTail]
    tauto
  · change G.nb (a 1) = _
    rw [h.port_nb 1,e.tips,← show g 3 = b 1 from congrFun hb 1]
    ext y
    simp [typed,Row.rest,joined_new,joined_old hp,joined_old hq,houseTail]
    tauto

theorem Restores.whole (e : G.Restores S a r f) (h : G.PortCut S a b)
    (hg : (G.restrict (G.verts \ S)).Models home g) (hb : g ∘ ![2,3,4] = b) :
    G.Has r.whole := by
  have hw := G.restrict_verts ((erase_subset (a 1) S).trans h.sub)
  have hz : (G.restrict (G.verts \ S)).verts = G.verts \ S := G.restrict_verts sdiff_subset
  refine ⟨_,patch_model e.model (sound r e.row).1 ?_ ?_ (e.whole_old h hb) (e.whole_new h hg hb)⟩
  · have hv : (range r.rest.length).image (houseTail g (a 1)) =
        insert (a 1) (G.verts \ S) := by
      change (range 6).image _ = _
      rw [← hz,hg.verts,show range home.length = {0,1,2,3,4} by decide,
        show range 6 = {5,0,1,2,3,4} by decide]
      simp only [image_insert,image_singleton]
      rfl
    rw [hw,hv,union_insert,← insert_union,insert_erase (h.left 1),union_sdiff_of_subset h.sub]
  · have hc := Has.verts_card (show (G.restrict (S.erase (a 1))).Has r.s from ⟨f,e.model⟩)
    have ht := Has.verts_card (show (G.restrict (G.verts \ S)).Has home from ⟨g,hg⟩)
    rw [hw] at hc
    rw [hz] at ht
    change (G.verts \ S).card = 5 at ht
    change G.verts.card = r.s.length + 6
    have := card_sdiff_add_card_eq_card h.sub
    have := card_erase_add_one (h.left 1)
    omega

theorem PortCut.restored_whole (h : G.PortCut S a b) (hc : G.Cubic) (hl : G.Linked 3)
    (kc : G.Below)
    (ht : ∀ T ⊆ G.verts, G.cross T = 3 → 5 ≤ T.card → 5 ≤ (G.verts \ T).card →
      (G.restrict T).Filled)
    (hs : 5 ≤ S.card) (hz : 5 ≤ (G.verts \ S).card)
    (hb : ¬ (G.restrict (S.erase (a 1))).Filled)
    (hg : (G.restrict (G.verts \ S)).Models home g) (he : g ∘ ![2,3,4] = b) :
    ∃ r ∈ rows, G.Has r.whole := by
  obtain ⟨r,f,e⟩ := h.restores_of_bad hc hl kc ht hs hz hb
  exact ⟨r,e.row,e.whole h hg he⟩

end Chroma.Frame
end

/- HouseSpecial -/
section
/-! Two exceptional restorations are the house. The remaining one
contains an induced set of boundary two. -/
namespace Chroma.House
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {f : ℕ → V} {s : Table}

theorem home_of_pt (hm : G.Models pt02.shore f) : G.Has home := by
  have he : Renames pt02.shore home [1,3,2,4,0] := by unfold Renames; decide +kernel
  exact ⟨_,rename hm he⟩

theorem model_boundary (hm : G.Models s f) (hw : WellFormed s)
    {U : Finset ℕ} (hu : U ⊆ range s.length) :
    G.boundary (U.image f) = ∑ i ∈ U, (3 - (typed s i ∩ U).card) := by
  have hf : Set.InjOn f (↑U : Set ℕ) := hm.inj.mono hu
  rw [Frame.boundary,sum_image hf]
  refine sum_congr rfl fun i hi => ?_
  have hl := mem_range.mp (hu hi)
  have he : (typed s i).image f ∩ U.image f = (typed s i ∩ U).image f := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,hy⟩ := mem_inter.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨k,hk,he⟩ := mem_image.mp hy
      obtain rfl := hm.inj (hu hk) (hw _ hl hj) he
      exact mem_image_of_mem f (mem_inter.mpr ⟨hj,hk⟩)
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact mem_inter.mpr ⟨mem_image_of_mem f (mem_inter.mp hj).1,
        mem_image_of_mem f (mem_inter.mp hj).2⟩
  have hj : Set.InjOn f (↑(typed s i ∩ U) : Set ℕ) := hf.mono inter_subset_right
  rw [hm.nb i hl,he,card_image_of_injOn hj]

theorem no_tt12 (h : G.P3) (hm : G.Models tt12.shore f) : False := by
  let U : Finset ℕ := {3,4,5,6}
  have hw : WellFormed tt12.shore := by unfold WellFormed; decide +kernel
  have hu : U ⊆ range tt12.shore.length := by decide
  have hs : U.image f ⊂ G.verts := by
    rw [hm.verts]
    refine ⟨image_subset_image hu,fun e => ?_⟩
    have hc := (card_le_card e).trans card_image_le
    rw [card_image_of_injOn hm.inj,card_range] at hc
    exact (by decide : ¬ tt12.shore.length ≤ U.card) hc
  have h3 := h _ hs ⟨f 3,mem_image_of_mem f (by decide : 3 ∈ U)⟩
  have h2 : ∑ i ∈ U, (3 - (typed tt12.shore i ∩ U).card) = 2 := by decide +kernel
  rw [model_boundary hm hw hu,h2] at h3
  exact (by decide : ¬ 3 ≤ (2 : ℕ)) h3

end Chroma.House

namespace Chroma.Frame.PortCut
open Finset House
variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}
  {a b : Fin 3 → V} {g : ℕ → V}

theorem home_numbering (h : G.PortCut S a b) (hg : (G.restrict S).Models home g) :
    ∃ σ : Equiv.Perm (Fin 3), g ∘ ![2,3,4] = a ∘ σ := by
  have hw : WellFormed home := by unfold WellFormed; decide
  have hl : ∀ k < home.length, (typed home k).card = 2 → k = 2 ∨ k = 3 ∨ k = 4 := by
    decide
  have pos (i : Fin 3) : ∃ j : Fin 3, (g ∘ ![2,3,4]) j = a i := by
    have hv : a i ∈ (G.restrict S).verts := mem_inter.mpr ⟨h.sub (h.left i),h.left i⟩
    rw [hg.verts] at hv
    obtain ⟨k,hk,he⟩ := mem_image.mp hv
    have hk' := mem_range.mp hk
    have hd := h.port_card i
    rw [← he,hg.nb k hk',hg.copy.card hk' hw] at hd
    rcases hl k hk' hd with rfl|rfl|rfl
    · exact ⟨0,he⟩
    · exact ⟨1,he⟩
    · exact ⟨2,he⟩
  choose t ht using pos
  have inj : Function.Injective t := fun i j he => h.injA
    ((ht i).symm.trans ((congrArg (g ∘ ![2,3,4]) he).trans (ht j)))
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective t (Finite.injective_iff_bijective.mp inj)
  refine ⟨σ.symm,?_⟩
  funext j
  have hj : (g ∘ ![2,3,4]) (σ (σ.symm j)) = a (σ.symm j) := ht _
  rwa [Equiv.apply_symm_apply] at hj

end Chroma.Frame.PortCut
end

/- HouseResult -/
section
/-! A large three-edge cut has no house shore. Every port may be removed
leaving a filled shore, hence all three middle constraints are met. -/
namespace Chroma.Frame.PortCut
open Finset House
variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}
  {a b : Fin 3 → V}

theorem not_home (h : G.PortCut S a b) (hc : G.Cubic) (hl : G.Linked 3)
    (least : G.Least) (kc : G.Below) (hs : 5 ≤ S.card) (hz : 5 ≤ (G.verts \ S).card) :
    ¬ (G.restrict S).Has home := by
  rintro ⟨g,hg⟩
  obtain ⟨σ,he⟩ := h.home_numbering hg
  have opposite := (h.reindex σ).swap
  have hs' : 5 ≤ (G.verts \ (G.verts \ S)).card := by
    rwa [Finset.sdiff_sdiff_eq_self h.sub]
  have hg' : (G.restrict (G.verts \ (G.verts \ S))).Models home g := by
    rwa [Finset.sdiff_sdiff_eq_self h.sub]
  apply least.bad
  by_cases hf : (G.restrict ((G.verts \ S).erase ((b ∘ σ) 1))).Filled
  · obtain ⟨p,ho,hp⟩ := opposite.middle_of_filled_erase 1 hf
    have hv := cover_middle hg'
    rw [he] at hv
    exact (opposite.fill_of_covers (Q := fun p => p.Middle 1) ho hp hv).paint
  obtain ⟨r,hr,hm⟩ := opposite.restored_whole hc hl kc (least.filled_three hc hl)
    hz hs' hf hg' he
  exact paint_whole hr hm

private theorem filled_erase_one (h : G.PortCut S a b) (hc : G.Cubic) (hl : G.Linked 3)
    (least : G.Least) (kc : G.Below) (hs : 5 ≤ S.card) (hz : 5 ≤ (G.verts \ S).card) :
    (G.restrict (S.erase (a 1))).Filled := by
  by_contra hb
  obtain ⟨r,hr,g,hm,he⟩ := h.restored_shore hc hl kc (least.filled_three hc hl) hs hz hb
  rcases cover_point hr hm with hp|rfl|rfl|rfl
  · rw [he] at hp
    exact (h.replacements hc hl least hs hz).not_point hp
  · exact h.not_home hc hl least kc hs hz (home_of_pt hm)
  · exact h.not_home hc hl least kc hs hz (home_of_pt hm)
  · exact no_tt12 (hl.p3_of_three.restrict h.sub) hm

theorem all_erased (h : G.PortCut S a b) (hc : G.Cubic) (hl : G.Linked 3)
    (least : G.Least) (kc : G.Below) (hs : 5 ≤ S.card) (hz : 5 ≤ (G.verts \ S).card) :
    ∀ i, (G.restrict (S.erase (a i))).Filled := by
  intro i
  have he := (h.reindex (Equiv.swap 1 i)).filled_erase_one hc hl least kc hs hz
  simpa only [Function.comp_apply,Equiv.swap_apply_left] using he

theorem all_middle (h : G.PortCut S a b) (hc : G.Cubic) (hl : G.Linked 3)
    (least : G.Least) (kc : G.Below) (hs : 5 ≤ S.card) (hz : 5 ≤ (G.verts \ S).card) :
    ∀ i, ∃ p, (G.restrict S).Offers a p ∧ p.Middle i :=
  fun i => h.middle_of_filled_erase i (h.all_erased hc hl least kc hs hz i)

end Chroma.Frame.PortCut
end

/- IrisSmall -/
section
/-! A bad three-hole shore facing at least two vertices can only be a
single vertex or a triangle. This needs no classification of marked blocks. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}
    {a b : Fin 3 → V}

namespace PortCut

theorem ports_span (h : G.PortCut S a b) (hs : S.card ≤ 3) :
    S = univ.image a := by
  symm
  refine eq_of_subset_of_card_le (image_subset_iff.mpr (fun i _ => h.left i)) ?_
  rw [card_image_of_injective _ h.injA,card_univ,Fintype.card_fin]
  exact hs

theorem ports_adjacent (h : G.PortCut S a b) (hs : S.card ≤ 3)
    {i j : Fin 3} (hne : j ≠ i) : a j ∈ (G.restrict S).nb (a i) := by
  have he : (G.restrict S).nb (a i) = S.erase (a i) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      exact mem_erase.mpr ⟨((G.restrict S).ne hx).symm,(G.restrict_mem.mp hx).2.2⟩
    rw [card_erase_of_mem (h.left i), h.port_card]
    omega
  exact he.symm ▸ mem_erase.mpr ⟨h.injA.ne hne,h.left j⟩

theorem small_triangle (h : G.PortCut S a b) (hs : S.card ≤ 3) :
    (G.restrict S).Has threeRing := by
  have pair {i j k : Fin 3} (ji : j ≠ i) (ki : k ≠ i) (jk : j ≠ k) :
      (G.restrict S).nb (a i) = {a j,a k} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset_iff.mpr
      ⟨h.ports_adjacent hs ji,singleton_subset_iff.mpr (h.ports_adjacent hs ki)⟩) ?_
    rw [h.port_card,card_pair (h.injA.ne jk)]
  let f := fun i : ℕ => ([a 0,a 1,a 2][i]?).getD (a 0)
  have he : (G.restrict S).verts = (range threeRing.length).image f := by
    rw [G.restrict_verts h.sub,h.ports_span hs,show (univ : Finset (Fin 3)) = {0,1,2} by decide,
      show range threeRing.length = {0,1,2} by decide]
    simp only [image_insert,image_singleton]
    rfl
  refine ⟨f,he,card_image_iff.mp ?_,?_⟩
  · rw [← he,G.restrict_verts h.sub,h.ports_span hs,card_image_of_injective _ h.injA,
      card_univ,Fintype.card_fin,card_range]
    rfl
  intro i hi
  change i < 3 at hi
  interval_cases i
  · rw [show typed threeRing 0 = {1,2} by decide,image_insert,image_singleton]
    exact pair (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  · rw [show typed threeRing 1 = {0,2} by decide,image_insert,image_singleton]
    exact pair (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide)
  · rw [show typed threeRing 2 = {0,1} by decide,image_insert,image_singleton]
    exact pair (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)

end PortCut

theorem Least.three_small (least : G.Least) (hc : G.Cubic) (hl : G.Linked 3)
    (hs : S ⊆ G.verts) (he : G.cross S = 3) (ht : 2 ≤ (G.verts \ S).card)
    (hb : ¬ (G.restrict S).Filled) : S.card = 1 ∨ (G.restrict S).Has threeRing := by
  have hn : S.card ≠ 0 := by
    intro h
    rw [card_eq_zero.mp h, cross,sum_empty] at he
    contradiction
  by_cases h1 : S.card = 1
  · exact .inl h1
  obtain ⟨a,b,h⟩ := hl.portCut_three hc hs (by omega) ht he
  refine .inr (h.small_triangle ?_)
  by_contra! h4
  exact hb (h.point_filled hc hl least h4 ht).2

end Chroma.Frame
end

/- IrisAny -/
section
/-! Even the two small possible completions of the seven-vertex
fragment cannot occur in a least cubic obstruction. -/
namespace Chroma.Frame
open Finset SevenExtension
variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V} {f : ℕ → V}

private theorem prism_small (least : G.Least) (hc : G.Cubic) (hl : G.Linked 3)
    (m : G.Copy prismSeven f) (he : G.verts.card = 8 ∨ G.verts.card = 10) : False := by
  let T := (range 7).image f
  have hT : T.card = 7 := m.size
  have sub : T ⊆ G.verts := m.verts
  have hc' := card_sdiff_add_card_eq_card sub
  obtain ⟨hcut,model⟩ := m.induced_three hl (by unfold WellFormed; decide +kernel)
    (by decide) (by change 7 < G.verts.card; omega) (by decide +kernel)
  have other (i : Fin 3) : ∃ y ∈ G.verts \ T, y ∈ G.nb (f (port i)) := by
    have hi := (ports.1 i).1
    have hx : f (port i) ∈ T := mem_image_of_mem f (mem_range.mpr hi)
    have hd : (G.nb (f (port i)) ∩ T).card = 2 := by
      rw [← G.restrict_nb hx]
      change ((G.restrict ((range prismSeven.length).image f)).nb (f (port i))).card = 2
      rw [model.nb _ hi,model.copy.card hi (by unfold WellFormed; decide +kernel)]
      exact (ports.1 i).2
    have ha := card_sdiff_add_card_inter (G.nb (f (port i))) T
    rw [hc _ (sub hx),hd] at ha
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (G.nb (f (port i)) \ T).card by omega)
    obtain ⟨hadj,hout⟩ := mem_sdiff.mp hy
    exact ⟨y,mem_sdiff.mpr ⟨G.sub hadj,hout⟩,hadj⟩
  rcases he with h8|h10
  · obtain ⟨z,hz⟩ := card_eq_one.mp (show (G.verts \ T).card = 1 by omega)
    apply least.bad
    apply one_color
    refine extend m false (fun _ => z) h8 ?_ ?_ (fun _ _ => rfl)
      (fun h => ((by decide : false ≠ true) h).elim)
    · change G.verts \ T = _
      rw [hz]
      ext x
      rw [mem_singleton,mem_image]
      exact ⟨fun h => ⟨0,mem_univ _,h.symm⟩,fun ⟨_,_,h⟩ => h.symm⟩
    · intro i
      obtain ⟨y,hy,ha⟩ := other i
      rw [hz,mem_singleton] at hy
      exact hy ▸ ha
  have ht : (G.verts \ T).card = 3 := by omega
  obtain ⟨a,b,h⟩ := hl.portCut_three hc sub (by omega) (by omega) hcut
  have locate (i) : ∃ j, f (port i) = a j := by
    obtain ⟨y,hy,ha⟩ := other i
    obtain ⟨j,hj,_⟩ := h.only (mem_image_of_mem f (mem_range.mpr (ports.1 i).1)) ha
      (mem_sdiff.mp hy).2
    exact ⟨j,hj⟩
  choose u hu using locate
  have hi : Function.Injective u := by
    intro i j h
    apply ports.2
    exact m.inj (mem_range.mpr (ports.1 i).1) (mem_range.mpr (ports.1 j).1)
      ((hu i).trans ((congrArg a h).trans (hu j).symm))
  let σ := Equiv.ofBijective u (Finite.injective_iff_bijective.mp hi)
  have e : G.PortCut T (f ∘ port) (b ∘ σ) := by
    rw [show f ∘ port = a ∘ σ from funext hu]
    exact h.reindex σ
  have hbad : G.Has tenB := by
    refine extend m true (b ∘ σ) h10 (e.swap.ports_span ht.le) e.adj ?_ ?_
    · exact fun h => ((by decide : true ≠ false) h).elim
    · exact fun _ i j h => G.restrict_sub _ _ (e.swap.ports_adjacent ht.le h.symm)
  obtain ⟨d,hd⟩ := hbad
  exact least.clear tenB (by decide) d hd.copy

theorem Least.no_seven (least : G.Least) (hc : G.Cubic) (hl : G.Linked 3)
    (m : G.Copy prismSeven f) : False := by
  by_cases hn : 11 ≤ G.verts.card
  · exact least.no_prism_seven hc hl hn m
  have h2 : G.Linked 2 := fun T ht hh => le_trans (by decide : 2 ≤ 3) (hl T ht hh)
  have he := h2.even_joints
  have hv : G.joints = G.verts := filter_eq_self.mpr hc
  rw [hv,Nat.even_iff] at he
  have hs : 7 ≤ G.verts.card := m.size.ge.trans (card_le_card m.verts)
  exact prism_small least hc hl m (by omega)

theorem Least.no_rung_any (least : G.Least) (hc : G.Cubic) (hl : G.Linked 3)
    (R : (G.restrict S).Routes) : ¬ Board.Among R Board.prism Board.prismIndex Board.rung := by
  intro h
  obtain ⟨_,hm⟩ := h.rung_copy
  exact least.no_seven hc hl hm.lift_restrict

end Chroma.Frame
end

/- QuadCoreList -/
section
namespace Chroma.Board
open Finset Quad

/-- The complete list of loopless bridgeless cubic cores on at most eight joints. -/
theorem quad_core {V : Type} [DecidableEq V] {G : Frame V}
    (R : G.Routes) (hl : G.Linked 2) (hj : G.joints.Nonempty) (hn : G.joints.card ≤ 8) :
    ∃ P ∈ quadCores, ∃ w, ({P with span := w} : Board).Occurs R := by
  obtain ⟨m,hm,v,hv⟩ := layout_exists R hj
  have he : G.joints.card = 2 ∨ G.joints.card = 4 ∨ G.joints.card = 6 ∨ G.joints.card = 8 := by
    have := card_pos.mpr hj
    have := Nat.even_iff.mp hl.even_joints
    omega
  have ha : ∃ xs, audit G.joints.card (grow G.joints.card (List.replicate G.joints.card 3)) xs =
      true := by
    rcases he with e|e|e|e <;> rw [e]
    · exact ⟨_,acceptedTwo⟩
    · exact ⟨_,acceptedFour⟩
    · exact ⟨_,acceptedSix⟩
    · exact ⟨_,acceptedEight⟩
  obtain ⟨_,ok⟩ := ha
  exact checked (R.stable hl) ok hm hv

end Chroma.Board
end

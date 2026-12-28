import Conjectures.ArxivProblems.FourHomogeneous.Part51
import Conjectures.ArxivProblems.FourHomogeneous.Part58
import Conjectures.ArxivProblems.FourHomogeneous.Part60

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- ATCage -/
section
namespace Chroma.Bare.Fan
open Finset Ten
variable {V : Type} [DecidableEq V] {G : Frame V} {c y : ℕ → V} {u v a b : V}

def label (c y : ℕ → V) (u v b : V) (p : ℕ × ℕ) : V :=
  if p.1 < 8 then (if p.2 = 0 then c p.1 else y p.1)
  else if p.1 = 8 then y 7 else if p.1 = 9 then u else if p.2 = 0 then v else b

private def onRing (i : ℕ) := (i,0)
private def onTip (i : ℕ) := if i = 7 then (8,0) else (i,1)

theorem cover : area c y u v b = panel.cells.image (label c y u v b) := by
  have e : panel.cells =
      insert (10,1) (insert (10,0) (insert (9,0)
        ((range 8).image onRing ∪ tips.image onTip))) := by decide +kernel
  have hr : ((range 8).image onRing).image (label c y u v b) = (range 8).image c := by
    rw [image_image]
    exact image_congr (fun i hi => by simp [label,onRing,mem_range.mp hi])
  have ht : (tips.image onTip).image (label c y u v b) = tips.image y := by
    rw [image_image]
    apply image_congr
    intro i hi
    by_cases he : i = 7
    · subst i
      rfl
    simp [label,onTip,he,tip_lt hi]
  rw [e,image_insert,image_insert,image_insert,image_union,hr,ht]
  rfl

private theorem cell_list : panel.cells =
    {(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),
      (1,1),(2,1),(4,1),(5,1),(10,1)} := by decide +kernel

private theorem rows (t : Scene G c y u v a b) (p : ℕ × ℕ) (hp : p ∈ panel.cells) :
    G.nb (label c y u v b p) ∩ area c y u v b =
      (panel.inner p.1 p.2).image (label c y u v b) := by
  rw [cell_list] at hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show panel.inner 0 0 = {(7,0),(1,0)} by decide +kernel,
      image_insert,image_singleton]
    exact t.ring_two (i := 0) (by decide) (by decide)
  · rw [show panel.inner 1 0 = {(0,0),(2,0),(1,1)} by decide +kernel,
      image_insert,image_insert,image_singleton]
    exact t.ring_three (i := 1) (by decide)
  · rw [show panel.inner 2 0 = {(1,0),(3,0),(2,1)} by decide +kernel,
      image_insert,image_insert,image_singleton]
    exact t.ring_three (i := 2) (by decide)
  · rw [show panel.inner 3 0 = {(2,0),(4,0)} by decide +kernel,
      image_insert,image_singleton]
    exact t.ring_two (i := 3) (by decide) (by decide)
  · rw [show panel.inner 4 0 = {(3,0),(5,0),(4,1)} by decide +kernel,
      image_insert,image_insert,image_singleton]
    exact t.ring_three (i := 4) (by decide)
  · rw [show panel.inner 5 0 = {(4,0),(6,0),(5,1)} by decide +kernel,
      image_insert,image_insert,image_singleton]
    exact t.ring_three (i := 5) (by decide)
  · rw [show panel.inner 6 0 = {(5,0),(7,0)} by decide +kernel,
      image_insert,image_singleton]
    exact t.ring_two (i := 6) (by decide) (by decide)
  · rw [show panel.inner 7 0 = {(6,0),(0,0),(8,0)} by decide +kernel,
      image_insert,image_insert,image_singleton]
    exact t.ring_three (i := 7) (by decide)
  · rw [show panel.inner 8 0 = {(7,0),(9,0),(10,0)} by decide +kernel,
      image_insert,image_insert,image_singleton]
    exact t.root_three
  · rw [show panel.inner 9 0 = {(8,0),(10,0)} by decide +kernel,
      image_insert,image_singleton]
    exact t.u_two
  · rw [show panel.inner 10 0 = {(8,0),(9,0),(10,1)} by decide +kernel,
      image_insert,image_insert,image_singleton]
    exact t.v_three
  · rw [show panel.inner 1 1 = {(1,0)} by decide +kernel,
      image_singleton]
    exact t.root_one (i := 1) (by decide) (by decide)
  · rw [show panel.inner 2 1 = {(2,0)} by decide +kernel,
      image_singleton]
    exact t.root_one (i := 2) (by decide) (by decide)
  · rw [show panel.inner 4 1 = {(4,0)} by decide +kernel,
      image_singleton]
    exact t.root_one (i := 4) (by decide) (by decide)
  · rw [show panel.inner 5 1 = {(5,0)} by decide +kernel,
      image_singleton]
    exact t.root_one (i := 5) (by decide) (by decide)
  · rw [show panel.inner 10 1 = {(10,0)} by decide +kernel,
      image_singleton]
    exact t.b_one

theorem Scene.cage (t : Scene G c y u v a b) :
    Cage G panel (area c y u v b) (label c y u v b) := by
  refine ⟨sound,t.area_sub,cover,card_image_iff.mp ?_,?_⟩
  · rw [← cover,t.area_card]
    decide +kernel
  exact fun i hi j hj => rows t (i,j) (CagePlace.cell.mpr ⟨hi,hj⟩)

theorem Scene.unfilled (t : Scene G c y u v a b) :
    ¬ (G.restrict (G.verts \ area c y u v b)).Filled :=
  fun h => t.final.least.bad (t.cage.fill t.final.cubic versatile h).paint

end Chroma.Bare.Fan
end

/- ATBlock -/
section
namespace Chroma.Bare.Fan
open Finset Chroma.Frame
variable {V : Type} [DecidableEq V] {G : Frame V} {c y : ℕ → V}
  {i : ℕ} {x z w u v a b : V} {B : Finset V}

/-- A connected bad component, closed in the complement of the area. -/
structure Outer (G : Frame V) (c y : ℕ → V) (u v a b : V) (B : Finset V) : Prop
    extends Scene G c y u v a b where
  sub : B ⊆ G.verts \ area c y u v b
  closed : ∀ x ∈ B, ∀ z ∈ G.nb x, z ∉ area c y u v b → z ∈ B
  linked : (G.restrict B).Linked 1
  bad : ¬ (G.restrict B).Filled

theorem Scene.outer (t : Scene G c y u v a b) : ∃ B, Outer G c y u v a b B := by
  obtain ⟨B,hB,_,hz,hl,hb,_⟩ := t.final.linked.min_bad sdiff_subset t.unfilled
  refine ⟨B,t,hB,?_,hl,hb⟩
  intro x hx z hz' h
  exact cross_zero_iff_closed.mp hz x hx
    (G.restrict_mem.mpr ⟨hB hx,hz',mem_sdiff.mpr ⟨G.sub hz',h⟩⟩)

def P (B : Finset V) (y : ℕ → V) (x : V) : Prop :=
  x ∈ B ∧ ∃ i < 8, i ∉ tips ∧ y i = x

def Y (G : Frame V) (B : Finset V) (y : ℕ → V) (x : V) : Prop :=
  x ∈ B ∧ ∃ i ∈ tips, i ≠ 7 ∧ Wing G y i x

def L (B : Finset V) (a x : V) : Prop := x ∈ B ∧ x = a

def D (G : Frame V) (B : Finset V) (b x : V) : Prop := x ∈ B ∧ x ∈ G.nb b

namespace Outer
variable (r : Outer G c y u v a b B)
include r

theorem offB (hx : x ∈ area c y u v b) : x ∉ B :=
  fun h => (mem_sdiff.mp (r.sub h)).2 hx

theorem strict : B ⊂ G.verts :=
  ⟨r.sub.trans sdiff_subset,fun h => r.offB insideB (h (G.sub r.vb))⟩

theorem apartB (hx : x ∈ B) (hz : z ∈ area c y u v b) : x ≠ z :=
  fun e => r.offB hz (e ▸ hx)

theorem cut (hx : x ∈ B) (hz : z ∈ G.nb x) (ho : z ∉ B) :
    z ∈ area c y u v b := by
  by_contra h
  exact ho (r.closed _ hx _ hz h)

/-- The retained octagon has three exits at its original vertices, eight
at the four other spoke roots, one at u, and two at b. -/
theorem exit (hx : x ∈ B) (hz : z ∈ G.nb x) (ho : z ∉ B) :
    P B y x ∨ Y G B y x ∨ (L B a x ∧ z = u) ∨ (D G B b x ∧ z = b) := by
  have e := G.symm hz
  have no := (mem_sdiff.mp (r.sub hx)).2
  rcases mem_area.mp (r.cut hx hz ho) with rfl | rfl | rfl | ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
  · exact .inr (.inr (.inr ⟨⟨hx,e⟩,rfl⟩))
  · rw [r.rowV,mem_insert,mem_insert,mem_singleton] at e
    exact (e.elim (r.apartB hx (insideY (by decide)))
      (fun h => h.elim (r.apartB hx insideU) (r.apartB hx insideB))).elim
  · rw [r.rowU,mem_insert,mem_insert,mem_singleton] at e
    have f := (e.resolve_left (r.apartB hx (insideY (by decide)))).resolve_left
      (r.apartB hx insideV)
    exact .inr (.inr (.inl ⟨⟨hx,f⟩,rfl⟩))
  · have hxc : x ∉ (range 8).image c := by
      intro m
      obtain ⟨k,hk,rfl⟩ := mem_image.mp m
      exact no (insideC (mem_range.mp hk))
    have eq := r.unique _ hj _ e hxc
    exact .inl ⟨hx,j,hj,fun h => r.apartB hx (insideY h) eq,eq.symm⟩
  have hn : j ≠ 7 := by
    rintro rfl
    rw [r.rowY r.hu r.hv r.uv,mem_insert,mem_insert,mem_singleton] at e
    exact e.elim (r.apartB hx (insideC (by decide)))
      (fun h => h.elim (r.apartB hx insideU) (r.apartB hx insideV))
  exact .inr (.inl ⟨hx,j,hj,hn,(r.atY (tip_lt hj) e).resolve_left
    (r.apartB hx (insideC (tip_lt hj)))⟩)

theorem count (hx : x ∈ B) :
    ((G.restrict B).nb x).card + (G.nb x \ B).card = 3 := by
  rw [G.restrict_nb hx,add_comm,card_sdiff_add_card_inter,r.final.cubic _ (r.strict.1 hx)]

theorem cases (hx : x ∈ (G.restrict B).verts) (hd : ((G.restrict B).nb x).card = 2) :
    P B y x ∨ Y G B y x ∨ L B a x ∨ D G B b x := by
  have h := (mem_inter.mp hx).2
  have := r.count h
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (G.nb x \ B).card by omega)
  obtain ⟨he,ho⟩ := mem_sdiff.mp hz
  exact (r.exit h he ho).imp_right (Or.imp_right (Or.imp And.left And.left))

theorem ptri (p : P B y x) : (G.restrict B).HasTri x := by
  obtain ⟨hx,i,hi,ht,rfl⟩ := p
  have hn : i ≠ 7 := fun e => ht (e.symm ▸ (show 7 ∈ tips by decide))
  obtain ⟨w,z,hw,hz,e⟩ := r.pair hi
  have wm := r.closed _ hx _ hw.edge (r.wing_out hw hn)
  have zm := r.closed _ hx _ hz.edge (r.wing_out hz hn)
  exact ⟨w,G.restrict_mem.mpr ⟨hx,hw.edge,wm⟩,z,G.restrict_mem.mpr ⟨hx,hz.edge,zm⟩,
    G.restrict_mem.mpr ⟨wm,e,zm⟩⟩

theorem ypair (m : Y G B y x) : ∃ z ∈ (G.restrict B).nb x, Y G B y z := by
  obtain ⟨hx,i,hi,hn,hw⟩ := m
  obtain ⟨z,hz,e⟩ := r.mate hw
  have hm := r.closed _ hx _ e (r.wing_out hz hn)
  exact ⟨z,G.restrict_mem.mpr ⟨hx,e,hm⟩,hm,i,hi,hn,hz⟩

theorem ydegree (m : Y G B y x) : ((G.restrict B).nb x).card ≤ 2 := by
  obtain ⟨hx,i,hi,_,hw⟩ := m
  have hp := card_pos.mpr (show (G.nb x \ B).Nonempty from
    ⟨_,mem_sdiff.mpr ⟨G.symm hw.edge,r.offB (insideY hi)⟩⟩)
  have := r.count hx
  omega

theorem degree (hx : x ∈ (G.restrict B).verts) : 2 ≤ ((G.restrict B).nb x).card := by
  have h := (mem_inter.mp hx).2
  by_cases p : P B y x
  · obtain ⟨w,hw,z,hz,e⟩ := r.ptri p
    have hc := card_le_card (insert_subset hw (singleton_subset_iff.mpr hz))
    rwa [card_pair ((G.restrict B).ne e)] at hc
  by_cases m : Y G B y x
  · obtain ⟨z,he,mz⟩ := r.ypair m
    have hp := card_pos.mpr (show ((G.restrict B).nb x).Nonempty from ⟨_,he⟩)
    by_contra! hlt
    exact r.final.no_leaf_pair r.strict r.linked r.bad he (by omega) (r.ydegree mz)
  have ex {z : V} (hz : z ∈ G.nb x \ B) : (x = a ∧ z = u) ∨ (x ∈ G.nb b ∧ z = b) := by
    obtain ⟨he,ho⟩ := mem_sdiff.mp hz
    exact (((r.exit h he ho).resolve_left p).resolve_left m).imp
      (fun q => ⟨q.1.2,q.2⟩) (fun q => ⟨q.1.2,q.2⟩)
  have ne : x = a → x ∉ G.nb b := fun e f => r.apartAB (G.symm (e ▸ f))
  have small : (G.nb x \ B).card ≤ 1 := by
    apply card_le_one.mpr
    intro w hw z hz
    rcases ex hw with ⟨ha,rfl⟩|⟨hb,rfl⟩ <;> rcases ex hz with ⟨ha',rfl⟩|⟨hb',rfl⟩
    · rfl
    · exact (ne ha hb').elim
    · exact (ne ha' hb).elim
    rfl
  have := r.count h
  omega

end Outer
end Chroma.Bare.Fan
end

/- ATMarks -/
section
namespace Chroma.Bare.Fan
open Finset Chroma.Frame
variable {V : Type} [DecidableEq V] {G : Frame V} {c y : ℕ → V}
  {x z w u v a b : V} {B : Finset V}

omit [DecidableEq V] in
theorem Y.tri (m : Y G B y x) : G.HasTri x := by
  obtain ⟨_,_,_,_,h⟩ := m
  exact h.tri

namespace Outer
variable (r : Outer G c y u v a b B)
include r

theorem yntri (m : Y G B y x) : ¬ (G.restrict B).HasTri x := by
  obtain ⟨_,i,hi,_,hw⟩ := m
  rintro ⟨z,hz,w,hw',he⟩
  have k := triangle_neighbours r.final (G.restrict_sub _ _ hz)
    (G.restrict_sub _ _ hw') (G.restrict_sub _ _ he) (G.symm hw.edge) (r.tri _ hw.lt)
  rcases k with e|e
  · exact r.offB (insideY hi) (e.symm ▸ (G.restrict_mem.mp hz).2.2)
  exact r.offB (insideY hi) (e.symm ▸ (G.restrict_mem.mp hw').2.2)

theorem yuniq (m : Y G B y x) (p : Y G B y z) (q : Y G B y w)
    (hz : z ∈ (G.restrict B).nb x) (hw : w ∈ (G.restrict B).nb x) : z = w := by
  obtain ⟨_,i,_,_,hi⟩ := m
  obtain ⟨_,j,_,_,hj⟩ := p
  obtain ⟨_,k,_,_,hk⟩ := q
  have e := G.restrict_sub _ _ hz
  have f := G.restrict_sub _ _ hw
  have he := r.adjacent hi hj e
  have hf := r.adjacent hi hk f
  subst j k
  exact Moore.unique r.final.four_free (G.ne hi.edge) e f (G.symm hj.edge) (G.symm hk.edge)

theorem dtwo (p : D G B b x) (q : D G B b z) (m : D G B b w) :
    x = z ∨ x = w ∨ z = w := by
  by_contra! hn
  have e := G.symm r.vb
  rw [Board.SmallCore.full p.2 q.2 m.2 hn.1 hn.2.1 hn.2.2,
    mem_insert,mem_insert,mem_singleton] at e
  exact e.elim (r.apartB p.1 insideV).symm
    (fun f => f.elim (r.apartB q.1 insideV).symm (r.apartB m.1 insideV).symm)

theorem pp (p : P B y x) (q : P B y z) : z ∉ (G.restrict B).nb x := by
  obtain ⟨_,i,hi,_,rfl⟩ := p
  obtain ⟨_,j,hj,_,rfl⟩ := q
  exact fun e => r.apart _ hi _ hj (G.restrict_sub _ _ e)

theorem py (p : P B y x) (q : Y G B y z) : z ∉ (G.restrict B).nb x := by
  obtain ⟨_,i,hi,hn,rfl⟩ := p
  obtain ⟨_,j,hj,_,hz⟩ := q
  intro e
  have eq := r.same ⟨hi,G.restrict_sub _ _ e,hz.tri⟩ hz
  exact hn (eq.symm ▸ hj)

theorem pl (p : P B y x) (q : L B a z) : z ∉ (G.restrict B).nb x := by
  obtain ⟨_,i,hi,_,rfl⟩ := p
  obtain ⟨hz,rfl⟩ := q
  intro e
  rcases r.atY hi (G.restrict_sub _ _ e) with h|h
  · exact r.apartB hz (insideC hi) h
  exact r.na h.tri

theorem dd (p : D G B b x) (q : D G B b z) : z ∉ (G.restrict B).nb x :=
  fun e => r.nb ⟨_,p.2,_,q.2,G.restrict_sub _ _ e⟩

end Outer
end Chroma.Bare.Fan
end

/- ATShort -/
section
namespace Chroma.Bare.Fan
open Finset Chroma.Frame
variable {V : Type} [DecidableEq V] {G : Frame V} {c y : ℕ → V}
  {x z w u v a b d : V} {B : Finset V}

private theorem short (H : Final G) (l : List V) (p : V)
    (lo : 4 ≤ l.length) (hi : l.length ≤ 8) (hd : l.Nodup)
    (ht : G.HasTri ((l[2]?).getD p))
    (e : ∀ i < l.length, (l[OS.roll l.length i]?).getD p ∈ G.nb ((l[i]?).getD p)) :
    False := by
  apply H.touch _ lo hi (fun i => (l[i]?).getD p) _ ⟨2,by omega,ht⟩
  refine ⟨by omega,?_,e⟩
  intro i hi j hj eq
  change (l[i]?).getD p = (l[j]?).getD p at eq
  rw [List.getElem?_eq_getElem (mem_range.mp hi),List.getElem?_eq_getElem (mem_range.mp hj),
    Option.getD_some,Option.getD_some] at eq
  exact hd.getElem_inj_iff.mp eq

private theorem five (H : Final G) {p q s t r : V} (a : q ∈ G.nb p) (b : s ∈ G.nb q)
    (c : t ∈ G.nb s) (d : r ∈ G.nb t) (e : p ∈ G.nb r) (ht : G.HasTri s)
    (hd : [p,q,s,t,r].Nodup) : False := by
  apply short H [p,q,s,t,r] p (by simp) (by simp) hd ht
  intro i hi
  change i < 5 at hi
  interval_cases i
  · exact a
  · exact b
  · exact c
  · exact d
  exact e

private theorem seven (H : Final G) {p q s t r m n : V} (a : q ∈ G.nb p) (b : s ∈ G.nb q)
    (c : t ∈ G.nb s) (d : r ∈ G.nb t) (e : m ∈ G.nb r) (f : n ∈ G.nb m)
    (g : p ∈ G.nb n) (ht : G.HasTri s) (hd : [p,q,s,t,r,m,n].Nodup) : False := by
  apply short H [p,q,s,t,r,m,n] p (by simp) (by simp) hd ht
  intro i hi
  change i < 7 at hi
  interval_cases i
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f
  exact g

namespace Outer
variable (r : Outer G c y u v a b B)
include r

private theorem join (l k : List V) (hl : l.Nodup) (hk : k.Nodup)
    (el : ∀ q ∈ l, q ∈ area c y u v b) (ek : ∀ q ∈ k, q ∈ B) : (l ++ k).Nodup :=
  List.nodup_append.mpr ⟨hl,hk,fun _ h _ g eq => r.apartB (ek _ g) (el _ h) eq.symm⟩

private theorem hook (l : List V) (hl : l.Nodup) (el : ∀ q ∈ l, q ∈ B) :
    ([b,v,u] ++ l).Nodup := by
  refine r.join _ _ ?_ hl ?_ el
  · simp [(G.ne r.vb).symm,r.bne r.hu.tri,(G.ne r.uv).symm]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl|rfl)
  · exact insideB
  · exact insideV
  exact insideU

theorem ld (p : L B a x) (q : D G B b z) : z ∉ (G.restrict B).nb x := by
  obtain ⟨hx,rfl⟩ := p
  intro e
  apply five r.final (G.symm r.vb) (G.symm r.uv) r.ua (G.restrict_sub _ _ e)
    (G.symm q.2) r.hu.tri
  apply r.hook [x,z] (by simp [(G.restrict B).ne e])
  simp [hx,q.1]

private theorem lpath (p : L B a x) (m : Y G B y z) (n : Y G B y w) (q : D G B b d)
    (e : z ∈ (G.restrict B).nb x) (f : w ∈ (G.restrict B).nb z)
    (g : d ∈ (G.restrict B).nb w) (hd : [x,z,w,d].Nodup) : False := by
  obtain ⟨hx,rfl⟩ := p
  apply seven r.final (G.symm r.vb) (G.symm r.uv) r.ua (G.restrict_sub _ _ e)
    (G.restrict_sub _ _ f) (G.restrict_sub _ _ g) (G.symm q.2) r.hu.tri
  exact r.hook [x,z,w,d] hd (by simp [hx,m.1,n.1,q.1])

theorem path (p : L B a x ∨ D G B b x) (m : Y G B y z) (n : Y G B y w)
    (q : L B a d ∨ D G B b d) (e : z ∈ (G.restrict B).nb x)
    (f : w ∈ (G.restrict B).nb z) (g : d ∈ (G.restrict B).nb w) (hd : [x,z,w,d].Nodup) :
    False := by
  rcases p with p|p <;> rcases q with q|q
  · exact (List.nodup_cons.mp hd).1 (by simp [p.2,q.2])
  · exact r.lpath p m n q e f g hd
  · exact r.lpath q n m p ((G.restrict B).symm g) ((G.restrict B).symm f)
      ((G.restrict B).symm e) (List.nodup_reverse.mpr hd)
  apply five r.final p.2 (G.restrict_sub _ _ e) (G.restrict_sub _ _ f)
    (G.restrict_sub _ _ g) (G.symm q.2) m.tri
  exact r.join [b] [x,z,w,d] (by simp) hd (by simpa using (insideB : b ∈ area c y u v b))
    (by simp [p.1,m.1,n.1,q.1])

private theorem near_octagon {i : ℕ} (hi : i < 8) (e : c 7 ∈ G.nb (c i)) :
    [c i,c 7,y 7,v,b].Nodup := by
  have nv (j : ℕ) (hj : j < 8) : c j ≠ v :=
    fun he => r.off r.hv.tri (mem_image.mpr ⟨_,mem_range.mpr hj,he⟩)
  have nb (j : ℕ) (hj : j < 8) : c j ≠ b :=
    fun he => r.neighbour_off r.hv r.vb (mem_image.mpr ⟨_,mem_range.mpr hj,he⟩)
  have h7 := r.hv.lt
  simp [G.ne e,r.cy hi h7,r.cy h7 h7,nv i hi,nv _ h7,nb i hi,nb _ h7,G.ne r.hv.edge,
    (r.bne (r.tri _ h7)).symm,G.ne r.vb]

/-- Only the triangle of y 3 may contain a P adjacent to D. -/
theorem pd (p : P B y x) (q : D G B b z) (h : z ∈ (G.restrict B).nb x) : x = y 3 := by
  obtain ⟨hx,i,hi,hn,rfl⟩ := p
  by_cases he : i = 3
  · rw [he]
  have e : c 7 ∈ G.nb (c i) := by
    rcases other_tip hi hn with rfl|rfl|rfl
    · exact G.symm (r.edge 7 (by decide))
    · exact (he rfl).elim
    exact r.edge 6 (by decide)
  exfalso
  apply seven r.final e (r.spoke 7 (by decide)) r.hv.edge r.vb q.2
    (G.symm (G.restrict_sub _ _ h)) (G.symm (r.spoke _ hi)) (r.tri _ r.hv.lt)
  refine r.join [c i,c 7,y 7,v,b] [z,y i] (r.near_octagon hi e)
    (by simp [((G.restrict B).ne h).symm]) ?_ (by simp [q.1,hx])
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl|rfl|rfl|rfl)
  · exact insideC hi
  · exact insideC (by decide)
  · exact insideY (by decide)
  · exact insideV
  exact insideB

end Outer
end Chroma.Bare.Fan
end

/- AllTri -/
section
namespace Chroma.Bare
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {c y : ℕ → V}

namespace Fan

theorem Outer.tags {u v a b : V} {B : Finset V} (r : Outer G c y u v a b B) :
    Tags G (G.restrict B) (y 3) (P B y) (Y G B y) (L B a) (D G B b) where
  degree := fun _ hx => r.degree hx
  cases := fun _ hx => r.cases hx
  ptri := r.ptri
  ytri := Y.tri
  yntri := r.yntri
  ypair := r.ypair
  yuniq := r.yuniq
  lone := fun h k => h.2.trans k.2.symm
  dtwo := r.dtwo
  pp := r.pp
  py := r.py
  pl := r.pl
  pd := r.pd
  ld := r.ld
  dd := r.dd
  path := r.path

end Fan

/-- The eight outer neighbours of an octagon cannot all lie on triangles. -/
theorem Final.no_all_tri (H : Final G) (z : Base G c y) (tri : ∀ i < 8, G.HasTri (y i)) :
    False := by
  obtain ⟨u,v,a,b,t⟩ := (show Fan.Setup G c y from ⟨z,H,tri⟩).scene
  obtain ⟨B,r⟩ := t.outer
  exact r.tags.impossible H r.strict r.linked r.bad

end Chroma.Bare
end

/- HubSingle -/
section
/-! Extend a hub by any selection of distinct singleton neighbours. -/
namespace Chroma.Oct
open Finset Coarse Growth

variable {q i j : ℕ} {h : Bool} {N : List ℕ}

theorem hubRows_well (hq : 3 ≤ q) : WellFormed (hubRows q h) := by
  intro i hi j hj
  rw [hubRows_length] at hi
  rw [mem_range,hubRows_length]
  by_cases hc : i < q
  · have hqr : q ≤ room q h := Nat.le_add_right _ _
    rw [hubRows_core hc] at hj
    rcases mem_insert.mp hj with rfl | hj
    · apply lt_of_lt_of_le _ hqr
      unfold behind
      split <;> omega
    rcases mem_insert.mp hj with rfl | hj
    · exact (OS.roll_lt (by omega) _).trans_le hqr
    split at hj
    · next he =>
      obtain rfl := mem_singleton.mp hj
      simp at he
      simp [room,he]
    exact (notMem_empty _ hj).elim
  cases h
  · exact (hc hi).elim
  change i < q+2 at hi
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hc)
  rw [hubRows_tip (by omega : t < 2),mem_singleton] at hj
  change j < q+2
  omega

namespace Coarse

theorem stem_length (q : ℕ) (h : Bool) (N : List ℕ) :
    (stem q h N).length = room q h + N.length := by
  simp [stem,hubRows_length]

theorem stem_front (hi : i < room q h) :
    j ∈ typed (stem q h N) i ↔ j ∈ typed (hubRows q h) i ∨
      ∃ k < N.length, N.getD k 0 = i ∧ room q h+k = j := by
  have hl : i < (hubRows q h).length := by rwa [hubRows_length]
  rw [typed,typed,stem,List.getElem?_append_left (by simpa only [List.length_mapIdx] using hl),
      List.getElem?_mapIdx,List.getElem?_eq_getElem hl]
  simp only [Option.map_some,Option.getD_some,List.mem_toFinset,List.mem_append,
    List.mem_map,List.mem_filter,List.mem_range,beq_iff_eq,and_assoc]

theorem stem_back (hi : i < N.length) (q : ℕ) (h : Bool) :
    typed (stem q h N) (room q h+i) = {N.getD i 0} := by
  rw [typed,stem,List.getElem?_append_right (by rw [List.length_mapIdx,hubRows_length]; omega),
      List.length_mapIdx,hubRows_length,Nat.add_sub_cancel_left,List.getElem?_map,
      List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some,List.getD_eq_getElem _ _ hi]
  simp

private theorem bud_index (hi : i < N.length) : N.getD i 0 ∈ N := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem _

theorem stem_well (hq : 3 ≤ q) (hN : ∀ i ∈ N, i < room q h) :
    WellFormed (stem q h N) := by
  intro i hi j hj
  rw [stem_length] at hi
  rw [mem_range,stem_length]
  by_cases hc : i < room q h
  · rcases (stem_front hc).mp hj with hb | ⟨k,hk,_,rfl⟩
    · have := mem_range.mp (hubRows_well hq i (by rwa [hubRows_length]) hb)
      rw [hubRows_length] at this
      omega
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hc)
  have hk : k < N.length := by omega
  rw [stem_back hk,mem_singleton] at hj
  exact hj.symm ▸ lt_of_lt_of_le (hN _ (bud_index hk)) (Nat.le_add_right _ _)

end Coarse

variable {V : Type} [DecidableEq V] {W : Frame V} {a b z w : V} {v t x : ℕ → V}

namespace Hub

private theorem bud_mem (hi : i < room q h) : v i ∈ hubSet q h v :=
  mem_image_of_mem v (mem_range.mpr hi)

private theorem bud_inj (p : Hub W a b q h v) (hi : i < room q h) (hj : j < room q h)
    (he : v i = v j) : i = j :=
  p.model.inj (mem_range.mpr (by rwa [hubRows_length]))
    (mem_range.mpr (by rwa [hubRows_length])) he

private theorem bud_parent (p : Hub W a b q h v) (hi : i < room q h) (hj : j < room q h)
    (hz : z ∉ hubSet q h v) (he : z ∈ W.nb (v i)) :
    z ∈ W.nb (v j) ↔ i = j := by
  obtain ⟨D,d,off⟩ := p.exit _ hi z he hz
  exact ⟨fun adj => p.bud_inj hi hj
    (d.only d.src (disjoint_right.mp off (bud_mem hj)) (W.symm adj)).2.symm,
    fun e => e ▸ he⟩

private theorem bud_apart (p : Hub W a b q h v) (hi : i < room q h) (hj : j < room q h)
    (hz : z ∉ hubSet q h v) (hw : w ∉ hubSet q h v)
    (he : z ∈ W.nb (v i)) (hf : w ∈ W.nb (v j)) : w ∉ W.nb z := by
  obtain ⟨D,d,off⟩ := p.exit _ hi z he hz
  intro hzw
  by_cases hm : w ∈ D
  · exact W.ne hzw (d.only hm (disjoint_right.mp off (bud_mem hj)) (W.symm hf)).1.symm
  exact hw ((d.only d.src hm hzw).2.symm ▸ bud_mem hi)

private theorem bud_space (oldX : ∀ i < room q h, x i = v i)
    (newX : ∀ i < N.length, x (room q h+i) = t (N.getD i 0)) :
    space q h N x = hubSet q h v ∪ N.toFinset.image t := by
  ext u
  simp only [space,ground,hubSet,mem_union,mem_image,mem_range,List.mem_toFinset]
  constructor
  · rintro ⟨i,hi,rfl⟩
    by_cases hc : i < room q h
    · exact .inl ⟨i,hc,(oldX i hc).symm⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hc)
    have hk : k < N.length := by omega
    exact .inr ⟨_,bud_index hk,(newX k hk).symm⟩
  rintro (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩)
  · exact ⟨i,by omega,oldX _ hi⟩
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hi
  exact ⟨room q h+k,by omega,by rw [newX k hk,List.getD_eq_getElem _ _ hk]⟩

private theorem bud_out (p : Hub W a b q h v) (hl : W.Linked 1) {B : Finset V}
    (hb : ∀ z ∈ B, z ∉ hubSet q h v ∧ W.Block {z} ∧ ∃ a ∈ hubSet q h v, z ∈ W.nb a) :
    ∀ u ∈ hubSet q h v ∪ B, ∀ w ∈ W.nb u, w ∉ hubSet q h v ∪ B →
      ∃ D, W.Bridge D w u ∧ Disjoint D (hubSet q h v ∪ B) := by
  induction B using Finset.induction_on with
  | empty =>
    rw [union_empty]
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact p.exit _ (mem_range.mp hi)
  | @insert z B hn ih =>
    obtain ⟨hz,block,a,ha,he⟩ := hb _ (mem_insert_self _ _)
    rw [union_insert]
    exact insert_out hl (ih fun u h => hb _ (mem_insert_of_mem h)) block
      (fun h => (mem_union.mp h).elim hz hn) (mem_union_left _ ha) he

private structure Buds (W : Frame V) (q : ℕ) (h : Bool) (v : ℕ → V)
    (N : List ℕ) (x : ℕ → V) : Prop where
  core : ∀ i < room q h, x i = v i
  bound : ∀ k < N.length, N.getD k 0 < room q h
  edge : ∀ k < N.length, x (room q h+k) ∈ W.nb (v (N.getD k 0))
  off : ∀ k < N.length, x (room q h+k) ∉ hubSet q h v

private theorem bud_adj (p : Hub W a b q h v) (u : Buds W q h v N x)
    (hi : i < (stem q h N).length) (hj : j < (stem q h N).length) :
    x j ∈ W.nb (x i) ↔ j ∈ typed (stem q h N) i := by
  rw [stem_length] at hi hj
  by_cases hc : i < room q h
  · rw [u.core _ hc,stem_front hc]
    by_cases hd : j < room q h
    · rw [u.core _ hd,or_iff_left (by rintro ⟨k,_,_,e⟩; omega)]
      exact p.model.ambient_adj (hubRows_well p.size) (by rwa [hubRows_length])
        (by rwa [hubRows_length])
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hd)
    have hl : l < N.length := by omega
    rw [p.bud_parent (u.bound _ hl) hc (u.off _ hl) (u.edge _ hl)]
    refine ⟨fun e => .inr ⟨l,hl,e,rfl⟩,?_⟩
    rintro (e | ⟨k,_,e,e'⟩)
    · have := mem_range.mp (hubRows_well p.size i (by rwa [hubRows_length]) e)
      rw [hubRows_length] at this
      omega
    exact Nat.add_left_cancel e' ▸ e
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hc)
  have hk : k < N.length := by omega
  rw [stem_back hk,mem_singleton]
  by_cases hd : j < room q h
  · rw [u.core _ hd,W.mem_swap,p.bud_parent (u.bound _ hk) hd (u.off _ hk) (u.edge _ hk)]
    exact eq_comm
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hd)
  have hl : l < N.length := by omega
  have := u.bound _ hk
  exact iff_of_false (p.bud_apart this (u.bound _ hl) (u.off _ hk) (u.off _ hl)
    (u.edge _ hk) (u.edge _ hl)) (by omega)

private theorem bud_labels (p : Hub W a b q h v) (u : Buds W q h v N x) (un : N.Nodup)
    (hi : i < (stem q h N).length) (hj : j < (stem q h N).length) (he : x i = x j) :
    i = j := by
  rw [stem_length] at hi hj
  by_cases hc : i < room q h
  · by_cases hd : j < room q h
    · rw [u.core _ hc,u.core _ hd] at he
      exact p.bud_inj hc hd he
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hd)
    exact (u.off l (by omega) (he ▸ ((u.core i hc).symm ▸ bud_mem hc))).elim
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hc)
  have hk : k < N.length := by omega
  by_cases hd : j < room q h
  · exact (u.off k hk (he.symm ▸ ((u.core j hd).symm ▸ bud_mem hd))).elim
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hd)
  have hl : l < N.length := by omega
  have e := (p.bud_parent (u.bound _ hk) (u.bound _ hl) (u.off _ hk) (u.edge _ hk)).mp
    (he.symm ▸ u.edge _ hl)
  rw [List.getD_eq_getElem _ _ hk,List.getD_eq_getElem _ _ hl] at e
  exact congrArg (room q h + ·) (un.getElem_inj_iff.mp e)

/-- The list records parents in the old numbering. The new vertices are
numbered in list order. Every remaining exit still cuts off a disjoint shore. -/
theorem attach (p : Hub W a b q h v) (hl : W.Linked 1) (t : ℕ → V)
    (un : N.Nodup)
    (chosen : ∀ i ∈ N, i < room q h ∧ t i ∈ W.nb (v i) ∧
        t i ∉ hubSet q h v ∧ W.Block {t i}) :
    ∃ x : ℕ → V, (∀ j < room q h, x j = v j) ∧
      (∀ j < N.length, x (room q h+j) = t (N.getD j 0)) ∧
      space q h N x = hubSet q h v ∪ N.toFinset.image t ∧
      space q h N x ⊆ W.verts ∧ (W.restrict (space q h N x)).Models (stem q h N) x ∧
      ∀ u ∈ space q h N x, ∀ w ∈ W.nb u, w ∉ space q h N x →
        ∃ D, W.Bridge D w u ∧ Disjoint D (space q h N x) := by
  let x := extend (room q h) v (fun j => t (N.getD j 0))
  have oldX : ∀ j < room q h, x j = v j := fun _ he => old he
  have newX : ∀ j < N.length, x (room q h+j) = t (N.getD j 0) :=
    fun j _ => new (room q h) j
  have E := bud_space oldX newX
  have hs : space q h N x ⊆ W.verts := by
    rw [E]
    refine union_subset p.sub ?_
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact W.sub (chosen _ (List.mem_toFinset.mp hi)).2.1
  have u : Buds W q h v N x :=
    ⟨oldX,fun _ hk => (chosen _ (bud_index hk)).1,
      fun _ hk => (newX _ hk).symm ▸ (chosen _ (bud_index hk)).2.1,
      fun _ hk => (newX _ hk).symm ▸ (chosen _ (bud_index hk)).2.2.1⟩
  have hw := stem_well p.size (fun i hi => (chosen i hi).1)
  have m := (Frame.induced_of_adj (f := x) hw (G := W)
    (fun j hj => hs (mem_image_of_mem x (mem_range.mpr (by rwa [stem_length] at hj))))
    (fun _ hi _ hj => p.bud_labels u un hi hj)
    (fun _ hi _ hj => p.bud_adj u hi hj)).2
  rw [stem_length] at m
  refine ⟨x,oldX,newX,E,hs,m,?_⟩
  rw [E]
  apply p.bud_out hl
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  obtain ⟨hb,he,ho,hz⟩ := chosen _ (List.mem_toFinset.mp hi)
  exact ⟨ho,hz,_,bud_mem hb,he⟩

theorem single_stem (p : Hub W a b q h v) (hl : W.Linked 1)
    (hi : i < room q h) (he : z ∈ W.nb (v i)) (hn : z ∉ hubSet q h v)
    (hz : W.Block {z}) :
    ∃ x : ℕ → V, (∀ j < room q h, x j = v j) ∧ x (room q h) = z ∧
      (W.restrict (insert z (hubSet q h v))).Models (stem q h [i]) x ∧
      ∀ u ∈ insert z (hubSet q h v), ∀ w ∈ W.nb u, w ∉ insert z (hubSet q h v) →
        ∃ D, W.Bridge D w u ∧ Disjoint D (insert z (hubSet q h v)) := by
  obtain ⟨x,o,n,e,_,m,out⟩ := p.attach hl (fun _ => z) (N := [i]) (by simp)
    (fun j hj => by obtain rfl := List.mem_singleton.mp hj; exact ⟨hi,he,hn,hz⟩)
  have hA : space q h [i] x = insert z (hubSet q h v) := by simp [e]
  rw [hA] at m out
  exact ⟨x,o,n 0 (by simp),m,out⟩

end Hub
end Chroma.Oct
end

/- HubBuds -/
section
/-! Add all singleton blocks directly adjacent to the central hub. -/
namespace Chroma.Oct
open Finset Coarse

variable {V : Type} [DecidableEq V] {G W : Frame V} {S : Finset V}
    {f : ℕ → V} {k y q i : ℕ} {a b z : V} {h : Bool}
    {v r : ℕ → V} {U : ℕ → Finset V}

namespace Spread

/-- The partition by bridge shores determines every neighbour outside the hub. -/
theorem exit_eq (p : Spread W a b q h v r U) (hi : i < room q h)
    (he : z ∈ W.nb (v i)) (hn : z ∉ hubSet q h v) : z = r i := by
  have hm := W.sub he
  rw [p.cover] at hm
  obtain ⟨j,hj,hz⟩ := mem_biUnion.mp ((mem_union.mp hm).resolve_left hn)
  rcases p.side _ (mem_range.mp hj) with ⟨e,_⟩ | d
  · exact (notMem_empty _ (e ▸ hz)).elim
  have hv : v i ∈ hubSet q h v := mem_image_of_mem v (mem_range.mpr hi)
  obtain ⟨e,f⟩ := d.only hz (disjoint_right.mp (p.off _ (mem_range.mp hj)) hv) (W.symm he)
  have eq := p.model.inj (mem_range.mpr (by rwa [hubRows_length]))
    (mem_range.mpr (by rw [hubRows_length]; exact mem_range.mp hj)) f
  exact e.trans (congrArg r eq.symm)

theorem make_center (p : Spread W a b q h v r U) (hl : W.Linked 1)
    (apart : W.NoAdjacentSingletons)
    (permit : ∀ i < room q h, ∀ z ∈ W.nb (v i), z ∉ hubSet q h v → W.Block {z} →
      2 ≤ i ∧ i < q ∧ i % 2 = 1 ∧ h = false) :
    ∃ N x, Center W a b q h N x := by
  classical
  let N := (List.range (room q h)).filter fun i =>
    decide (r i ∈ W.nb (v i) ∧ r i ∉ hubSet q h v ∧ W.Block {r i})
  have chosen (i : ℕ) : i ∈ N ↔ i < room q h ∧ r i ∈ W.nb (v i) ∧
      r i ∉ hubSet q h v ∧ W.Block {r i} := by simp [N]
  have order : N.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have buds (i : ℕ) (hi : i ∈ N) : 2 ≤ i ∧ i < q ∧ i % 2 = 1 ∧ h = false := by
    obtain ⟨h1,h2,h3,h4⟩ := (chosen i).mp hi
    exact permit i h1 _ h2 h3 h4
  obtain ⟨x,old,_,e,sub,m,out⟩ := p.toHub.attach hl r (N := N)
    (order.imp fun lt => ne_of_lt lt) (fun i => (chosen i).mp)
  have kr : knee q h+1 < room q h := by
    have := p.size
    unfold knee room
    split_ifs <;> omega
  refine ⟨N,x,p.size,p.odd,order,buds,(old _ (by omega)).trans p.left,
    (old _ kr).trans p.right,sub,m,?_⟩
  intro d hd
  obtain ⟨j,hj,hm⟩ := mem_biUnion.mp hd
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hm
  obtain ⟨adj,off⟩ := mem_sdiff.mp hw
  have hcore : x j ∈ space q h N x := mem_image_of_mem x hj
  obtain ⟨D,br,sep⟩ := out _ hcore _ adj off
  refine ⟨D,br,sep,?_⟩
  intro block
  rw [e] at hcore off
  rcases mem_union.mp hcore with hv | hr
  · obtain ⟨i,hi,eq⟩ := mem_image.mp hv
    rw [← eq] at adj
    have ho : w ∉ hubSet q h v := fun h => off (mem_union_left _ h)
    have eqw := p.exit_eq (mem_range.mp hi) adj ho
    subst w
    have sel := (chosen i).mpr ⟨mem_range.mp hi,adj,ho,block⟩
    exact off (mem_union_right _ (mem_image_of_mem r (List.mem_toFinset.mpr sel)))
  obtain ⟨i,hi,eq⟩ := mem_image.mp hr
  rw [← eq] at adj
  exact apart ((chosen i).mp (List.mem_toFinset.mp hi)).2.2.2 block adj

end Spread

theorem Central.make_center (p : Central G k S f y a b q h v r U)
    (permit : ∀ i < room q h, ∀ z ∈ (G.restrict (G.verts \ S)).nb (v i),
      z ∉ hubSet q h v → (G.restrict (G.verts \ S)).Block {z} →
      2 ≤ i ∧ i < q ∧ i % 2 = 1 ∧ h = false) :
    ∃ N x, Coarse.Center (G.restrict (G.verts \ S)) a b q h N x := by
  have hy := p.chart.on_shore (positive_table k p.index p.root).1
  have sub : G.verts \ S ⊂ G.verts :=
    ⟨sdiff_subset,fun e => (mem_sdiff.mp (e (p.sub hy))).2 hy⟩
  exact p.sides.make_center p.linked
    (p.linked.noAdjacentSingletons (p.stage.shade sub).live p.bad) permit

end Chroma.Oct
end

/- BudCheck -/
section
/-! Colourings of the hub with one additional singleton vertex.
For a panel the two exterior colours are zero. For a marked colouring
every missing neighbour contributes top as usual. -/
namespace Chroma.Oct.BudBan
open Finset

private def colours (q : ℕ) (h : Bool) (i j : ℕ) : Hue :=
  if h then
    if i < q then
      if i % 2 = 1 then
        if j = q+1 then 2 else if q ≤ j then 1 else if j = 0 then topHue
        else if j % 2 = 1 then 0 else if j < i then 2 else 1
      else
        if j = q+1 then 0 else if q ≤ j then 1 else if j = 0 then 0
        else if j % 2 = 0 then 2 else if j < i then 1 else 0
    else
      if j = i then 0 else if q ≤ j then 1 else if j < 2 then
        (if q+j = i then topHue else 0)
      else if j % 2 = 0 then 1 else 0
  else
    if j = 0 then 1 else if j % 2 = 0 then 0 else if j < i then 2 else 1

private def Paint (s : Table) (l : ℕ) (panel : Bool) (c : ℕ → Hue) : Prop :=
  (panel = true → c l ≠ topHue ∧ c (l+1) ≠ topHue ∧ c l ≠ c (l+1)) ∧
  ∀ j < s.length,
    let u := typed s j
    let r := u.image c
    c j ∉ r ∧
    if panel = true ∧ (j = l ∨ j = l+1) then
      c j ≠ 0 ∧ (if u.card = 2 then (insert 0 r).card = 2
        else c j ≠ topHue ∧ (insert 0 (insert topHue r)).card = 2)
    else if u.card = 3 then r.card = 2
    else c j ≠ topHue ∧ (insert topHue r).card = 2

private instance instPaint (s : Table) (l : ℕ) (p : Bool) (c : ℕ → Hue) : Decidable (Paint s l p c) := by
  unfold Paint
  infer_instance

private def Check (q : ℕ) (h : Bool) : Prop :=
  ∀ i < room q h, (2 ≤ i ∧ i < q ∧ i % 2 = 1 ∧ h = false) ∨
    let s := Coarse.stem q h [i]
    let l := knee q h
    WellFormed s ∧
    ((typed s i).card ≤ 3 →
     ((i = l ∨ i = l+1) → (typed s i).card ≤ 2) →
     Paint s l (!h || (i < q && i % 2 == 1)) (colours q h i))

private instance instCheck (q : ℕ) (h : Bool) : Decidable (Check q h) := by
  dsimp only [Check,WellFormed]
  infer_instance

private theorem checked {q : ℕ} {h : Bool} (lo : (if h then 5 else 7) ≤ q)
    (odd : q % 2 = 1) (hi : room q h ≤ 14) : Check q h := by
  cases h
  · change 7 ≤ q at lo
    change q+0 ≤ 14 at hi
    rcases (show q = 7 ∨ q = 9 ∨ q = 11 ∨ q = 13 by omega) with rfl | rfl | rfl | rfl <;>
      decide +kernel
  · change 5 ≤ q at lo
    change q+2 ≤ 14 at hi
    rcases (show q = 5 ∨ q = 7 ∨ q = 9 ∨ q = 11 by omega) with rfl | rfl | rfl | rfl <;>
      decide +kernel

variable {V : Type} [DecidableEq V] {H : Frame V} {x : ℕ → V}

private theorem Paint.realize {s : Table} {l : ℕ} {panel : Bool} {c : ℕ → Hue}
    (p : Paint s l panel c) (m : H.Models s x) (wf : WellFormed s)
    (hl : l+1 < s.length) (ne : x l ≠ x (l+1)) :
    H.Filled ∨ Good (Panel H (x l) (x (l+1))) := by
  let v := c ∘ Function.invFunOn x (↑(range s.length) : Set ℕ)
  have col (j : ℕ) (hj : j < s.length) : v (x j) = c j :=
    congrArg c (m.inj.leftInvOn_invFunOn (mem_range.mpr hj))
  have deg (j : ℕ) (hj : j < s.length) : (H.nb (x j)).card = (typed s j).card := by
    rw [m.nb j hj,m.copy.card hj wf]
  have seen (j : ℕ) (hj : j < s.length) :
      (H.nb (x j)).image v = (typed s j).image c := by
    rw [m.nb j hj,image_image]
    exact image_congr fun u hu => col u (mem_range.mp (wf j hj hu))
  have proper : H.Proper v := by
    intro a b he eq
    have ha := H.src he
    rw [m.verts] at ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    replace hj := mem_range.mp hj
    have hv : v (x j) ∈ (H.nb (x j)).image v := mem_image.mpr ⟨b,he,eq.symm⟩
    rw [col j hj,seen j hj] at hv
    exact (p.2 j hj).1 hv
  have ordinary (a : V) (ha : a ∈ H.verts)
      (hn : panel = true → a ≠ x l ∧ a ≠ x (l+1)) : H.Local v a := by
    rw [m.verts] at ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    replace hj := mem_range.mp hj
    have ho : ¬ (panel = true ∧ (j = l ∨ j = l+1)) :=
      fun h => h.2.elim (fun e => (hn h.1).1 (congrArg x e))
        (fun e => (hn h.1).2 (congrArg x e))
    have ht := (p.2 j hj).2
    rw [Frame.Local,col j hj,deg j hj,seen j hj]
    rwa [ite_eq_right ho] at ht
  by_cases hp : panel = true
  · have front (j : ℕ) (hj : j < s.length) (he : j = l ∨ j = l+1) :
        H.Front v (x j) 0 := by
      have ht := (p.2 j hj).2
      rw [Frame.Front,col j hj,deg j hj,seen j hj]
      rwa [ite_eq_left (And.intro hp he)] at ht
    right
    refine ⟨(c l,0),(c (l+1),0),⟨v,col l (by omega),col _ hl,
      proper,fun a ha h₁ h₂ => ordinary a ha fun _ => ⟨h₁,h₂⟩,?_⟩,rfl,?_,.inr (p.1 hp)⟩
    · rw [ite_eq_right ne]
      exact ⟨front l (by omega) (.inl rfl),front _ hl (.inr rfl)⟩
    · change (0 : Hue) ≠ topHue
      decide
  exact .inl ⟨v,proper,fun a ha => ordinary a ha fun h => (hp h).elim⟩

theorem small {q i : ℕ} {h : Bool} (lo : (if h then 5 else 7) ≤ q)
    (odd : q % 2 = 1) (hi : room q h ≤ 14) (hi' : i < room q h)
    (m : H.Models (Coarse.stem q h [i]) x)
    (ne : x (knee q h) ≠ x (knee q h+1))
    (left : (H.nb (x (knee q h))).card ≤ 2)
    (right : (H.nb (x (knee q h+1))).card ≤ 2) :
    (2 ≤ i ∧ i < q ∧ i % 2 = 1 ∧ h = false) ∨
    H.Filled ∨ Good (Panel H (x (knee q h)) (x (knee q h+1))) := by
  rcases checked lo odd hi i hi' with ok|⟨wf,paint⟩
  · exact .inl ok
  right
  have len : (Coarse.stem q h [i]).length = room q h + 1 := by
    simp [Coarse.stem,hubRows]
  have idx : i < (Coarse.stem q h [i]).length := by omega
  have deg : (H.nb (x i)).card = (typed (Coarse.stem q h [i]) i).card := by
    rw [m.nb i idx,m.copy.card idx wf]
  have bnd : (typed (Coarse.stem q h [i]) i).card ≤ 3 := deg ▸ H.bound _
  refine (paint bnd ?_).realize m wf ?_ ne
  · rw [← deg]
    rintro (rfl | rfl)
    · exact left
    · exact right
  rw [len]
  unfold knee room
  split_ifs at * <;> omega

end Chroma.Oct.BudBan
end

/- BareRotate -/
section
namespace Chroma.Bare
variable {V : Type} [DecidableEq V] {G : Frame V} {c y : ℕ → V} {i j k : ℕ}

private structure Twin (G : Frame V) (c y : ℕ → V) (i j : ℕ) : Prop where
  hi : i < 8
  hj : j < 8
  left : Plain G y i
  right : Plain G y j
  pair : Mate G c y i j

private theorem Twin.rev (t : Twin G c y i j) : Twin G c y j i :=
  ⟨t.hj,t.hi,t.right,t.left,t.pair.symm⟩

private theorem clash (b : Base G c y) (f : Final G)
    (m : Twin G c y i j) (n : Twin G c y i k) (ne : j ≠ k) : False :=
  ne (b.matching f m.hi m.hj n.hj m.pair n.pair)

private theorem turn_pair (b : Base G c y) (f : Final G) (hj : j < 8) (hk : k < 8)
    (m : Mate G (Spin c i) (Spin y i) j k) :
    Twin G c y (add (i+1) j) (add (i+1) k) := by
  have h := (b.spin i).mate_plain f hj hk m
  obtain ⟨ne,z,hz,zj,zk⟩ := m
  rw [spin_image] at hz
  refine ⟨add_lt _ _,add_lt _ _,h.1,h.2,?_,z,hz,zj,zk⟩
  intro eq
  apply ne
  unfold add at eq
  omega

private def AnyPair (G : Frame V) (c y : ℕ → V) (i : ℕ) :=
  Twin G c y (add i 2) (add i 3) ∨ Twin G c y (add i 2) (add i 6) ∨
    Twin G c y (add i 5) (add i 6)

private def BothPairs (G : Frame V) (c y : ℕ → V) (i : ℕ) :=
  Twin G c y (add i 2) (add i 3) ∧ Twin G c y (add i 5) (add i 6)

private structure AtRoot (G : Frame V) (c y : ℕ → V) (i : ℕ) : Prop where
  one : (∀ t < 8, ¬ Hot G y t) → AnyPair G c y i
  two : Plain G y (add i 4) →
    (∀ t < 8, Hot G y t → t = add i 1 ∨ t = add i 4 ∨ t = i) → BothPairs G c y i
  three : Plain G y (add i 4) →
    (∀ t < 8, Hot G y t → t = add i 1 ∨ t = add i 6 ∨ t = i) → AnyPair G c y i
  hot : Hot G y i → BothPairs G c y i

/-- Each rotation can use its own bad component. -/
private theorem around (b : Base G c y) (f : Final G)
    (r : ∀ c y, Naked G c y → Rules G c y) (i : ℕ) (hi : i < 8) (p : Plain G y i) :
    AtRoot G c y i := by
  have center : add (i+1) 7 = i := by unfold add; omega
  have q : Plain G (Spin y i) 7 := by
    change Plain G y (add (i+1) 7)
    rwa [center]
  have a := r _ _ ⟨b.spin i,q⟩
  let M := Mate G (Spin c i) (Spin y i)
  have any : M 1 2 ∨ M 1 5 ∨ M 4 5 → AnyPair G c y i := by
    rintro (m|m|m)
    · exact .inl (turn_pair b f (by decide) (by decide) m)
    · exact .inr (.inl (turn_pair b f (by decide) (by decide) m))
    exact .inr (.inr (turn_pair b f (by decide) (by decide) m))
  have both (m : M 1 2 ∧ M 4 5) : BothPairs G c y i :=
    ⟨turn_pair b f (by decide) (by decide) m.1,turn_pair b f (by decide) (by decide) m.2⟩
  refine ⟨fun no => any (a.one (fun _ _ => no _ (add_lt _ _))),?_,?_,?_⟩
  · intro op d
    apply both
    apply a.two op
    intro t ht h
    have e := d (add (i+1) t) (add_lt _ _) h
    unfold add at e
    omega
  · intro op d
    apply any
    apply a.three op
    intro t ht h
    have e := d (add (i+1) t) (add_lt _ _) h
    unfold add at e
    omega
  intro h
  apply both
  apply a.hot
  change Hot G y (add (i+1) 7)
  rwa [center]


private theorem hot_zero (b : Base G c y) (f : Final G)
    (r : ∀ c y, Naked G c y → Rules G c y) (h₀ : Hot G y 0) : False := by
  have force (t : ℕ) (ht : t < 8) (d : Hot G y t) :=
    (around b f r t ht d.1).hot d
  obtain ⟨m23,m56⟩ := force 0 (by decide) h₀
  have limit (t : ℕ) (ht : t < 8) (h : Hot G y t) : t = 0 ∨ t = 3 ∨ t = 5 := by
    have d := force t ht h
    interval_cases t
    · decide
    · exact (clash b f m23.rev d.1 (by decide)).elim
    · exact (clash b f m56 d.1.rev (by decide)).elim
    · decide
    · exact (clash b f m56.rev d.1 (by decide)).elim
    · decide
    · exact (clash b f m23.rev d.2 (by decide)).elim
    exact (clash b f m23 d.1.rev (by decide)).elim
  have block7 (m70 : Twin G c y 7 0) : False := by
    have d (t : ℕ) (ht : t < 8) (h : Hot G y t) : t = 0 ∨ t = 5 ∨ t = 7 := by
      rcases limit t ht h with rfl|rfl|rfl
      · decide
      · exact (clash b f m70.rev (force 3 ht h).2 (by decide)).elim
      decide
    rcases (around b f r 7 (by decide) m70.left).three m23.right d with n|n|n
    · exact clash b f m23 n.rev (by decide)
    · exact clash b f m56 n.rev (by decide)
    exact clash b f m56 n.rev (by decide)
  have d (t : ℕ) (ht : t < 8) (h : Hot G y t) : t = 3 ∨ t = 0 ∨ t = 2 := by
    rcases limit t ht h with rfl|rfl|rfl
    · decide
    · decide
    exact (block7 (force 5 ht h).1).elim
  rcases (around b f r 2 (by decide) m23.left).three m56.right d with n|m40|m70
  · exact clash b f m56 n.rev (by decide)
  · have h4 (t : ℕ) (ht : t < 8) (h : Hot G y t) : t = 5 ∨ t = 0 ∨ t = 4 := by
      rcases limit t ht h with rfl|rfl|rfl
      · decide
      · exact (clash b f m40.rev (force 3 ht h).2 (by decide)).elim
      decide
    -- The hot index 0 lies opposite the centre 4.
    have p := (around b f r 4 (by decide) m40.left).two h₀.1 h4
    exact clash b f m23 p.2.rev (by decide)
  exact block7 m70


private theorem opposite_cold (b : Base G c y) (f : Final G)
    (r : ∀ c y, Naked G c y → Rules G c y) (empty : ∀ i < 8, ¬ Hot G y i)
    (i : ℕ) (hi : i < 8) (pi : Plain G y i) (pk : Plain G y (add i 4)) : False := by
  have bs := b.spin (i+7)
  have p0 : Plain G (Spin y (i+7)) 0 := by
    change Plain G y (add (i+7+1) 0)
    rwa [show add (i+7+1) 0 = i by unfold add; omega]
  have p4 : Plain G (Spin y (i+7)) 4 := by
    change Plain G y (add (i+7+1) 4)
    rwa [show add (i+7+1) 4 = add i 4 by unfold add; omega]
  have no : ∀ t < 8, ¬ Hot G (Spin y (i+7)) t := fun t _ => empty _ (add_lt _ t)
  obtain ⟨m23,m56⟩ := (around bs f r 0 (by decide) p0).two p4
    (fun t ht h => (no t ht h).elim)
  have p := (around bs f r 2 (by decide) m23.left).two m56.right
    (fun t ht h => (no t ht h).elim)
  exact clash bs f m56 p.1.rev (by decide)

private theorem cold_zero (b : Base G c y) (f : Final G)
    (r : ∀ c y, Naked G c y → Rules G c y) (empty : ∀ i < 8, ¬ Hot G y i)
    (p0 : Plain G y 0) : False := by
  have avoid := opposite_cold b f r empty
  have no4 := avoid 0 (by decide) p0
  rcases (around b f r 0 (by decide) p0).one empty with m23|m26|m56
  · rcases (around b f r 2 (by decide) m23.left).one empty with n|n|n
    · exact no4 n.left
    · exact no4 n.left
    exact avoid 3 (by decide) m23.right n.left
  · exact avoid 2 (by decide) m26.left m26.right
  rcases (around b f r 6 (by decide) m56.right).one empty with n|n|n
  · exact avoid 1 (by decide) n.right m56.left
  · exact no4 n.right
  exact no4 n.right

/-- Once the four local leaf implications hold for every naked octagon,
all its eight outer roots belong to triangles. -/
theorem Base.all_tri (b : Base G c y) (f : Final G)
    (r : ∀ c y, Naked G c y → Rules G c y) : ∀ i < 8, G.HasTri (y i) := by
  have empty (c y : ℕ → V) (a : Base G c y) (t : ℕ) (ht : t < 8) : ¬ Hot G y t := by
    intro h
    apply hot_zero (a.spin (t+7)) f r
    change Hot G y (add (t+7+1) 0)
    rwa [show add (t+7+1) 0 = t by unfold add; omega]
  intro i hi
  by_contra p
  have a := b.spin (i+7)
  apply cold_zero a f r (empty _ _ a)
  change Plain G y (add (i+7+1) 0)
  rw [show add (i+7+1) 0 = i by unfold add; omega]
  exact p

end Chroma.Bare
end

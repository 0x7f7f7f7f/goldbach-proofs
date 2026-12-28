import Conjectures.ArxivProblems.FourHomogeneous.Part38
import Conjectures.ArxivProblems.FourHomogeneous.Part48
import Conjectures.ArxivProblems.FourHomogeneous.Part56

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- BareThetaArm -/
section
/-! A theta end block gives a completely marked nontrivial arm together
with a marked neighbour of its far joint on the opposite arm. -/
namespace Chroma.Bare.ThetaArm
open Finset OS

variable {V : Type} [DecidableEq V] {H : Frame V} {x y : V} {l r : List V}
  {R : H.Routes} {T E : Finset V}

private theorem full_arm (ht : R.Theta) (hl : H.Linked 2) (he : E.card ≤ 1) :
    ∃ x y l r, H.Arm x y l ∧ H.Arm x y r ∧ l ≠ [] ∧ r ≠ [] ∧
      List.Disjoint l r ∧ ∀ z ∈ l, z ∉ E := by
  obtain ⟨x,hx,a,_,_,ha⟩ := ht.2
  obtain ⟨b,hb,hne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a} : Finset V).card < (H.nb x).card by rw [card_singleton,Frame.mem_joints.mp hx]; decide)
  have hp : R.path x b ≠ [] := List.length_pos_iff.mp (ha b hb (notMem_singleton.mp hne)).1
  obtain ⟨r,s,hr⟩ := Oct.Theta.other ht hl (R.arm hx hb) hp
  by_cases h : ∃ z ∈ R.path x b, z ∈ E
  · obtain ⟨z,hz,ze⟩ := h
    refine ⟨_,_,_,_,s.second,s.first,hr,hp,fun _ u v => s.disj v u,?_⟩
    intro w hw we
    obtain rfl := card_le_one_iff.mp he ze we
    exact s.disj hz hw
  exact ⟨_,_,_,_,s.first,s.second,hp,hr,s.disj,fun z hz ze => h ⟨z,hz,ze⟩⟩

omit [DecidableEq V] in
private theorem extremes (x y : V) (hn : r.Nodup) (hs : 2 ≤ r.length) :
    r.headD y ∈ r ∧ r.reverse.headD x ∈ r ∧ r.headD y ≠ r.reverse.headD x := by
  obtain _|⟨a,r⟩ := r
  · contradiction
  have h : (a :: r).reverse.headD x ∈ r := by
    rw [List.reverse_cons]
    apply List.mem_reverse.mp
    cases hr : r.reverse with
    | nil => simp [List.reverse_eq_nil_iff.mp hr] at hs
    | cons b s => exact List.mem_cons_self ..
  refine ⟨List.mem_cons_self ..,List.mem_cons_of_mem _ h,?_⟩
  change a ≠ _
  exact fun eq => (List.nodup_cons.mp hn).1 (eq.symm ▸ h)

/-- Reversal lets us choose a free end of the opposite arm. Positive even
width ensures that these two ends are different, even for a two-vertex arm. -/
private theorem orient (ht : R.Theta) (hl : H.Linked 2) (he : E.card ≤ 1) :
    ∃ x y l r z, H.Arm x y l ∧ H.Arm x y r ∧ l ≠ [] ∧ (∀ a ∈ l, a ∉ E) ∧
      z ∈ r ∧ z ∉ l ∧ z ∉ E ∧ z ∈ H.nb y := by
  obtain ⟨x,y,l,r,p,q,hp,hq,hd,hfree⟩ := full_arm ht hl he
  have := R.theta_even ht q
  have := List.length_pos_iff.mpr hq
  obtain ⟨ha,hb,ne⟩ := extremes x y q.nodup (by omega)
  by_cases h : r.reverse.headD x ∈ E
  · refine ⟨_,_,_,_,_,p.reverse,q.reverse,fun e => hp (List.reverse_eq_nil_iff.mp e),
      fun _ h => hfree _ (List.mem_reverse.mp h),List.mem_reverse.mpr ha,
      fun e => hd (List.mem_reverse.mp e) ha,fun e => ne (card_le_one_iff.mp he e h),q.head_mem⟩
  exact ⟨_,_,_,_,_,p,q,hp,hfree,hb,fun e => hd e hb,h,q.reverse.head_mem⟩

/-- Number an arm's interiors first, then the two joints. -/
theorem rim (p : H.Arm x y l) (hy : y ∈ H.nb x) (hp : l ≠ []) :
    ∃ u, H.Circuit (l.length+2) u ∧ (∀ i < l.length, u i ∈ l) ∧
      u l.length = y ∧ u (l.length+1) = x := by
  let s := l ++ [y,x]
  let u := fun i => s.getD i x
  have hs : s.length = l.length + 2 := by simp [s]
  have hn : s.Nodup := by
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp p.2.2.1
    change (l ++ ([y] ++ [x])).Nodup
    rw [← List.append_assoc]
    refine List.nodup_append.mpr ⟨hn,by simp,?_⟩
    intro z hz
    have hne : z ≠ x := fun eq => hx (eq ▸ hz)
    simpa using hne
  have uy : u l.length = y := by
    unfold u
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp [s,List.getElem_append_right]
  have ux : u (l.length+1) = x := by
    unfold u
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp [s,List.getElem_append_right]
  have get (i : ℕ) (hi : i ≤ l.length) : u i = l.getD i y := by
    rcases hi.eq_or_lt with rfl|hi
    · rw [uy,List.getD_eq_getElem?_getD,List.getElem?_eq_none le_rfl]
      rfl
    rw [List.getD_eq_getElem _ _ hi]
    unfold u
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_append_left hi
  have pos := List.length_pos_iff.mpr hp
  refine ⟨u,⟨by omega,?_,?_⟩,?_,uy,ux⟩
  · intro i hi j hj e
    change s.getD i x = s.getD j x at e
    rw [List.getD_eq_getElem _ _ (hs.symm ▸ mem_range.mp hi),
      List.getD_eq_getElem _ _ (hs.symm ▸ mem_range.mp hj)] at e
    exact hn.getElem_inj_iff.mp e
  · intro i hi
    by_cases h : i < l.length
    · rw [roll,ite_eq_left (by omega),get _ h,get _ h.le]
      exact p.line.next_getD h
    rcases (show i = l.length ∨ i = l.length+1 by omega) with rfl|rfl
    · rw [roll,ite_eq_left (by omega),ux,uy]
      exact H.symm hy
    rw [roll,ite_eq_right (by omega),ux,get _ (Nat.zero_le _)]
    cases l <;> exact p.head_mem
  intro i hi
  rw [get _ hi.le,List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem _

/-- A singleton cannot stand between this non-ring block and the board. -/
private theorem direct (d : H.EndBlock T E) (p : H.Shade) (hl : H.Linked 1)
    (hb : ¬ H.Filled) (nr : ¬ (H.restrict T).OddRing) (a : (H.restrict T).Arm x y l)
    {z : V} (hz : z ∈ l) (free : z ∉ E) : H.Contact z z := by
  have hv := a.in_verts hz
  have hd := a.degree hz
  have hu := (mem_inter.mp hv).2
  refine Or.inl ⟨rfl,?_⟩
  suffices H.nb z = (H.restrict T).nb z by rwa [this]
  refine Subset.antisymm ?_ (H.restrict_sub _ _)
  intro w hw
  refine H.restrict_mem.mpr ⟨hu,hw,?_⟩
  by_contra hn
  have h1 := d.tip _ hu free _ hw hn
  have hwz : H.nb w = {z} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr (H.symm hw))
      (by rw [h1,card_singleton])).symm
  exact hl.not_soft_of_leaf p.live hb d.block hu hn hwz (p.nonring hl hb d.block nr _ hv hd.le)

theorem extract (d : H.EndBlock T E) (p : H.Shade) (hl : H.Linked 1)
    (hb : ¬ H.Filled) (nr : ¬ (H.restrict T).OddRing) (A : (H.restrict T).Routes)
    (ht : A.Theta) (h4 : ¬ H.HasCircuit 4) (h6 : ¬ H.HasCircuit 6)
    (h8 : ∀ u, ¬ H.Pane 8 u u) :
    ∃ u z, H.Circuit 8 u ∧ H.Pane 6 u u ∧ z ∈ H.nb (u 6) ∧
      (∀ i < 8, u i ≠ z) ∧ H.Contact z z := by
  obtain ⟨x,y,l,r,z,a,b,ha,hf,hz,hzl,hze,hzy⟩ := orient ht d.block.2.2.1 d.small
  obtain ⟨u,c,inside,uy,ux⟩ := rim a (A.theta_out ht (A.theta_pair ht a)).1 ha
  have circ : H.Circuit (l.length+2) u :=
    ⟨c.size,c.inj,fun i hi => H.restrict_sub _ _ (c.edge i hi)⟩
  have pane (k : ℕ) (hk : k ≤ l.length) : H.Pane k u u := by
    refine ⟨fun i hi => H.src (circ.edge i (by omega)),
      circ.inj.mono (coe_subset.mpr (range_mono (by omega))),?_,
      fun i hi => direct d p hl hb nr a (inside i (hi.trans_le hk)) (hf _ (inside i (hi.trans_le hk)))⟩
    intro i hi
    have e := circ.edge i (by omega)
    rwa [roll,ite_eq_left (by omega)] at e
  have size : l.length = 6 := by
    have : l.length+2 ≠ 4 := fun eq => h4 ⟨u,eq ▸ circ⟩
    have : l.length+2 ≠ 6 := fun eq => h6 ⟨u,eq ▸ circ⟩
    have := circ.size
    have := A.theta_even ht a
    have : ¬ 8 ≤ l.length := fun h => h8 _ (pane 8 h)
    omega
  refine ⟨u,z,by rwa [size] at circ,pane 6 size.ge,?_,?_,direct d p hl hb nr b hz hze⟩
  · rw [← size,uy]
    exact H.restrict_sub _ _ hzy
  intro i hi eq
  by_cases h : i < l.length
  · exact hzl (eq ▸ inside i h)
  rcases (show i = l.length ∨ i = l.length+1 by omega) with rfl|rfl
  · exact b.right_notMem (uy ▸ eq.symm ▸ hz)
  exact b.left_notMem (ux ▸ eq.symm ▸ hz)

end Chroma.Bare.ThetaArm
end

/- ATGeometry -/
section
namespace Chroma.Bare.Fan
open Finset Chroma.Frame
variable {V : Type} [DecidableEq V] {G : Frame V} {c y : ℕ → V}
  {i j : ℕ} {x z w u v a b : V}

/-- A triangle vertex cannot have a neighbour on a different triangle.
The only two triangular neighbours are its two partners. -/
theorem triangle_neighbours (H : Final G) (xu : u ∈ G.nb x) (xv : v ∈ G.nb x)
    (uv : v ∈ G.nb u) (xw : w ∈ G.nb x) (ht : G.HasTri w) : w = u ∨ w = v := by
  by_contra! hn
  obtain ⟨d,hd,he⟩ := H.adj_triangle xw ⟨_,xu,_,xv,uv⟩ ht
  rw [Board.SmallCore.full xu xv xw (G.ne uv) hn.1.symm hn.2.symm,
    mem_insert,mem_insert,mem_singleton] at hd
  rcases hd with rfl | rfl | rfl
  · exact hn.2 (Moore.unique H.four_free (G.ne xu).symm xw xv he (G.symm uv))
  · exact hn.1 (Moore.unique H.four_free (G.ne xv).symm xw xu he uv)
  exact G.loop _ he

structure Setup (G : Frame V) (c y : ℕ → V) : Prop extends Base G c y where
  final : Final G
  tri : ∀ i < 8, G.HasTri (y i)

/-- The two vertices of the triangle on spoke i other than its root y i. -/
structure Wing (G : Frame V) (y : ℕ → V) (i : ℕ) (x : V) : Prop where
  lt : i < 8
  edge : x ∈ G.nb (y i)
  tri : G.HasTri x

namespace Setup
variable (s : Setup G c y)
include s

theorem plain (hi : i < 8) : ¬ G.HasTri (c i) :=
  fun h => s.final.touch 8 (by decide) le_rfl c s.toCircuit ⟨i,hi,h⟩

theorem off (h : G.HasTri x) : x ∉ (range 8).image c := by
  intro hm
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
  exact s.plain (mem_range.mp hi) h

theorem cy (hi : i < 8) (hj : j < 8) : c i ≠ y j :=
  fun e => s.out _ hj (mem_image.mpr ⟨_,mem_range.mpr hi,e⟩)

theorem wy (h : Wing G y i x) (hj : j < 8) : x ≠ y j :=
  fun e => s.apart _ h.lt _ hj (e ▸ h.edge)

theorem pair (hi : i < 8) : ∃ u v, Wing G y i u ∧ Wing G y i v ∧ v ∈ G.nb u := by
  obtain ⟨u,hu,v,hv,uv⟩ := s.tri i hi
  exact ⟨u,v,⟨hi,hu,_,G.symm hu,_,uv,hv⟩,⟨hi,hv,_,G.symm hv,_,G.symm uv,hu⟩,uv⟩

theorem mate (h : Wing G y i x) : ∃ z, Wing G y i z ∧ z ∈ G.nb x := by
  obtain ⟨z,hz,he⟩ := s.final.adj_triangle h.edge (s.tri _ h.lt) h.tri
  exact ⟨z,⟨h.lt,hz,_,G.symm hz,_,G.symm he,h.edge⟩,he⟩

theorem near (h : Wing G y i x) (e : z ∈ G.nb x) (t : G.HasTri z) :
    z = y i ∨ Wing G y i z := by
  obtain ⟨w,hw,he⟩ := s.mate h
  rcases triangle_neighbours s.final (G.symm h.edge) he hw.edge e t with r | rfl
  · exact .inl r
  exact .inr hw

theorem same (h : Wing G y i x) (k : Wing G y j x) : i = j := by
  rcases s.near h (G.symm k.edge) (s.tri _ k.lt) with he | hw
  · exact s.injY (mem_range.mpr h.lt) (mem_range.mpr k.lt) he.symm
  exact (s.wy hw k.lt rfl).elim

theorem adjacent (h : Wing G y i x) (k : Wing G y j z) (e : z ∈ G.nb x) :
    i = j := by
  rcases s.near h e k.tri with he | hw
  · exact (s.wy k h.lt he).elim
  exact s.same hw k

theorem rowY (h : Wing G y i x) (k : Wing G y i z) (e : z ∈ G.nb x) :
    G.nb (y i) = {c i,x,z} :=
  Board.SmallCore.full (G.symm (s.spoke _ h.lt)) h.edge k.edge
    (fun he => s.plain h.lt (he.symm ▸ h.tri))
    (fun he => s.plain h.lt (he.symm ▸ k.tri)) (G.ne e)

theorem atY (hi : i < 8) (e : x ∈ G.nb (y i)) : x = c i ∨ Wing G y i x := by
  obtain ⟨u,v,hu,hv,uv⟩ := s.pair hi
  rw [s.rowY hu hv uv,mem_insert,mem_insert,mem_singleton] at e
  rcases e with he | rfl | rfl
  · exact .inl he
  · exact .inr hu
  exact .inr hv

theorem rowC (hi : i < 8) :
    G.nb (c i) = {c (behind 8 i), c (OS.roll 8 i), y i} := by
  have hb : behind 8 i < 8 := by unfold behind; split <;> omega
  have hr := OS.roll_lt s.toCircuit.pos i
  have e := s.edge _ hb
  have eq : OS.roll 8 (behind 8 i) = i := by unfold behind OS.roll; split_ifs <;> omega
  rw [eq] at e
  exact Board.SmallCore.full (G.symm e) (s.edge _ hi) (s.spoke _ hi)
    (s.toCircuit.no_reverse hb hi (congrArg c eq)).symm (s.cy hb hi) (s.cy hr hi)

theorem neighbour_off (h : Wing G y i x) (e : z ∈ G.nb x) : z ∉ (range 8).image c := by
  intro hm
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
  exact s.wy h (mem_range.mp hj) (s.unique _ (mem_range.mp hj) _ (G.symm e) (s.off h.tri))

theorem third (h : Wing G y i x) (k : Wing G y i z) (e : z ∈ G.nb x) :
    ∃ w ∈ G.nb x, ¬ G.HasTri w := by
  have hsub : ¬ G.nb x ⊆ {y i,z} := by
    intro hn
    have ht := card_le_card hn
    rw [s.final.cubic _ (G.src e),card_pair (G.ne k.edge)] at ht
    omega
  obtain ⟨w,hw,hn⟩ := not_subset.mp hsub
  rw [mem_insert,mem_singleton] at hn
  exact ⟨w,hw,fun ht => hn (triangle_neighbours s.final (G.symm h.edge) e k.edge hw ht)⟩

end Setup

/-- The last triangle y 7,u,v and the other neighbours a,b of u,v. -/
structure Scene (G : Frame V) (c y : ℕ → V) (u v a b : V) : Prop extends Setup G c y where
  hu : Wing G y 7 u
  hv : Wing G y 7 v
  uv : v ∈ G.nb u
  ua : a ∈ G.nb u
  vb : b ∈ G.nb v
  na : ¬ G.HasTri a
  nb : ¬ G.HasTri b

theorem Setup.scene (s : Setup G c y) : ∃ u v a b, Scene G c y u v a b := by
  obtain ⟨u,v,hu,hv,uv⟩ := s.pair (i := 7) (by decide)
  obtain ⟨a,ua,na⟩ := s.third hu hv uv
  obtain ⟨b,vb,nb⟩ := s.third hv hu (G.symm uv)
  exact ⟨u,v,a,b,s,hu,hv,uv,ua,vb,na,nb⟩

namespace Scene
variable (t : Scene G c y u v a b)
include t

theorem ane (h : G.HasTri x) : a ≠ x := fun e => t.na (e.symm ▸ h)

theorem bne (h : G.HasTri x) : b ≠ x := fun e => t.nb (e.symm ▸ h)

theorem nea : a ≠ b := by
  intro e
  exact t.ane (t.tri _ t.hu.lt)
    (Moore.unique t.final.four_free (G.ne t.uv).symm t.ua (G.symm t.hu.edge)
      (G.symm (e.symm ▸ t.vb)) t.hv.edge)

theorem apartAB : b ∉ G.nb a :=
  fun e => t.final.four_free (Moore.four t.uv t.vb (G.symm e) (G.symm t.ua)
    (t.bne t.hu.tri).symm (t.ane t.hv.tri).symm)

theorem rowU : G.nb u = {y 7,v,a} :=
  Board.SmallCore.full (G.symm t.hu.edge) t.uv t.ua (G.ne t.hv.edge)
    (t.ane (t.tri _ t.hu.lt)).symm (t.ane t.hv.tri).symm

theorem rowV : G.nb v = {y 7,u,b} :=
  Board.SmallCore.full (G.symm t.hv.edge) (G.symm t.uv) t.vb (G.ne t.hu.edge)
    (t.bne (t.tri _ t.hu.lt)).symm (t.bne t.hu.tri).symm

end Scene
end Chroma.Bare.Fan
end

/- BareCold -/
section
namespace Chroma.Bare
open Finset OS

variable {V : Type} [DecidableEq V] {G : Frame V} {B S : Finset V}
  {f c y u w : ℕ → V} {m : ℕ → Label} {k i : ℕ}

/-- In a subcubic graph, two distinct neighbours free of triangles
leave at most one neighbour in a triangle. -/
theorem two_plain {x a b : V} (ha : a ∈ G.nb x) (na : ¬ G.HasTri a)
    (hb : b ∈ G.nb x) (nb : ¬ G.HasTri b) (ne : a ≠ b)
    {d e : V} (hd : d ∈ G.nb x) (td : G.HasTri d) (he : e ∈ G.nb x)
    (te : G.HasTri e) : d = e := by
  rw [Board.SmallCore.full ha hb hd ne (fun h => na (h.symm ▸ td))
    (fun h => nb (h.symm ▸ td)),mem_insert,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · exact (na te).elim
  · exact (nb te).elim
  rfl

theorem plain_of_two {x a b : V} (ha : a ∈ G.nb x) (na : ¬ G.HasTri a)
    (hb : b ∈ G.nb x) (nb : ¬ G.HasTri b) (ne : a ≠ b) : ¬ G.HasTri x := by
  rintro ⟨d,hd,e,he,de⟩
  exact G.ne de (two_plain ha na hb nb ne hd ⟨_,G.symm hd,_,de,he⟩
    he ⟨_,G.symm he,_,G.symm de,hd⟩)

/-- The two Z ports are neighbours of the ordinary root, distinct from
the vertex of the octagon. -/
theorem Stage.z_info (p : Stage G c y S f) {t : ℕ} (ht : 13 ≤ t)
    (lim : t < board.length) : f t ∈ G.nb (y 7) ∧ f t ≠ c 7 := by
  have top : board.length = 15 := rfl
  have ez : t ∈ (board[12]?).getD [] := by
    rcases (show t = 13 ∨ t = 14 by omega) with rfl|rfl <;> decide +kernel
  rw [← p.root.2.2.2.2,← p.main 7 (by decide)]
  refine ⟨(p.layout.edge 12 (by omega) t ez).2,?_⟩
  intro h
  have := p.layout.inj t lim 7 (by omega) h
  omega

/-- An outer neighbour of a triangular row cannot lie on a triangle. -/
theorem Row.outer_plain (r : Row G B f k 3 u w m) (H : Final G) (hi : i < 3)
    {x : V} (e : x ∈ G.nb (u i)) (outside : ∀ j < 3, x ≠ u j) : ¬ G.HasTri x := by
  intro t
  have d := (r.ring.resolve_left (by decide)).2
  have h := d.edge _ (roll_lt d.pos (roll 3 i))
  rw [show roll 3 (roll 3 (roll 3 i)) = i by interval_cases i <;> rfl] at h
  have hr := roll_lt d.pos i
  rcases Fan.triangle_neighbours H (G.restrict_sub B _ (d.edge i hi))
    (G.symm (G.restrict_sub B _ h)) (G.restrict_sub B _ (d.edge _ hr)) e t with a|a
  · exact outside _ hr a
  exact outside _ (roll_lt d.pos _) a

/-- If a triangular leaf touches a Z port directly, the port lies off
every triangle. For a split mark the intervening vertex lies off every
triangle, so the Z port has two triangle-free neighbours. -/
theorem Fault.cold (p : Fault G c y S f B) (r : Row G B f k 3 u w m)
    (hi : i < k) (t : ℕ) (h : 13 ≤ t) (ht : (m i).1 = t ∨ (m i).2 = t) :
    ¬ G.HasTri (f t) := by
  have a := r.mark i hi
  have port : t ∈ ports ∧ f t ∈ G.nb (w i) := by
    rcases ht with rfl|rfl
    · exact ⟨a.1.1,a.2.2.1⟩
    exact ⟨a.1.2.1,a.2.2.2⟩
  have lim := Draw.port_lt port.1
  have n := (r.ring.resolve_left (by decide)).1
  have iw := hi.trans_le n
  by_cases he : w i = u i
  · apply r.outer_plain p.final iw (he ▸ port.2)
    intro j hj
    exact (p.fresh_board (Draw.in_B r (Draw.reach_u (by omega : j < max k 3))) t lim).symm
  have e := G.restrict_sub B _ ((r.pane.contact i hi).leaf he).1
  have nw := r.outer_plain p.final iw e (fun _ hj => Draw.leaf_fresh r hi he (by omega))
  refine plain_of_two (G.symm port.2) nw (G.symm (p.z_info h lim).1) p.naked.2 ?_
  rw [← p.root.2.2.2.2]
  exact p.fresh_board (Draw.in_B r (Draw.reach_w hi)) 12 (by decide +kernel)

end Chroma.Bare
end

/- ATArea -/
section
namespace Chroma.Bare.Fan
open Finset Chroma.Frame
variable {V : Type} [DecidableEq V] {G : Frame V} {c y : ℕ → V}
  {i j : ℕ} {x z w u v a b : V} {S : Finset V}

/-- The five spoke roots retained with the octagon. -/
def tips : Finset ℕ := {1,2,4,5,7}

theorem tip_lt (h : i ∈ tips) : i < 8 :=
  (show ∀ j ∈ tips, j < 8 by decide) i h

theorem other_tip (hi : i < 8) (h : i ∉ tips) : i = 0 ∨ i = 3 ∨ i = 6 :=
  (show ∀ j < 8, j ∉ tips → j = 0 ∨ j = 3 ∨ j = 6 by decide) i hi h

def area (c y : ℕ → V) (u v b : V) :=
  insert b (insert v (insert u ((range 8).image c ∪ tips.image y)))

theorem mem_area : x ∈ area c y u v b ↔ x = b ∨ x = v ∨ x = u ∨
    (∃ i < 8, c i = x) ∨ ∃ i ∈ tips, y i = x := by
  simp only [area,mem_insert,mem_union,mem_image,mem_range]

theorem insideB : b ∈ area c y u v b := mem_area.mpr (.inl rfl)
theorem insideV : v ∈ area c y u v b := mem_area.mpr (.inr (.inl rfl))
theorem insideU : u ∈ area c y u v b := mem_area.mpr (.inr (.inr (.inl rfl)))
theorem insideC (hi : i < 8) : c i ∈ area c y u v b :=
  mem_area.mpr (.inr (.inr (.inr (.inl ⟨i,hi,rfl⟩))))
theorem insideY (hi : i ∈ tips) : y i ∈ area c y u v b :=
  mem_area.mpr (.inr (.inr (.inr (.inr ⟨i,hi,rfl⟩))))

private theorem cut_two (e : G.nb x = {u,v,a}) (hu : u ∈ S) (hv : v ∈ S) (ha : a ∉ S) :
    G.nb x ∩ S = {u,v} := by
  ext z
  rw [e,mem_inter,mem_insert,mem_insert,mem_singleton,mem_insert,mem_singleton]
  constructor
  · rintro ⟨h|h|rfl,hz⟩
    · exact .inl h
    · exact .inr h
    exact (ha hz).elim
  rintro (rfl | rfl)
  · exact ⟨.inl rfl,hu⟩
  exact ⟨.inr (.inl rfl),hv⟩

private theorem cut_three (e : G.nb x = {u,v,a}) (hu : u ∈ S) (hv : v ∈ S) (ha : a ∈ S) :
    G.nb x ∩ S = {u,v,a} := by
  rw [e]
  exact inter_eq_left.mpr (insert_subset hu (insert_subset hv (singleton_subset_iff.mpr ha)))

namespace Scene
variable (t : Scene G c y u v a b)
include t

theorem area_sub : area c y u v b ⊆ G.verts := by
  intro x hx
  rcases mem_area.mp hx with rfl | rfl | rfl | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · exact G.sub t.vb
  · exact G.sub t.uv
  · exact G.src t.uv
  · exact G.src (t.spoke _ hi)
  exact G.sub (t.spoke _ (tip_lt hi))

theorem wing_out (h : Wing G y i x) (hi : i ≠ 7) : x ∉ area c y u v b := by
  intro hx
  rcases mem_area.mp hx with eq | eq | eq | ⟨j,hj,eq⟩ | ⟨j,hj,eq⟩
  · exact t.bne h.tri eq.symm
  · exact hi (t.same h (eq.symm ▸ t.hv))
  · exact hi (t.same h (eq.symm ▸ t.hu))
  · exact t.off h.tri (mem_image.mpr ⟨_,mem_range.mpr hj,eq⟩)
  exact t.wy h (tip_lt hj) eq.symm

theorem root_out (hi : i < 8) (hn : i ∉ tips) : y i ∉ area c y u v b := by
  intro hx
  rcases mem_area.mp hx with eq | eq | eq | ⟨j,hj,eq⟩ | ⟨j,hj,eq⟩
  · exact t.bne (t.tri _ hi) eq.symm
  · exact t.wy t.hv hi eq.symm
  · exact t.wy t.hu hi eq.symm
  · exact t.cy hj hi eq
  exact hn (t.injY (mem_range.mpr (tip_lt hj)) (mem_range.mpr hi) eq ▸ hj)

theorem a_out : a ∉ area c y u v b := by
  intro hx
  rcases mem_area.mp hx with eq | eq | eq | ⟨j,hj,eq⟩ | ⟨j,hj,eq⟩
  · exact t.nea eq
  · exact t.ane t.hv.tri eq
  · exact t.ane t.hu.tri eq
  · exact t.neighbour_off t.hu t.ua (mem_image.mpr ⟨_,mem_range.mpr hj,eq⟩)
  exact t.ane (t.tri _ (tip_lt hj)) eq.symm

theorem area_card : (area c y u v b).card = 16 := by
  let C := (range 8).image c
  let Y := tips.image y
  have dis : Disjoint C Y := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact t.out _ (tip_lt hj) hx
  have wing {x : V} (h : Wing G y 7 x) : x ∉ C ∪ Y := by
    intro hm
    rcases mem_union.mp hm with e | e
    · exact t.off h.tri e
    obtain ⟨j,hj,rfl⟩ := mem_image.mp e
    exact t.wy h (tip_lt hj) rfl
  have hb : b ∉ insert v (insert u (C ∪ Y)) := by
    intro hm
    rw [mem_insert,mem_insert,mem_union] at hm
    rcases hm with e|e|e|e
    · exact t.bne t.hv.tri e
    · exact t.bne t.hu.tri e
    · exact t.neighbour_off t.hv t.vb e
    obtain ⟨j,hj,rfl⟩ := mem_image.mp e
    exact t.nb (t.tri _ (tip_lt hj))
  have hv : v ∉ insert u (C ∪ Y) := fun hx =>
    (mem_insert.mp hx).elim (G.ne t.uv).symm (wing t.hv)
  have hy : Set.InjOn y (↑tips : Set ℕ) :=
    t.injY.mono (fun _ h => mem_range.mpr (tip_lt h))
  rw [area,card_insert_of_notMem hb,card_insert_of_notMem hv,card_insert_of_notMem (wing t.hu),
    card_union_of_disjoint dis,card_image_of_injOn t.inj,card_image_of_injOn hy,card_range]
  decide

theorem ring_two (hi : i < 8) (hn : i ∉ tips) :
    G.nb (c i) ∩ area c y u v b = {c (behind 8 i),c (OS.roll 8 i)} :=
  cut_two (t.rowC hi) (insideC (by unfold behind; split <;> omega))
    (insideC (OS.roll_lt t.toCircuit.pos _)) (t.root_out hi hn)

theorem ring_three (hi : i ∈ tips) :
    G.nb (c i) ∩ area c y u v b = {c (behind 8 i),c (OS.roll 8 i),y i} :=
  cut_three (t.rowC (tip_lt hi))
    (insideC (by have := tip_lt hi; unfold behind; split <;> omega))
    (insideC (OS.roll_lt t.toCircuit.pos _)) (insideY hi)

theorem root_one (hi : i ∈ tips) (hn : i ≠ 7) :
    G.nb (y i) ∩ area c y u v b = {c i} := by
  ext x
  rw [mem_inter,mem_singleton]
  constructor
  · intro h
    exact (t.atY (tip_lt hi) h.1).resolve_right (fun w => t.wing_out w hn h.2)
  rintro rfl
  exact ⟨G.symm (t.spoke _ (tip_lt hi)),insideC (tip_lt hi)⟩

theorem root_three : G.nb (y 7) ∩ area c y u v b = {c 7,u,v} :=
  cut_three (t.rowY t.hu t.hv t.uv) (insideC (by decide)) insideU insideV

theorem u_two : G.nb u ∩ area c y u v b = {y 7,v} :=
  cut_two t.rowU (insideY (by decide)) insideV t.a_out

theorem v_three : G.nb v ∩ area c y u v b = {y 7,u,b} :=
  cut_three t.rowV (insideY (by decide)) insideU insideB

theorem b_one : G.nb b ∩ area c y u v b = {v} := by
  ext x
  rw [mem_inter,mem_singleton]
  constructor
  · rintro ⟨he,hi⟩
    rcases mem_area.mp hi with rfl | eq | rfl | ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
    · exact (G.loop _ he).elim
    · exact eq
    · have hb := G.symm he
      rw [t.rowU,mem_insert,mem_insert,mem_singleton] at hb
      exact (hb.elim (t.bne (t.tri _ t.hu.lt))
        (fun z => z.elim (t.bne t.hv.tri) t.nea.symm)).elim
    · exact (t.bne (t.tri _ hj)
        (t.unique _ hj _ (G.symm he) (t.neighbour_off t.hv t.vb))).elim
    rcases t.atY (tip_lt hj) (G.symm he) with eq | w
    · exact (t.neighbour_off t.hv t.vb
        (mem_image.mpr ⟨_,mem_range.mpr (tip_lt hj),eq.symm⟩)).elim
    exact (t.nb w.tri).elim
  rintro rfl
  exact ⟨G.symm t.vb,insideV⟩

end Scene
end Chroma.Bare.Fan
end

/- BareScanRings -/
section
namespace Chroma.Bare.Scan

def rowR2Q3 : List ℕ :=
  [
    37,51,52,53,54,55,71,72,86,87,88,89,103,104,135,136,137,138,
    141,142,161,171,173,174,175,176,226,227,228,235,236,243,258,259,260,267,
    268,275,292,307,324,339,357,359,360,371,372,373,374,375,376,377,391,392,
    420,421,435,452,453,467,485,499,517,531,609,615,616,617,618,619,621,622,
    623,624,641,651,673,683,705,706,715,737,738,747,770,779,802,811]

private def xsR2Q3P0 : List ℕ :=
  [
    32,33,66,67,73,77,128,129,130,225,231,263,401,419,492,642,653,685,
    687,717,749]
private theorem xsR2Q3P0Out : Excluded 2 3 xsR2Q3P0 :=
  blocked 2 3 xsR2Q3P0
  [
    4173398273,4337472,4337480,2554716945,633355524160795,642151617183003,
    19141470013898219,19422944990608875,318966099131675,19422880837680619,4337512,3896896865,
    19776985730924011,107795710524699,19782450036620779,19459264517520875,5239075433,648040352890139,
    648040352890139,5239075433,648040352890139]
  (by decide +kernel)

private theorem ledgerR2Q3 :
    ledger 2 rowR2Q0 rowR2Q3 (xsR2Q3P0) = true := by decide +kernel

theorem passR2Q3 : Layer 2 3 rowR2Q3 :=
  close passR2Q0 (xsR2Q3P0Out) ledgerR2Q3

def rowR3Q3 : List ℕ :=
  [
    7539,7787,8563,8811,11507,11539,11879,11880,19691,19723,19815,19816]

private def xsR3Q3P0 : List ℕ :=
  [
    1641,2221,2284,2733,2753,2797,4169,4173,4205,4233,4237,4321,4322,4331,4588,4801,4811,4813,
    4845,4875,5153,5193,5345,5539,7234,7235,7266,7297,7298,7309,7329,7330,7339,7394,7395,7403,
    7404,7777,7789,7791]
private theorem xsR3Q3P0Out : Excluded 3 3 xsR3Q3P0 :=
  blocked 3 3 xsR3Q3P0
  [
    4962189569,642151618198811,642151618198811,648040352890139,2277843465,648040352890139,
    633355524160795,642151617183003,4425335833,4583504,4583504,19422880837680619,
    318966100147483,18657684897709547,645589773073691,645589773041947,680774145130779,5239075433,
    648040352890139,675276586991899,4337472,633355524160795,19422880837680619,4172063769,
    4337480,2554716945,2546336529,19422944990608875,318966099131675,4845928,
    18296980930870763,19459264342408683,17281238345236971,4583528,4583528,4583528,
    4583528,18296980930870763,4845928,4845928]
  (by decide +kernel)

private def xsR3Q3P1 : List ℕ :=
  [
    8269,8301,8333,8335,8418,8419,8427,8428,8591,8593,8813,8815,12515,13473,13921,15488,15489,15521,
    15969,16785,17025,17089,19488,19489,19681,20513,20898,21581,21903,21922,21923,21996,22561,22657,23629,23661,
    23971]
private theorem xsR3Q3P1Out : Excluded 3 3 xsR3Q3P1 :=
  blocked 3 3 xsR3Q3P1
  [
    3904785761,3904785761,3904785761,3904785761,3904769377,3904769377,
    3904769377,3904769377,3904785761,3904785761,3904785761,3904785761,
    107795711540507,4861760,5123904,1178517126427,282653493837083,282653493837083,
    282653527391515,636696305089819,282653527391515,282653527391515,4173398273,4337472,
    19422880837680619,4337472,5246947945,642151617183003,648040387460379,318901943057691,
    4174201881,683224759517467,4337472,356425999565083,642151617183003,642151415856411,
    107795710524699]
  (by decide +kernel)

private theorem ledgerR3Q3 :
    ledger 3 rowR3Q0 rowR3Q3 (xsR3Q3P0 ++ xsR3Q3P1) = true := by decide +kernel

theorem passR3Q3 : Layer 3 3 rowR3Q3 :=
  close passR3Q0 (xsR3Q3P0Out |>.append xsR3Q3P1Out) ledgerR3Q3

def rowR4Q5 : List ℕ :=
  []

private def xsR4Q5P0 : List ℕ :=
  [
    70349,70381,70881,72833,72865,72940,73313,73869,73955,73964,74349,133356,135393,135403,138466,138475,139341,139490,
    139499,144545,146114,147857,148161,153633,154018,155042,180865,232129,233543,234529,236611,236642,236673,236674,237153,237163,
    248865,249191,249250,263311]
private theorem xsR4Q5P0Out : Excluded 4 5 xsR4Q5P0 :=
  blocked 4 5 xsR4Q5P0
  [
    718720417250755,631216468195393107,21674751723847227,21674751723847227,21674751723847227,4719505513,
    21674751723847227,18732807541603899,2572018449,549293513949635,18732807541603899,670622964933738067,
    4995289425,4995289425,4719505513,4719505513,18732807541603899,549293513949635,
    549293513949635,5516193601,670229346616098387,22099233005387323,670193098165861971,4442451777,
    718721525465539,630822913933164115,670193098165861971,5507019369,4878184,4442451777,
    4995289449,4995289449,4995289449,4995289449,4995289449,4995289449,
    4442451777,4878184,5507019369,22110507294539323]
  (by decide +kernel)

private def xsR4Q5P1 : List ℕ :=
  [
    263343,263791,264295,264365,264897,265921,266311,266317,266349,266732,266945,266955,267341,269378,269379,269410,269441,269442,
    269921,269931,275074,281959,282018,400611,401635,408704,496801,514177,528609,529089,543969,546945,629995,631019,689327,690349,
    690412,700642,701601,701602]
private theorem xsR4Q5P1Out : Excluded 4 5 xsR4Q5P1 :=
  blocked 4 5 xsR4Q5P1
  [
    22110507294539323,22110507294539323,3914198369,22110507294539323,18297051970911803,18297045528460859,
    3914198369,22110507294539323,549293371015619,19893891855008315,19858707482919483,19893891855008315,
    22110507294539323,4442451785,688895878610371,688895677480387,580115273008579,580115273008579,
    580115273008579,580115273008579,19858707482919483,3914198369,19858707482919483,4719505513,
    549293513949635,21393495790468667,4719505497,718722628601283,19611392528597563,630786601427517011,
    19611393602339387,630786601427517011,4719505513,549293513949635,670624097697807955,670622964933738067,
    19611393602339387,19611393602339387,5516193601,670229346582543955]
  (by decide +kernel)

private def xsR4Q5P2 : List ℕ :=
  [
    703649,725069,757833,757837,757985,757995,769153]
private theorem xsR4Q5P2Out : Excluded 4 5 xsR4Q5P2 :=
  blocked 4 5 xsR4Q5P2
  [
    670193098132307539,5793248361,8397609702437459,631222356998209107,19611392528597563,19611393602339387,
    670193098132307539]
  (by decide +kernel)

private theorem ledgerR4Q5 :
    ledger 4 rowR4Q0 rowR4Q5 (xsR4Q5P0 ++ xsR4Q5P1 ++ xsR4Q5P2) = true := by decide +kernel

theorem passR4Q5 : Layer 4 5 rowR4Q5 :=
  close passR4Q0 (xsR4Q5P0Out |>.append xsR4Q5P1Out |>.append xsR4Q5P2Out) ledgerR4Q5

def rowR6Q7 : List ℕ :=
  []

private def xsR6Q7P0 : List ℕ :=
  [
    53713987,53746755,69475457,69475937,74697761,75642017,75651105,75746337,136584801,138681410,170105985,170138753,541105314]
private theorem xsR6Q7P0Out : Excluded 6 7 xsR6Q7P0 :=
  blocked 6 7 xsR6Q7P0
  [
    580186314032411,3422390449375803,71759966086427,71759966086427,37714828730651,18775933312056891,
    37714828730651,37714828730651,6043907153,761534796315931,580186314032411,21383373684285816467,
    24226179265642043]
  (by decide +kernel)

private theorem ledgerR6Q7 :
    ledger 6 rowR6Q0 rowR6Q7 (xsR6Q7P0) = true := by decide +kernel

theorem passR6Q7 : Layer 6 7 rowR6Q7 :=
  close passR6Q0 (xsR6Q7P0Out) ledgerR6Q7

def rowR6Q8 : List ℕ :=
  [
    37986373,38018117,170107009,170138753]

private def xsR6Q8P0 : List ℕ :=
  [
    53713987,53746755,69475457,69475937,74697761,75642017,75651105,75746337,136584801,138681410,170105985,541105314]
private theorem xsR6Q8P0Out : Excluded 6 8 xsR6Q8P0 :=
  blocked 6 8 xsR6Q8P0
  [
    15216920571233771,586638542427490899,21463858230732267,21463858230732267,18052113345520107,838467384839257683,
    18052113345520107,18052113345520107,386802268619915899,10930953309928939,15216920571233771,6347476809]
  (by decide +kernel)

private theorem ledgerR6Q8 :
    ledger 6 rowR6Q0 rowR6Q8 (xsR6Q8P0) = true := by decide +kernel

theorem passR6Q8 : Layer 6 8 rowR6Q8 :=
  close passR6Q0 (xsR6Q8P0Out) ledgerR6Q8

end Chroma.Bare.Scan
end

/- BareScan -/
section
namespace Chroma.Bare
open Scan
variable {V : Type} [DecidableEq V] {G : Frame V} {c y f u w : ℕ → V}
  {S B : Finset V} {m : ℕ → Label} {k q : ℕ}

namespace Scan

theorem Hit.word {z : ℕ} (h : Hit k m z) :
    (List.range k).map m = read k z := by
  apply List.map_congr_left
  intro i hi
  exact (h i (List.mem_range.mp hi)).2

private theorem half_ok : (rowR2Q3.all fun x =>
    let a := char (digit x 0)
    let b := char (digit x 1)
    halves.contains (a,b) || halves.contains (b,a)) = true := by decide +kernel

private theorem whole_ok : (rowR3Q3.all fun x =>
    let l := read 3 x
    l.contains (8,9) && l.contains (10,11) &&
    (l.contains (13,13) || l.contains (14,14))) = true := by decide +kernel

private theorem arm_ok : (rowR6Q8.all fun x => full.contains (read 6 x)) = true := by
  decide +kernel

end Scan

/-- The possible single contacts are independent of the length of the row. -/
theorem Fault.row_letter (F : Fault G c y S f B) (r : Row G B f k q u w m)
    (i : ℕ) (hi : i < k) : m i ∈ letters := by
  obtain ⟨u',w',s⟩ := r.slice i 1 hi
  obtain ⟨z,_,h⟩ := one F (s.takeRow le_rfl)
  obtain ⟨lt,eq⟩ := h 0 (by decide)
  change m i = _ at eq
  have lt' : digit z 0 < letters.length := lt
  rw [eq,char,List.getD_eq_getElem _ _ lt']
  exact List.getElem_mem lt'

theorem Fault.no_eight (F : Fault G c y S f B) (r : Row G B f 8 0 u w m) : False := by
  obtain ⟨z,h,_⟩ := passR8Q0 F r
  exact List.not_mem_nil h

theorem Fault.no_five (F : Fault G c y S f B) (r : Row G B f 4 5 u w m) : False := by
  obtain ⟨z,h,_⟩ := passR4Q5 F r
  exact List.not_mem_nil h

theorem Fault.no_seven (F : Fault G c y S f B) (r : Row G B f 6 7 u w m) : False := by
  obtain ⟨z,h,_⟩ := passR6Q7 F r
  exact List.not_mem_nil h

theorem Fault.half_table (F : Fault G c y S f B) (r : Row G B f 2 3 u w m) :
    (m 0,m 1) ∈ halves ∨ (m 1,m 0) ∈ halves := by
  obtain ⟨z,h,p⟩ := passR2Q3 F r
  rw [(p 0 (by decide)).2,(p 1 (by decide)).2]
  simpa only [Bool.or_eq_true,List.contains_iff_mem] using List.all_eq_true.mp half_ok _ h

theorem Fault.whole_table (F : Fault G c y S f B) (r : Row G B f 3 3 u w m) :
    (8,9) ∈ [m 0,m 1,m 2] ∧ (10,11) ∈ [m 0,m 1,m 2] ∧
    ((13,13) ∈ [m 0,m 1,m 2] ∨ (14,14) ∈ [m 0,m 1,m 2]) := by
  obtain ⟨z,h,p⟩ := passR3Q3 F r
  have t := List.all_eq_true.mp whole_ok _ h
  simp only [Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem,and_assoc,← p.word] at t
  exact t

theorem Fault.six_oct (F : Fault G c y S f B) (r : Row G B f 6 8 u w m) :
    (List.range 6).map m ∈ full := by
  obtain ⟨z,h,p⟩ := passR6Q8 F r
  rw [p.word]
  exact List.contains_iff_mem.mp (List.all_eq_true.mp arm_ok _ h)

theorem Fault.six_direct (F : Fault G c y S f B) (r : Row G B f 6 8 u w m)
    (_hd : ∀ i < 6, (m i).1 = (m i).2) : (List.range 6).map m ∈ full :=
  F.six_oct r

end Chroma.Bare
end

/- TagWindow -/
section
namespace Chroma.Bare.Tags
open Finset

variable {V : Type} {G W : Frame V} {p : V} {P Y L D : V → Prop}
    {x y z : V} {v w : ℕ → V} {k : ℕ}

theorem two (h : Tags G W p P Y L D) (r : W.Contact x y) : (W.nb x).card = 2 := by
  rcases r with ⟨_,e⟩ | ⟨e,_,d⟩
  · exact e
  have := h.degree _ (W.sub e)
  omega

private theorem besideP (h : Tags G W p P Y L D) (px : P x)
    (xy : y ∈ W.nb x) (dy : (W.nb y).card = 2) : x = p ∧ D y := by
  rcases h.cases _ (W.sub xy) dy with py|yy|ly|hy
  · exact (h.pp px py xy).elim
  · exact (h.py px yy xy).elim
  · exact (h.pl px ly xy).elim
  exact ⟨h.pd px hy xy,hy⟩

/-- Two adjacent marks outside YY pairs force the distinguished P vertex. -/
theorem nonY_pair (h : Tags G W p P Y L D) (xy : y ∈ W.nb x)
    (dx : (W.nb x).card = 2) (dy : (W.nb y).card = 2) (nx : ¬ Y x) (ny : ¬ Y y) :
    (P x ∧ x = p) ∨ (P y ∧ y = p) := by
  by_cases px : P x
  · exact .inl ⟨px,(h.besideP px xy dy).1⟩
  by_cases py : P y
  · exact .inr ⟨py,(h.besideP py (W.symm xy) dx).1⟩
  rcases ((h.cases _ (W.src xy) dx).resolve_left px).resolve_left nx with lx | hx <;>
    rcases ((h.cases _ (W.sub xy) dy).resolve_left py).resolve_left ny with ly | hy
  · exact (W.ne xy (h.lone lx ly)).elim
  · exact (h.ld lx hy xy).elim
  · exact (h.ld ly hx (W.symm xy)).elim
  exact (h.dd hx hy xy).elim

private theorem besideYY (h : Tags G W p P Y L D) (dx : (W.nb x).card = 2)
    (xy : y ∈ W.nb x) (yz : z ∈ W.nb y) (ne : x ≠ z) (yy : Y y) (zy : Y z) :
    L x ∨ D x := by
  rcases h.cases _ (W.src xy) dx with px|yx|e
  · exact (h.py px yy xy).elim
  · exact (ne (h.yuniq yy yx zy (W.symm xy) yz)).elim
  exact e

private theorem diff (a : W.Pane k v w) {i j : ℕ} (h : i < j) (hj : j < k) : v i ≠ v j :=
  fun e => h.ne (a.inj (mem_range.mpr (h.trans hj)) (mem_range.mpr hj) e)

private theorem no_inner_pair (h : Tags G W p P Y L D) (a : W.Pane k v w)
    (i : ℕ) (hi : i+3 < k) (yl : Y (v (i+1))) (yr : Y (v (i+2))) : False := by
  have ab := a.edge i (by omega)
  have bc := a.edge (i+1) (by omega)
  have cd := a.edge (i+2) hi
  have ac : v i ≠ v (i+2) := diff a (by omega) (by omega)
  have ad : v i ≠ v (i+3) := diff a (by omega) hi
  have bd : v (i+1) ≠ v (i+3) := diff a (by omega) hi
  refine h.path (h.besideYY (h.two (a.contact i (by omega))) ab bc ac yl yr) yl yr
    (h.besideYY (h.two (a.contact (i+3) hi)) (W.symm cd) (W.symm bc) bd.symm yr yl)
    ab bc cd ?_
  simp [W.ne ab,W.ne bc,W.ne cd,ac,ad,bd]

variable [DecidableEq V]

/-- At the center of five consecutive degree-two vertices, Y forces a
forbidden four-vertex segment and P forces an edge between two D vertices. -/
private theorem middle (h : Tags G W p P Y L D) (a : W.Pane k v w)
    (i : ℕ) (hi : i+4 < k) : ¬ P (v (i+2)) ∧ ¬ Y (v (i+2)) := by
  have dl := h.two (a.contact (i+1) (by omega))
  have dc := h.two (a.contact (i+2) (by omega))
  have dr := h.two (a.contact (i+3) (by omega))
  have l := W.symm (a.edge (i+1) (by omega))
  have r := a.edge (i+2) (by omega)
  have eq : ({v (i+1), v (i+3)} : Finset V) = W.nb (v (i+2)) :=
    eq_of_subset_of_card_le (insert_subset l (singleton_subset_iff.mpr r))
      (by rw [dc,card_pair (diff a (by omega : i+1 < i+3) (by omega))])
  constructor
  · intro pc
    have allD : ∀ z ∈ W.nb (v (i+2)), D z := by
      intro z hz
      rw [← eq,mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact (h.besideP pc l dl).2
      exact (h.besideP pc r dr).2
    obtain ⟨u,hu,t,ht,ut⟩ := h.ptri pc
    exact h.dd (allD u hu) (allD t ht) ut
  intro yc
  obtain ⟨z,hz,yz⟩ := h.ypair yc
  rw [← eq,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact h.no_inner_pair a i (by omega) yz yc
  exact h.no_inner_pair a (i+1) hi yc yz

theorem no_window (h : Tags G W p P Y L D) : ¬ W.MarkWindow 6 := by
  rintro ⟨v,w,a⟩
  have u := h.middle a 0 (by decide)
  have t := h.middle a 1 (by decide)
  rcases h.nonY_pair (a.edge 2 (by decide)) (h.two (a.contact 2 (by decide)))
      (h.two (a.contact 3 (by decide))) u.2 t.2 with hx|hy
  · exact u.1 hx.1
  exact t.1 hy.1

end Chroma.Bare.Tags
end

/- TriLeaf -/
section
namespace Chroma.Bare.Tags
open Finset

variable {V : Type} [DecidableEq V] {G W : Frame V} {p : V} {P Y L D : V → Prop}
    {v w : ℕ → V} {d : ℕ} {S T : Finset V}

/-- A triangular end has exactly two marks and contains the distinguished P. -/
private theorem triangle (h : Tags G W p P Y L D) (hd : d ≤ 1) (c : W.Circuit 3 v)
    (a : W.Pane (3-d) v w) : p ∈ (range 3).image v ∧ d = 1 := by
  have xy : v 1 ∈ W.nb (v 0) := c.edge 0 (by decide)
  have yz : v 2 ∈ W.nb (v 1) := c.edge 1 (by decide)
  have zx : v 0 ∈ W.nb (v 2) := c.edge 2 (by decide)
  have nx : ¬ Y (v 0) := fun e => h.yntri e ⟨_,xy,_,W.symm zx,yz⟩
  have ny : ¬ Y (v 1) := fun e => h.yntri e ⟨_,yz,_,W.symm xy,zx⟩
  have nz : ¬ Y (v 2) := fun e => h.yntri e ⟨_,zx,_,W.symm yz,xy⟩
  have dx := h.two (a.contact 0 (by omega))
  have dy := h.two (a.contact 1 (by omega))
  have q := h.nonY_pair xy dx dy nx ny
  constructor
  · rcases q with e|e
    · exact mem_image.mpr ⟨0,mem_range.mpr (by decide),e.2⟩
    exact mem_image.mpr ⟨1,mem_range.mpr (by decide),e.2⟩
  by_contra he
  have dz := h.two (a.contact 2 (by omega))
  rcases q with e|e
  · rcases h.nonY_pair yz dy dz ny nz with f|f
    · exact W.ne xy (e.2.trans f.2.symm)
    exact W.ne zx (f.2.trans e.2.symm)
  rcases h.nonY_pair zx dz dx nz nx with f|f
  · exact W.ne yz (e.2.trans f.2.symm)
  exact W.ne xy (f.2.trans e.2.symm)


private theorem short_ring (h : Tags G (G.restrict S) p P Y L D) (F : Final G)
    (hd : d ≤ 1) (r : (G.restrict S).CoveredRing T 6 d) : p ∈ T ∧ d = 1 := by
  obtain ⟨n,v,w,_,hn,c,rfl,a⟩ := r
  have hs := c.size
  by_cases ht : n = 3
  · subst n
    exact h.triangle hd c a
  have g : G.Circuit n v := ⟨hs,c.inj,fun i hi => G.restrict_sub S _ (c.edge i hi)⟩
  have free (i : ℕ) (hi : i < n) : ¬ G.HasTri (v i) :=
    fun z => F.touch n (by omega) (by omega) v g ⟨i,hi,z⟩
  have np (i : ℕ) (hi : i < n) : ¬ P (v i) := by
    intro pi
    obtain ⟨x,hx,y,hy,e⟩ := h.ptri pi
    exact free i hi ⟨_,G.restrict_sub S _ hx,_,G.restrict_sub S _ hy,G.restrict_sub S _ e⟩
  rcases h.nonY_pair (a.edge 0 (by omega)) (h.two (a.contact 0 (by omega)))
      (h.two (a.contact 1 (by omega))) (fun y => free 0 (by omega) (h.ytri y))
      (fun y => free 1 (by omega) (h.ytri y)) with z|z
  · exact (np 0 (by omega) z.1).elim
  exact (np 1 (by omega) z.1).elim

/-- A bad component in the all-triangle region can have neither one fully
marked end nor two disjoint ends. This includes theta blocks of any size. -/
theorem impossible (h : Tags G (G.restrict S) p P Y L D) (F : Final G)
    (hs : S ⊂ G.verts) (hl : (G.restrict S).Linked 1) (hb : ¬ (G.restrict S).Filled) :
    False := by
  have hf : (G.restrict S).NoEvenBelow 8 := by
    intro n hn he m
    obtain ⟨a,c⟩ := m.lift_restrict
    have := c.size
    rcases (show n = 4 ∨ n = 6 by omega) with rfl|rfl
    · exact F.four_free ⟨a,c⟩
    exact F.six_free ⟨a,c⟩
  rcases (F.shade hs).terminal hl hb (F.blocksThin hs hl hb) hf (by decide : 6 ≤ 8 - 2)
      with m|r|⟨T,t⟩|⟨T,U,t,u,dis⟩
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (G.restrict S).verts.card by omega)
    have := (h.degree _ hx).trans (card_le_card ((G.restrict S).nb_sub x))
    omega
  · exact h.no_window r
  · exact absurd (h.short_ring F (Nat.zero_le 1) t).2 (by decide)
  exact disjoint_left.mp dis (h.short_ring F le_rfl t).1 (h.short_ring F le_rfl u).1

end Chroma.Bare.Tags
end

/- BareNeutral -/
section
namespace Chroma.Bare
open Finset Oct

namespace Neutral

/-- Both orientations of the four half-rows which avoid the Z ports. -/
private def words : List (Label × Label) :=
  [((8,8),(11,11)),((8,9),(11,11)),((8,8),(10,11)),((8,9),(10,11)),
   ((11,11),(8,8)),((11,11),(8,9)),((10,11),(8,8)),((10,11),(8,9))]

private theorem classify : ∀ d ∈ halves, d.1.2 < 13 → d.2.2 < 13 →
    d ∈ words ∧ d.swap ∈ words := by
  decide +kernel

/-- Follow the row from port 8 to port 11. The ends of the path are
the two marked triangle vertices. Each side may have one extra vertex. -/
private structure Path where
  a : ℕ
  b : ℕ
  left : List ℕ
  right : List ℕ

private def path (s : ℕ) (d : Label × Label) : Path :=
  let l := if d.1.1 = d.1.2 then [] else [s+3]
  let r := if d.2.1 = d.2.2 then [] else [s+3+l.length]
  if d.1.1 = 8 then ⟨s,s+1,l,r⟩ else ⟨s+1,s,r,l⟩

/-- A repeated split on either side forms a square. Otherwise, the two
paths form a circuit of length six, seven, or eight. At length seven we
detour through vertex 17, obtaining a chord of the octagon. At length
eight, vertex 17 supplies a two-step ear. -/
private def witness (d e : Label × Label) : List ℕ :=
  let p := path 15 d
  let q := path (18 + p.left.length + p.right.length) e
  if !p.left.isEmpty && !q.left.isEmpty then
    [0,8] ++ p.left ++ [9] ++ q.left
  else if !p.right.isEmpty && !q.right.isEmpty then
    [0,10] ++ p.right ++ [11] ++ q.right
  else
    let w := p.right ++ [11] ++ q.right ++ [q.b,q.a] ++ q.left ++ [8] ++ p.left
    if w.length = 4 then [1,p.a,p.b] ++ w
    else if w.length = 5 then [3,35,p.a,17,p.b] ++ w
    else [3,61,p.a,p.b] ++ w ++ [17]

private theorem checked : ∀ d ∈ words, ∀ e ∈ words,
    reject (drawOnto (draw 2 3 [d.1,d.2]) 2 3 [(0,e.1),(1,e.2)]) 83
      (witness d e) = true := by
  decide +kernel

private theorem listed {m : ℕ → Label}
    (h : (m 0,m 1) ∈ halves ∨ (m 1,m 0) ∈ halves)
    (z : ∀ i < 2, (m i).2 < 13) : (m 0,m 1) ∈ words := by
  rcases h with h|h
  · exact (classify _ h (z 0 (by decide)) (z 1 (by decide))).1
  exact (classify _ h (z 1 (by decide)) (z 0 (by decide))).2

end Neutral

variable {V : Type} [DecidableEq V] {G : Frame V} {B S : Finset V}
  {f c y u w v z : ℕ → V} {m n : ℕ → Label}

theorem Fault.no_neutral_duo_of_tables (p : Fault G c y S f B)
    (r : Row G B f 2 3 u w m) (s : Row G B f 2 3 v z n)
    (d : Disjoint ((range 3).image u) ((range 3).image v))
    (n₁ : ∀ i < 2, (m i).2 < 13) (n₂ : ∀ i < 2, (n i).2 < 13)
    (t₁ : (m 0,m 1) ∈ halves ∨ (m 1,m 0) ∈ halves)
    (t₂ : (n 0,n 1) ∈ halves ∨ (n 1,n 0) ∈ halves) : False := by
  obtain ⟨g,hg⟩ := p.draw_pair r s d
  exact reject_sound p.final.toLongStage p.final.prior
    (Neutral.checked _ (Neutral.listed t₁ n₁) _ (Neutral.listed t₂ n₂)) g hg

end Chroma.Bare
end

/- BareMate -/
section
namespace Chroma.Bare
open Finset OS
variable {V : Type} {G : Frame V} {c y v w : ℕ → V} {i j k n : ℕ} {z u : V}

private theorem inj_list (l : List V) (t : V) (hn : l.length = n) (hd : l.Nodup) :
    Set.InjOn (fun a => (l[a]?).getD t) (↑(range n) : Set ℕ) := by
  subst n
  intro a ha b hb eq
  change (l[a]?).getD t = (l[b]?).getD t at eq
  rw [List.getElem?_eq_getElem (mem_range.mp ha),List.getElem?_eq_getElem (mem_range.mp hb),
    Option.getD_some,Option.getD_some] at eq
  exact hd.getElem_inj_iff.mp eq

variable [DecidableEq V]

theorem Mate.symm (m : Mate G c y i j) : Mate G c y j i := by
  obtain ⟨ne,t,ht,ti,tj⟩ := m
  exact ⟨ne.symm,t,ht,tj,ti⟩

private theorem off (h : z ∉ (range 8).image c) (hi : i < 8) : z ≠ c i :=
  fun he => h (mem_image.mpr ⟨_,mem_range.mpr hi,he.symm⟩)

private theorem y_ne (b : Base G c y) (hi : i < 8) (hj : j < 8) (ij : i ≠ j) : y i ≠ y j :=
  fun h => ij (b.injY (mem_range.mpr hi) (mem_range.mpr hj) h)

private theorem share_ne (b : Base G c y) (hi : i < 8) (hj : j < 8)
    (zi : z ∈ G.nb (y i)) : z ≠ y j :=
  fun h => b.apart i hi j hj (h ▸ zi)

theorem Base.mate_unique (b : Base G c y) (f : Final G) (hi : i < 8) (hj : j < 8)
    (ij : i ≠ j) (zi : z ∈ G.nb (y i)) (zj : z ∈ G.nb (y j))
    (ui : u ∈ G.nb (y i)) (uj : u ∈ G.nb (y j)) : z = u :=
  Frame.Moore.unique f.four_free (y_ne b hi hj ij).symm zi ui (G.symm zj) (G.symm uj)

/-- The common neighbour and the two spokes give an ear of length four. -/
private theorem share_ear (b : Base G c y) (hi : i < 8) (hj : j < 8) (ij : i ≠ j)
    (hz : z ∉ (range 8).image c) (zi : z ∈ G.nb (y i)) (zj : z ∈ G.nb (y j)) :
    ∃ w, G.Ear 8 c i j 4 w ∧ w 1 = y i ∧ w 2 = z ∧ w 3 = y j := by
  let l := [c i,y i,z,y j,c j]
  have ci : c i ≠ c j := fun e => ij (b.inj (mem_range.mpr hi) (mem_range.mpr hj) e)
  have nd : l.Nodup := by
    simp [l,ci,(off (b.out _ hi) hi).symm,(off hz hi).symm,(off (b.out _ hj) hi).symm,
      G.ne zi,y_ne b hi hj ij,off (b.out _ hi) hj,(G.ne zj).symm,off hz hj,off (b.out _ hj) hj]
  refine ⟨fun a => (l[a]?).getD z,⟨hi,hj,ij,by decide,rfl,rfl,inj_list l z rfl nd,
    ?_,?_,by omega⟩,rfl,rfl,rfl⟩
  · intro a ha
    interval_cases a
    · exact b.spoke i hi
    · exact zi
    · exact G.symm zj
    exact G.symm (b.spoke j hj)
  intro a ha ha' t ht
  interval_cases a
  · exact off (b.out _ hi) ht
  · exact off hz ht
  exact off (b.out _ hj) ht

theorem Base.mate_gap (b : Base G c y) (f : Final G) (hi : i < 8) (hj : j < 8)
    (m : Mate G c y i j) : arcGap 8 i j = 1 ∨ arcGap 8 i j = 4 := by
  obtain ⟨ne,_,hz,zi,zj⟩ := m
  obtain ⟨w,e,_⟩ := share_ear b hi hj ne hz zi zj
  have h₃ := (f.bans c b.toCircuit i j 4 ⟨w,e⟩).2 rfl
  have h₂ : arcGap 8 i j ≠ 2 := by
    intro h
    have h' := (e.circuits b.toCircuit).1
    rw [h] at h'
    exact f.six_free h'
  unfold arcGap Nat.dist at *
  omega

theorem Base.plain_share (b : Base G c y) (f : Final G) (hi : i < 8) (hj : j < 8)
    (ij : i ≠ j) (hz : z ∉ (range 8).image c) (zi : z ∈ G.nb (y i)) (zj : z ∈ G.nb (y j)) :
    Plain G y i ∧ Plain G y j ∧ ¬ G.HasTri z := by
  obtain ⟨w,e,ei,ez,ej⟩ := share_ear b hi hj ij hz zi zj
  obtain ⟨_,_,⟨v,hv,hw,_⟩,_⟩ := e.traces b.toCircuit
  have u : 4 + arcGap 8 i j ≤ 8 := by unfold arcGap; omega
  have avoid (a : ℕ) (ha : a ≤ 4) : ¬ G.HasTri (w a) := by
    obtain ⟨t,ht,he⟩ := hw a ha
    exact fun h => f.touch _ (by omega) u v hv ⟨t,ht,he.symm ▸ h⟩
  rw [Plain,Plain,← ei,← ej,← ez]
  exact ⟨avoid 1 (by decide),avoid 3 (by decide),avoid 2 (by decide)⟩

theorem Base.mate_plain (b : Base G c y) (f : Final G) (hi : i < 8) (hj : j < 8)
    (m : Mate G c y i j) : Plain G y i ∧ Plain G y j := by
  obtain ⟨ne,_,hz,zi,zj⟩ := m
  have h := b.plain_share f hi hj ne hz zi zj
  exact ⟨h.1,h.2.1⟩

private theorem ring_edge (b : Base G c y) (hi : i < 8) (hj : j < 8)
    (g : arcGap 8 i j = 1) : c j ∈ G.nb (c i) := by
  have h : j = roll 8 i ∨ i = roll 8 j := by
    unfold arcGap Nat.dist at g
    unfold roll
    split_ifs <;> omega
  rcases h with h|h
  · rw [h]; exact b.edge i hi
  rw [h]; exact G.symm (b.edge j hj)

private theorem fork_gap (hi : i < 8) (hj : j < 8) (hk : k < 8) (_jk : j ≠ k)
    (g : arcGap 8 i j = 1 ∨ arcGap 8 i j = 4)
    (h : arcGap 8 i k = 1 ∨ arcGap 8 i k = 4) :
    ¬ (arcGap 8 j k = 1 ∨ arcGap 8 j k = 4) := by
  unfold arcGap Nat.dist at *
  omega

/-- Two adjacent pairs at the same index put its spoke across a new octagon. -/
private theorem two_sides (b : Base G c y) (f : Final G) (hi : i < 8) (hj : j < 8)
    (hk : k < 8) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (g : arcGap 8 i j = 1) (h : arcGap 8 i k = 1)
    (hz : z ∉ (range 8).image c) (zi : z ∈ G.nb (y i)) (zj : z ∈ G.nb (y j))
    (hu : u ∉ (range 8).image c) (ui : u ∈ G.nb (y i)) (uk : u ∈ G.nb (y k))
    (ne : z ≠ u) : False := by
  have cn (a d : ℕ) (ha : a < 8) (hd : d < 8) (ad : a ≠ d) : c a ≠ c d :=
    fun e => ad (b.inj (mem_range.mpr ha) (mem_range.mpr hd) e)
  have nc : [c j,c i,c k].Nodup := by
    simp [cn j i hj hi ij.symm,cn j k hj hk jk,cn i k hi hk ik]
  have ny : [y k,u,y i,z,y j].Nodup := by
    simp [G.ne uk,y_ne b hk hi ik.symm,(share_ne b hi hk zi).symm,y_ne b hk hj jk.symm,
      (G.ne ui).symm,ne.symm,share_ne b hi hj ui,G.ne zi,y_ne b hi hj ij,(G.ne zj).symm]
  have dis : List.Disjoint [c j,c i,c k] [y k,u,y i,z,y j] := by
    intro x hx hy
    have hx' : x ∈ (range 8).image c := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;> exact mem_image_of_mem c (mem_range.mpr (by assumption))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact b.out _ hk hx'
    · exact hu hx'
    · exact b.out _ hi hx'
    · exact hz hx'
    exact b.out _ hj hx'
  let l := [c j,c i,c k] ++ [y k,u,y i,z,y j]
  let v (a : ℕ) := (l[a]?).getD z
  have hv : G.Circuit 8 v := by
    refine ⟨by decide,inj_list l z rfl (List.nodup_append.mpr
      ⟨nc,ny,fun _ ha _ hb eq => dis ha (eq.symm ▸ hb)⟩),?_⟩
    intro a ha
    interval_cases a
    · exact G.symm (ring_edge (c := c) (i := i) (j := j) b hi hj g)
    · exact ring_edge (c := c) (i := i) (j := k) b hi hk h
    · exact b.spoke k hk
    · exact uk
    · exact G.symm ui
    · exact zi
    · exact G.symm zj
    exact G.symm (b.spoke j hj)
  have ch : G.HasEar 8 v 1 5 1 := by
    refine ⟨fun a => ([c i,y i][a]?).getD z,by decide,by decide,by decide,by decide,rfl,rfl,
      inj_list [c i,y i] z rfl (by simp [G.ne (b.spoke _ hi)]),?_,by intros; omega,by decide⟩
    intro a ha
    rw [show a = 0 by omega]
    exact b.spoke _ hi
  exact (by decide : ¬ 4 ≤ 1) (f.bans _ hv _ _ _ ch).1

/-- The half-circle through the third index and the opposite pair form an
octagon.  The other common neighbour then gives a three-edge ear. -/
private theorem opposite (b : Base G c y) (f : Final G) (hi : i < 8) (hj : j < 8)
    (hk : k < 8) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (h : arcGap 8 i k = 4)
    (hz : z ∉ (range 8).image c) (zi : z ∈ G.nb (y i)) (zj : z ∈ G.nb (y j))
    (hu : u ∉ (range 8).image c) (ui : u ∈ G.nb (y i)) (uk : u ∈ G.nb (y k))
    (ne : z ≠ u) : False := by
  obtain ⟨w,e,ei,eu,ek⟩ := share_ear b hi hk ik hu ui uk
  have arc : ∃ P a, WheelArc 8 k i 4 P a ∧ P j := by
    obtain ⟨P,Q,a,d,hp,hq,sub,_⟩ := WheelArc.gap_pair hi hk ik
    rw [h] at hp hq
    rcases sub j hj with m|m
    · exact ⟨P,a,hp,m⟩
    exact ⟨Q,d,hq,m⟩
  obtain ⟨P,a,p,pj⟩ := arc
  obtain ⟨t,ht,et⟩ := p.cover j hj pj
  obtain ⟨v,s,vl,vr⟩ := b.toCircuit.arc_then p e
  have cv : G.Circuit 8 v := s.close (by decide)
    (by rw [vr,e.last,vl _ (Nat.zero_le _),p.first])
  have cj : v t = c j := by rw [vl _ ht,et]
  have v5 : v 5 = y i := (vr 1).trans ei
  have v6 : v 6 = u := (vr 2).trans eu
  have v7 : v 7 = y k := (vr 3).trans ek
  have out (x : V) (ox : x ∉ (range 8).image c) (xi : x ≠ y i) (xu : x ≠ u)
      (xk : x ≠ y k) : ∀ r < 8, x ≠ v r := by
    intro r hr
    by_cases small : r ≤ 4
    · rw [vl _ small]
      exact off ox (p.span _ small).1
    have large : 5 ≤ r := by omega
    interval_cases r
    · rwa [v5]
    · rwa [v6]
    rwa [v7]
  have ear : G.HasEar 8 v t 5 3 := by
    let l := [c j,y j,z,y i]
    have nd : l.Nodup := by
      simp [l,G.ne (b.spoke _ hj),(off hz hj).symm,(off (b.out _ hi) hj).symm,
        G.ne zj,y_ne b hj hi ij.symm,(G.ne zi).symm]
    refine ⟨fun r => (l[r]?).getD z,by omega,by decide,by omega,by decide,
      cj.symm,v5.symm,inj_list l z rfl nd,?_,?_,by omega⟩
    · intro r hr
      interval_cases r
      · exact b.spoke _ hj
      · exact zj
      exact G.symm zi
    intro r hr hr'
    interval_cases r
    · exact out _ (b.out _ hj) (y_ne b hj hi ij.symm) (share_ne b hi hj ui).symm
        (y_ne b hj hk jk)
    exact out _ hz (G.ne zi).symm ne (share_ne b hi hk zi)
  exact (by decide : ¬ 4 ≤ 3) (f.bans _ cv _ _ _ ear).1

/-- The relation on the eight outer roots is a matching. -/
theorem Base.matching (b : Base G c y) (f : Final G) (hi : i < 8) (hj : j < 8)
    (hk : k < 8) (m : Mate G c y i j) (n : Mate G c y i k) : j = k := by
  by_contra jk
  change j ≠ k at jk
  have g := b.mate_gap f hi hj m
  have h := b.mate_gap f hi hk n
  obtain ⟨ij,z,hz,zi,zj⟩ := m
  obtain ⟨ik,u,hu,ui,uk⟩ := n
  have ne : z ≠ u := by
    rintro rfl
    exact fork_gap hi hj hk jk g h (b.mate_gap f hj hk ⟨jk,z,hz,zj,uk⟩)
  rcases h with h|h
  · rcases g with g|g
    · exact two_sides b f hi hj hk ij ik jk g h hz zi zj hu ui uk ne
    exact opposite b f hi hk hj ik ij jk.symm g hu ui uk hz zi zj ne.symm
  exact opposite b f hi hj hk ij ik jk h hz zi zj hu ui uk ne

end Chroma.Bare
end

/- BareRules -/
section
namespace Chroma.Bare
variable {V : Type} [DecidableEq V]

/-- Consequences of the leaf analysis in coordinates with a plain root at 7. -/
structure Rules (G : Frame V) (c y : ℕ → V) : Prop where
  one : (∀ i < 8, ¬ Hot G y i) →
    Mate G c y 1 2 ∨ Mate G c y 1 5 ∨ Mate G c y 4 5
  -- The opposite position 3 may be hot.  Its plainness excludes a single 3.
  two : Plain G y 3 → (∀ i < 8, Hot G y i → i = 0 ∨ i = 3 ∨ i = 7) →
    Mate G c y 1 2 ∧ Mate G c y 4 5
  three : Plain G y 3 → (∀ i < 8, Hot G y i → i = 0 ∨ i = 5 ∨ i = 7) →
    Mate G c y 1 2 ∨ Mate G c y 1 5 ∨ Mate G c y 4 5
  hot : Hot G y 7 → Mate G c y 1 2 ∧ Mate G c y 4 5

end Chroma.Bare
end

/- BareBase -/
section
namespace Chroma.Bare
open Finset OS Oct
variable {V : Type} {G : Frame V} {c y u w : ℕ → V} {i j t d : ℕ}

theorem add_lt (i j : ℕ) : add i j < 8 := Nat.mod_lt _ (by decide)

private theorem rotated_inj (m : Set.InjOn c (↑(range 8) : Set ℕ))
    (s : ∀ k < 8, u k = c (add i k)) : Set.InjOn u (↑(range 8) : Set ℕ) := by
  intro k hk l hl eq
  have hk' := mem_range.mp hk
  have hl' := mem_range.mp hl
  rw [s k hk',s l hl'] at eq
  have h := m (mem_range.mpr (add_lt i k)) (mem_range.mpr (add_lt i l)) eq
  unfold add at h
  omega

private theorem rotated (v : G.Circuit 8 c) (s : ∀ k < 8, u k = c (add i k)) :
    G.Circuit 8 u := by
  refine ⟨v.size,rotated_inj v.inj s,?_⟩
  intro k hk
  have eq : add i (roll 8 k) = roll 8 (add i k) := by
    unfold roll add
    split_ifs <;> omega
  rw [s k hk,s _ (roll_lt v.pos _),eq]
  exact v.edge _ (add_lt _ _)

variable [DecidableEq V]

theorem spin_image (c : ℕ → V) (i : ℕ) :
    (range 8).image (Spin c i) = (range 8).image c := by
  ext x
  constructor
  · intro hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem c (mem_range.mpr (add_lt _ _))
  intro hx
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
  have := mem_range.mp hk
  refine mem_image.mpr ⟨(k+8-(i+1) % 8) % 8,mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
  exact congrArg c (by unfold add; omega)

theorem Base.spin (z : Base G c y) (i : ℕ) : Base G (Spin c i) (Spin y i) := by
  refine ⟨rotated (i := i+1) z.toCircuit (fun _ _ => rfl),?_,fun _ _ => z.spoke _ (add_lt _ _),
    ?_,rotated_inj (i := i+1) z.injY (fun _ _ => rfl),
    fun _ _ _ _ => z.apart _ (add_lt _ _) _ (add_lt _ _)⟩
  · intro k _
    rw [spin_image]
    exact z.out _ (add_lt _ _)
  intro k _ a ha ho
  rw [spin_image] at ho
  exact z.unique _ (add_lt _ _) _ ha ho

namespace Short
/-- A row consists of the octagon and the path joining zero to d.
The interior of the path gets the successive labels 8, 9, ... . -/
private def pin (d t k : ℕ) : ℕ := if k = 0 then 0 else if k = t then d else 7+k

private abbrev Shape (R : Table) (d t : ℕ) : Prop :=
  R.length = 7+t ∧ ∀ a < R.length, ∀ b ∈ typed R a,
    ((a < 8 ∧ b = roll 8 a) ∨ (b < 8 ∧ a = roll 8 b)) ∨
    ∃ k < t, (a = pin d t k ∧ b = pin d t (k+1)) ∨
      (a = pin d t (k+1) ∧ b = pin d t k)

private def label (i : ℕ) (c w : ℕ → V) (a : ℕ) :=
  if a < 8 then c (add i a) else w (a-7)

omit [DecidableEq V] in
private theorem pinned (e : G.Ear 8 c i j t w) (hd : d < 8) (hj : add i d = j)
    (k : ℕ) (hk : k ≤ t) : label i c w (pin d t k) = w k := by
  by_cases z : k = 0
  · simpa [label,pin,z,add,Nat.mod_eq_of_lt e.left] using e.first.symm
  by_cases l : k = t
  · rw [pin,ite_eq_right z,ite_eq_left l,label,ite_eq_left hd,hj,l,e.last]
  rw [pin,ite_eq_right z,ite_eq_right l,label,ite_eq_right (by omega),show 7+k-7 = k by omega]

private theorem copy {R : Table} (sh : Shape R d t) (v : G.Circuit 8 c)
    (e : G.Ear 8 c i j t w) (hd : d < 8) (hj : add i d = j) : G.Copy R (label i c w) := by
  have r : G.Circuit 8 (label i c w) := rotated (i := i) v (fun _ ha => ite_eq_left ha)
  have len := sh.1
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    by_cases hm : a < 8
    · exact G.src (r.edge a hm)
    have := mem_range.mp ha
    rw [label,ite_eq_right hm]
    exact G.src (e.edge _ (by omega))
  · intro a ha b hb eq
    have ua := mem_range.mp ha
    have ub := mem_range.mp hb
    by_cases ha' : a < 8 <;> by_cases hb' : b < 8
    · exact r.inj (mem_range.mpr ha') (mem_range.mpr hb') eq
    · rw [label,label,ite_eq_left ha',ite_eq_right hb'] at eq
      exact (e.outside (b-7) (by omega) (by omega) _ (add_lt _ _) eq.symm).elim
    · rw [label,label,ite_eq_right ha',ite_eq_left hb'] at eq
      exact (e.outside (a-7) (by omega) (by omega) _ (add_lt _ _) eq).elim
    rw [label,label,ite_eq_right ha',ite_eq_right hb'] at eq
    have := e.inj (mem_range.mpr (by omega : a-7 < t+1)) (mem_range.mpr (by omega : b-7 < t+1)) eq
    omega
  intro a ha x hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
  rcases sh.2 a ha b hb with (⟨ha',rfl⟩|⟨hb',rfl⟩) | ⟨k,hk,h⟩
  · exact r.edge a ha'
  · exact G.symm (r.edge b hb')
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rw [pinned e hd hj k hk.le,pinned e hd hj (k+1) hk]
  · exact e.edge k hk
  exact G.symm (e.edge k hk)

private theorem avoid (pr : Prior G 83) (v : G.Circuit 8 c) (e : G.Ear 8 c i j t w)
    (r d s : ℕ) (hr : r < 83) (sh : Shape (sheet r).core.rows d s) :
    ¬ (arcGap 8 i j = d ∧ t = s) := by
  rintro ⟨gap,rfl⟩
  have hd : d < 8 := by unfold arcGap at gap; omega
  have he : add i d = j ∨ add j d = i := by
    have := e.left
    have := e.right
    unfold arcGap Nat.dist at gap
    unfold add
    omega
  rcases he with eq|eq
  · exact pr r hr _ (copy sh v e hd eq)
  exact pr r hr _ (copy sh v e.swap hd eq)

/-- The parity exceptions of length at most three and the one forbidden
four-step shape correspond to these seven rows of the common table. -/
private theorem bounds (H : G.LongStage) (pr : Prior G 83) (v : G.Circuit 8 c)
    (e : G.Ear 8 c i j t w) : 4 ≤ t ∧ (t = 4 → arcGap 8 i j ≠ 3) := by
  have p := avoid pr v e
  have b35 := p 35 2 1 (by decide) (by decide +kernel)
  have b56 := p 56 4 1 (by decide) (by decide +kernel)
  have b61 := p 61 1 2 (by decide) (by decide +kernel)
  have b71 := p 71 3 2 (by decide) (by decide +kernel)
  have b74 := p 74 2 3 (by decide) (by decide +kernel)
  have b79 := p 79 4 3 (by decide) (by decide +kernel)
  have b82 := p 82 3 4 (by decide) (by decide +kernel)
  have h := (e.circuits v).1
  have h4 : t + arcGap 8 i j ≠ 4 := fun eq => H.four_free (eq ▸ h)
  have h6 : t + arcGap 8 i j ≠ 6 := fun eq => H.six_free (eq ▸ h)
  have hl : 3 ≤ t + arcGap 8 i j := by obtain ⟨_,u⟩ := h; exact u.size
  have hd : arcGap 8 i j ≤ 4 := by unfold arcGap; omega
  have hpos : 0 < arcGap 8 i j := by
    have := e.left
    have := e.right
    have := e.ne
    unfold arcGap Nat.dist
    omega
  have := e.pos
  omega

variable {n : ℕ} {x z : V}

omit [DecidableEq V] in
private theorem indexed (l : List V) (a : V) (hl : l.Nodup) :
    Set.InjOn (fun k => (l[k]?).getD a) (↑(range l.length) : Set ℕ) := by
  intro k hk r hr eq
  change (l[k]?).getD a = (l[r]?).getD a at eq
  rw [List.getElem?_eq_getElem (mem_range.mp hk),List.getElem?_eq_getElem (mem_range.mp hr),
    Option.getD_some,Option.getD_some] at eq
  exact hl.getElem_inj_iff.mp eq

omit [DecidableEq V] in
private theorem along (hc : ∀ i j, ¬ G.HasEar n c i j 1)
    (hi : i < n) (hj : j < n) (adj : c j ∈ G.nb (c i)) :
    j = roll n i ∨ i = roll n j := by
  by_contra! h
  have ne := G.ne adj
  refine hc i j ⟨_,hi,hj,fun eq => ne (congrArg c eq),by decide,?_,?_,
    indexed [c i,c j] (c i) (by simp [ne]),?_,by intros; omega,fun _ => h⟩
  · rfl
  · rfl
  intro k hk
  rw [show k = 0 by omega]
  exact adj

private theorem off (hx : x ∉ (range n).image c) (hi : i < n) : x ≠ c i :=
  fun eq => hx (mem_image.mpr ⟨_,mem_range.mpr hi,eq.symm⟩)

private theorem two (v : G.Circuit n c) (hi : i < n) (hj : j < n) (ne : i ≠ j)
    (hx : x ∉ (range n).image c) (xi : x ∈ G.nb (c i)) (xj : x ∈ G.nb (c j)) :
    G.HasEar n c i j 2 := by
  have diff : c i ≠ c j := fun eq => ne (v.inj (mem_range.mpr hi) (mem_range.mpr hj) eq)
  refine ⟨_,hi,hj,ne,by decide,?_,?_,
    indexed [c i,x,c j] x (by simp [diff,G.ne xi,(G.ne xj).symm]),?_,?_,by omega⟩
  · rfl
  · rfl
  · intro k hk
    interval_cases k
    · exact xi
    exact G.symm xj
  intro k hk hk' a ha
  rw [show k = 1 by omega]
  exact off hx ha

private theorem three (v : G.Circuit n c) (hi : i < n) (hj : j < n) (ne : i ≠ j)
    (hx : x ∉ (range n).image c) (hz : z ∉ (range n).image c)
    (xi : x ∈ G.nb (c i)) (xz : z ∈ G.nb x) (zj : z ∈ G.nb (c j)) :
    G.HasEar n c i j 3 := by
  have diff : c i ≠ c j := fun eq => ne (v.inj (mem_range.mpr hi) (mem_range.mpr hj) eq)
  refine ⟨_,hi,hj,ne,by decide,?_,?_,indexed [c i,x,z,c j] x
    (by simp [diff,G.ne xi,(off hz hi).symm,G.ne xz,off hx hj,(G.ne zj).symm]),?_,?_,by omega⟩
  · rfl
  · rfl
  · intro k hk
    interval_cases k
    · exact xi
    · exact xz
    exact G.symm zj
  intro k hk hk' a ha
  interval_cases k
  · exact off hx ha
  exact off hz ha

/-- At a contact the triangle uses a circuit edge. Without chords its
remaining point lies off the circuit, and gives a two-step ear. -/
private theorem detour (v : G.Circuit n c) (hn : 4 ≤ n) (ht : G.Touches n c)
    (hc : ∀ i j, ¬ G.HasEar n c i j 1) :
    ∃ i ∈ G.turns n c, G.HasEar n c i (roll n i) 2 := by
  obtain ⟨k,hk,tr⟩ := ht
  obtain ⟨i,hi,_⟩ := Frame.GuestCut.vertex_turn v hk tr
  obtain ⟨ui,a,ha,hb⟩ := Frame.mem_turns.mp hi
  have hr := roll_lt v.pos i
  refine ⟨i,hi,two v ui hr (fun eq => G.ne (v.edge i ui) (congrArg c eq)) ?_ ha hb⟩
  intro hm
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
  have uj := mem_range.mp hj
  have hp := along hc ui uj ha
  have hq := along hc hr uj hb
  generalize he : roll n i = r at hp hq
  unfold roll at he hp hq
  split_ifs at he hp hq <;> omega

private theorem no_eight_touch (H : G.LongStage) (pr : Prior G 83)
    (v : G.Circuit 8 c) (ht : G.Touches 8 c) : False := by
  obtain ⟨_,_,_,e⟩ := detour v (by decide) ht (by
    rintro i j ⟨w,e⟩
    exact absurd (bounds H pr v e).1 (by decide))
  exact absurd (bounds H pr v e).1 (by decide)

/-- An odd circuit meeting a triangle admits a detour. The only possible
short length is seven, when that detour gives an eight-circuit with contact. -/
private theorem away (H : G.LongStage) (pr : Prior G 83) (hn : 4 ≤ n) (hu : n ≤ 8)
    (v : G.Circuit n c) (ht : G.Touches n c) : False := by
  rcases hu.eq_or_lt with rfl|hu
  · exact no_eight_touch H pr v ht
  have hf : G.NoEvenBelow 8 := by
    rintro k hk he ⟨w,m⟩
    have := m.size
    rcases (show k = 4 ∨ k = 6 by omega) with rfl|rfl
    · exact H.four_free ⟨w,m⟩
    exact H.six_free ⟨w,m⟩
  have odd : n % 2 = 1 := by
    have : n % 2 ≠ 0 := fun eq => hf _ hu eq ⟨c,v⟩
    omega
  obtain ⟨i,hi,w,e⟩ := detour v hn ht (by
    rintro i j ⟨w,e⟩
    have := e.odd_bound v hf odd
    omega)
  have := e.odd_bound v hf odd
  have ui := e.left
  have eq : 2 + (n - arcGap n i (roll n i)) = 8 := by
    unfold arcGap Nat.dist roll
    split <;> omega
  obtain ⟨_,_,_,⟨u,m,seen,_⟩,_⟩ := e.traces v
  obtain ⟨k,hk,hw⟩ := seen 0 (by decide)
  rw [eq] at m hk
  exact no_eight_touch H pr m ⟨k,hk,by rw [hw,e.first]; exact v.turn_left hi⟩

end Short

theorem final_of_prior (H : G.LongStage) (pr : Prior G 83) : Final G := by
  refine ⟨H,pr,?_,fun _ hn hu _ v => Short.away H pr hn hu v⟩
  rintro _ v _ _ _ ⟨_,e⟩
  exact Short.bounds H pr v e

private theorem outer (p : Final G) (v : G.Circuit 8 c) (hi : i < 8) :
    ∃! x, x ∉ (range 8).image c ∧ x ∈ G.nb (c i) := by
  obtain ⟨j,hj,eq⟩ := roll_prev hi
  have hf := v.edge _ hi
  have hb := v.edge _ hj
  rw [eq] at hb
  have diff := v.no_reverse hj hi (congrArg c eq)
  have hs : ¬ G.nb (c i) ⊆ {c (roll 8 i),c j} := by
    intro h
    have := card_le_card h
    rw [p.cubic _ (G.src hf),card_pair diff] at this
    omega
  obtain ⟨x,hx,ho⟩ := not_subset.mp hs
  simp only [mem_insert,mem_singleton,not_or] at ho
  refine ⟨x,⟨?_,hx⟩,?_⟩
  · intro hm
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
    have hk' := mem_range.mp hk
    have hc : ∀ i j, ¬ G.HasEar 8 c i j 1 :=
      fun i j e => absurd (p.bans c v i j 1 e).1 (by decide)
    rcases Short.along hc hi hk' hx with h|h
    · exact ho.1 (congrArg c h)
    exact ho.2 (congrArg c (by unfold roll at eq h; split_ifs at eq h <;> omega))
  rintro z ⟨hz,he⟩
  rw [Board.SmallCore.full hx hf (G.symm hb) ho.1 ho.2 diff,mem_insert,mem_insert,
    mem_singleton] at he
  exact he.resolve_right fun h => h.elim (Short.off hz (roll_lt v.pos i)) (Short.off hz hj)

/-- The eight exterior neighbours are distinct and independent, since
a coincidence or an adjacency supplies a two- or three-step ear. -/
theorem Final.choose (p : Final G) (v : G.Circuit 8 c) : ∃ y, Base G c y := by
  let _ : Nonempty V := ⟨c 0⟩
  choose! y out spoke using fun i (hi : i < 8) => (outer p v hi).exists
  refine ⟨y,v,out,spoke,fun i hi z he ho =>
    (outer p v hi).unique ⟨ho,he⟩ ⟨out _ hi,spoke _ hi⟩,?_,?_⟩
  · intro i hi j hj eq
    have ui := mem_range.mp hi
    have uj := mem_range.mp hj
    by_contra ne
    have e := Short.two v ui uj ne (out i ui) (spoke i ui) (eq.symm ▸ spoke j uj)
    exact absurd (p.bans c v i j 2 e).1 (by decide)
  intro i hi j hj adj
  have ne : i ≠ j := fun eq => G.ne adj (congrArg y eq)
  have e := Short.three v hi hj ne (out i hi) (out j hj) (spoke i hi) adj (spoke j hj)
  exact absurd (p.bans c v i j 3 e).1 (by decide)

end Chroma.Bare
end

/- BareStart -/
section
namespace Chroma.Bare
open Finset Oct Ten OS
variable {V : Type} [DecidableEq V] {G : Frame V} {c y : ℕ → V}

theorem Base.shell (b : Base G c y) : G.Copy (sheet 83).core.rows c := by
  have e : ∀ i < 8, ∀ j ∈ typed (sheet 83).core.rows i,
      j < 8 ∧ (j = roll 8 i ∨ i = roll 8 j) := by decide +kernel
  constructor
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact G.src (b.spoke i (mem_range.mp hi))
  · exact b.inj
  intro i hi z hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  obtain ⟨lt,h|h⟩ := e i hi j hj
  · rw [h]
    exact b.edge _ hi
  rw [h]
  exact G.symm (b.edge j lt)

theorem Naked.straight (n : Naked G c y) (H : Final G) : Straight G (sheet 83).core c := by
  intro i hi hd x hx miss
  have u : ∀ i < (sheet 83).core.rows.length, (sheet 83).core.depth i = 2 → i = 7 :=
    by decide +kernel
  obtain rfl := u i hi hd
  suffices x = y 7 by rw [this]; exact n.2
  apply n.1.unique 7 (by decide) _ hx
  intro h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  have hj' := mem_range.mp hj
  have h76 : j ≠ 6 := by intro h; subst j; exact miss (mem_image_of_mem c (by decide +kernel))
  have h70 : j ≠ 0 := by intro h; subst j; exact miss (mem_image_of_mem c (by decide +kernel))
  let p (i : ℕ) := if i = 0 then c 7 else c j
  have e : G.Ear 8 c 7 j 1 p := by
    refine ⟨by decide,hj',fun eq => G.ne hx (by rw [eq]),by decide,rfl,rfl,?_,?_,by intros; omega,?_⟩
    · intro a ha b hb h
      have ha' := mem_range.mp ha
      have hb' := mem_range.mp hb
      interval_cases a <;> interval_cases b <;> first
        | rfl
        | exact (G.ne hx h).elim
        | exact (G.ne hx h.symm).elim
    · intro i hi
      obtain rfl : i = 0 := by omega
      exact hx
    intro _
    exact ⟨h70,by unfold roll; split <;> omega⟩
  have := (H.bans c n.1.toCircuit 7 j 1 ⟨p,e⟩).1
  omega

theorem Naked.fault (n : Naked G c y) (H : Final G) :
    ∃ S f B, Fault G c y S f B := by
  obtain ⟨S,g,z,base⟩ := place84 H.toLongStage (by decide : 83 < 84) H.prior n.1.shell
    (fun _ => n.straight H)
  let f (i : ℕ) := g ((sheet 83).chart.getD i (0,0))
  have m : (G.restrict S).Models board f := chart (by decide : 83 < 84) z
  have main (i : ℕ) (hi : i < 8) : f i = c i := by
    have h : ∀ j < 8, (sheet 83).chart.getD j (0,0) = (j,0) := by decide +kernel
    rw [show f i = _ from congrArg g (h i hi)]
    exact base i (show i < (sheet 83).core.rows.length from hi)
  have spoke (i j : ℕ) (hi : i < 8) (hj : 8 ≤ j) (hu : j < board.length)
      (e : j ∈ typed board i) : f j = y i := by
    apply n.1.unique _ hi
    · rw [← main i hi]
      exact G.restrict_sub S _ (m.nb _ (show i < board.length from hi.trans_le
        (by decide +kernel)) ▸ mem_image_of_mem f e)
    intro hit
    obtain ⟨l,hl,eq⟩ := mem_image.mp hit
    have lim : 8 ≤ board.length := by decide +kernel
    have he := m.inj (mem_range.mpr ((mem_range.mp hl).trans_le lim)) (mem_range.mpr hu)
      ((main _ (mem_range.mp hl)).trans eq)
    have := mem_range.mp hl
    omega
  have bad : ¬ (G.restrict (G.verts \ S)).Filled :=
    fun h => H.least.bad (z.fill H.cubic (models 83 (by decide)).2 h).paint
  obtain ⟨B,bs,bn,bz,bl,bb,_⟩ := H.linked.min_bad sdiff_subset bad
  refine ⟨S,f,B,⟨H,n,z.sub,m,main,?_⟩,bs,bn,bl,bb,?_⟩
  · exact ⟨spoke 1 8 (by decide) (by decide) (by decide +kernel) (by decide +kernel),
      spoke 2 9 (by decide) (by decide) (by decide +kernel) (by decide +kernel),
      spoke 4 10 (by decide) (by decide) (by decide +kernel) (by decide +kernel),
      spoke 5 11 (by decide) (by decide) (by decide +kernel) (by decide +kernel),
      spoke 7 12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)⟩
  intro x hx v hv ho
  by_contra nh
  exact ho (Frame.cross_zero_iff_closed.mp bz x hx
    (G.restrict_mem.mpr ⟨bs hx,hv,mem_sdiff.mpr ⟨G.sub hv,nh⟩⟩))

end Chroma.Bare
end

/- ATColors -/
section
namespace Chroma.Bare.Fan
open Ten Oct

/-- The eighth spoke ends at 8. Its triangle is 8,9,10, with an extra leaf at 10. -/
def panel : Core :=
  ⟨[[1,7],[0,2],[1,3],[2,4],[3,5],[4,6],[5,7],[0,6,8],[7,9,10],[8,10],[8,9]],
    [0,1,1,0,1,1,0,3,3,0,1]⟩

theorem sound : panel.Sound := by
  constructor
  · decide
  · unfold WellFormed
    decide +kernel
  · decide +kernel
  · decide +kernel

/-- The 36 representatives cover the 6561 boundary assignments modulo
the permutation fixing the infinite hue and normalising the first port. -/
theorem versatile : panel.Versatile := by
  have tested : (coreInk panel).Sound ∧ (coreInk panel).Wins :=
    Chroma.Oct.check_orbit (anchor := 0) (k := 8) (stride := 36) (low := 39027260773714084566974600907397800915853997752668071677010963076469930814187202640802508217434352193886318548339392511) (high := 2348542582739657435314746035471023917082546995115170740591387201775443896478095325834398497203084836185571327) (by decide +kernel)
  exact versatile_of_ink sound tested.2

end Chroma.Bare.Fan
end

/- BareLeaf -/
section
namespace Chroma.Bare
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S B : Finset V}
  {c y f : ℕ → V}

theorem Fault.strict (p : Fault G c y S f B) : B ⊂ G.verts := by
  have h := p.model.copy.verts (mem_image_of_mem f (mem_range.mpr (by decide : 0 < board.length)))
  obtain ⟨hg,hs⟩ := mem_inter.mp h
  exact ⟨p.off.trans sdiff_subset,fun e => (mem_sdiff.mp (p.off (e hg))).2 hs⟩

theorem Fault.shade (p : Fault G c y S f B) : (G.restrict B).Shade :=
  p.final.shade p.strict

theorem Fault.thin (p : Fault G c y S f B) : (G.restrict B).BlocksThin :=
  p.final.blocksThin p.strict p.linked p.bad

/-- Every exit from B reaches a deficient vertex of the induced board. -/
theorem Fault.port (p : Fault G c y S f B) {a b : V}
    (ha : a ∈ B) (hb : b ∈ G.nb a ∩ S) : ∃ i ∈ ports, f i = b := by
  have wf : WellFormed board := by unfold WellFormed; decide +kernel
  have list : ∀ i < board.length, (typed board i).card ≠ 3 → i ∈ ports := by decide +kernel
  obtain ⟨he,hs⟩ := mem_inter.mp hb
  obtain ⟨i,hi,eq,h⟩ := p.model.exit_index wf hs (G.symm he) (mem_sdiff.mp (p.off ha)).2
  exact ⟨i,list i hi h,eq⟩

/-- A direct contact has one exit. At an attached leaf we take the two
distinct exits in increasing order of their labels on the board. -/
theorem Fault.meets (p : Fault G c y S f B) {a b : V} (ha : a ∈ B)
    (h : (G.restrict B).Contact a b) : ∃ d, Meets G f a b d := by
  have hb : b ∈ B := by
    rcases h with ⟨rfl,_⟩ | ⟨e,_⟩
    · exact ha
    exact (G.restrict_mem.mp e).2.2
  have hd := card_sdiff_add_card_inter (G.nb b) B
  rw [← G.restrict_nb hb,p.final.cubic _ (p.strict.1 hb)] at hd
  have pick {z : V} (hz : z ∈ G.nb b \ B) : ∃ i ∈ ports, f i = z := by
    obtain ⟨e,n⟩ := mem_sdiff.mp hz
    exact p.port hb (mem_inter.mpr ⟨e,p.exit _ hb _ e n⟩)
  rcases h with ⟨rfl,d⟩ | ⟨e,_,d⟩
  · obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (G.nb a \ B).card by omega)
    obtain ⟨i,hi,rfl⟩ := pick hz
    have hit := (mem_sdiff.mp hz).1
    exact ⟨(i,i),⟨hi,hi,le_rfl⟩,⟨fun _ => rfl,fun _ => rfl⟩,hit,hit⟩
  obtain ⟨x,z,hx,hz,ne⟩ := one_lt_card_iff.mp (show 1 < (G.nb b \ B).card by omega)
  obtain ⟨i,hi,rfl⟩ := pick hx
  obtain ⟨j,hj,rfl⟩ := pick hz
  have ab := (G.restrict B).ne e
  have ij : i ≠ j := fun eq => ne (congrArg f eq)
  rcases le_total i j with h|h
  · exact ⟨(i,j),⟨hi,hj,h⟩,iff_of_false ab ij,(mem_sdiff.mp hx).1,(mem_sdiff.mp hz).1⟩
  exact ⟨(j,i),⟨hj,hi,h⟩,iff_of_false ab ij.symm,(mem_sdiff.mp hz).1,(mem_sdiff.mp hx).1⟩

theorem Fault.row (p : Fault G c y S f B) {k q : ℕ} {u w : ℕ → V}
    (h : (G.restrict B).Pane k u w) (hr : q = 0 ∨ (k ≤ q ∧ (G.restrict B).Circuit q u)) :
    ∃ m, Row G B f k q u w m := by
  choose! m hm using fun i (hi : i < k) =>
    p.meets (mem_inter.mp (h.mem i hi)).2 (h.contact i hi)
  exact ⟨m,h,hr,hm⟩

end Chroma.Bare
end

/- BareThetaPair -/
section
/-! Capacity of the board and paired contacts at a triangular terminal. -/
namespace Chroma.Bare
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S B : Finset V}
  {c y f : ℕ → V} {x z : V}

theorem Stage.cross_eq (p : Stage G c y S f) : G.cross S = 15 := by
  have hw : WellFormed board := by unfold WellFormed; decide +kernel
  have h := (show (G.restrict S).Has board from ⟨_,p.model⟩).holes hw
  rw [G.holes_restrict p.sub,p.final.cubic.boundary p.sub] at h
  exact h.trans (by decide +kernel)

theorem Stage.last_row (p : Stage G c y S f) : G.nb (f 14) ∩ S = {f 12} := by
  have h : 14 < board.length := by decide
  rw [← G.restrict_nb (p.model.on_shore h),p.model.nb _ h,
    show typed board 14 = {12} by decide +kernel,image_singleton]

private theorem Fault.slots (p : Fault G c y S f B) {U : Finset V}
    (h : ∀ x ∈ B, ∀ z ∈ G.nb x, z ∉ B → z ∈ U) :
    (G.restrict B).holes ≤ ∑ u ∈ U, (G.nb u \ S).card := by
  rw [G.holes_restrict p.strict.1,p.final.cubic.boundary p.strict.1,
    G.cross_eq_card,← card_sigma]
  refine card_le_card_of_injOn (fun e : Σ _ : V, V => (⟨e.2,e.1⟩ : Σ _ : V, V)) ?_ ?_
  · rintro ⟨x,z⟩ hx
    obtain ⟨hx,hz⟩ := mem_sigma.mp hx
    obtain ⟨e,hn⟩ := mem_sdiff.mp hz
    exact mem_sigma.mpr ⟨h x hx z e hn,mem_sdiff.mpr ⟨G.symm e,(mem_sdiff.mp (p.off hx)).2⟩⟩
  rintro ⟨x,a⟩ _ ⟨z,b⟩ _ e
  exact congrArg (fun t : Σ _ : V, V => (⟨t.2,t.1⟩ : Σ _ : V, V)) e

theorem Fault.holes_le (p : Fault G c y S f B) : (G.restrict B).holes ≤ 15 :=
  (p.slots p.exit).trans p.cross_eq.le

theorem Fault.holes_skip (p : Fault G c y S f B) (miss : ∀ z ∈ B, f 14 ∉ G.nb z) :
    (G.restrict B).holes ≤ 13 := by
  have hs := p.model.on_shore (by decide : 14 < board.length)
  have h := p.slots (U := S.erase (f 14)) (fun x hx z e hn =>
    mem_erase.mpr ⟨fun eq => miss x hx (eq ▸ e),p.exit x hx z e hn⟩)
  have le := card_sdiff_add_card_inter (G.nb (f 14)) S
  rw [p.last_row,card_singleton,p.final.cubic _ (p.sub hs)] at le
  have eq := sum_erase_add _ (fun x => (G.nb x \ S).card) hs
  change _ = G.cross S at eq
  rw [p.cross_eq] at eq
  omega

private theorem Stage.other_tip (p : Stage G c y S f) (tri : G.HasTri (f 14))
    (out : x ∉ S) (e : f 14 ∈ G.nb x) :
    ∃ z ∉ S, z ∈ G.nb x ∧ f 14 ∈ G.nb z ∧ G.nb (f 14) = {f 12,x,z} := by
  have only (u : V) (hu : u ∈ G.nb (f 14)) (ht : G.HasTri u) : u ∉ S := by
    intro h
    have eq : u = f 12 := mem_singleton.mp (p.last_row ▸ mem_inter.mpr ⟨hu,h⟩)
    rw [eq,p.root.2.2.2.2] at ht
    exact p.naked.2 ht
  obtain ⟨u,hu,v,hv,uv⟩ := tri
  have nu := only u hu ⟨_,G.symm hu,_,uv,hv⟩
  have nv := only v hv ⟨_,G.symm hv,_,G.symm uv,hu⟩
  obtain ⟨edge,hs⟩ := mem_inter.mp (p.last_row.symm ▸ mem_singleton_self (f 12) :
    f 12 ∈ G.nb (f 14) ∩ S)
  have nb := Board.SmallCore.full edge hu hv (fun h => nu (h ▸ hs)) (fun h => nv (h ▸ hs))
    (G.ne uv)
  have ex := G.symm e
  rw [nb,mem_insert,mem_insert,mem_singleton] at ex
  rcases ex with rfl|rfl|rfl
  · exact (out hs).elim
  · exact ⟨_,nv,uv,G.symm hv,nb⟩
  exact ⟨_,nu,G.symm uv,G.symm hu,by rw [nb,pair_comm u x]⟩

private theorem pair_inside {T : Finset V} (ht : G.Block T) (big : 1 < T.card)
    (hx : x ∈ T) (dx : (G.nb x).card ≤ 2) :
    (G.nb x).card = 2 ∧ G.nb x ⊆ T := by
  have d := ht.2.2.1.degree (by rwa [G.restrict_verts ht.2.1]) (mem_inter.mpr ⟨ht.2.1 hx,hx⟩)
  have eq := eq_of_subset_of_card_le (G.restrict_sub T x) (dx.trans d)
  rw [eq] at d
  exact ⟨le_antisymm dx d,fun _ h => (G.restrict_mem.mp (eq.symm ▸ h)).2.2⟩

private theorem pair_block (h : G.NoAdjacentSingletons) (he : z ∈ G.nb x)
    (dx : (G.nb x).card ≤ 2) (dz : (G.nb z).card ≤ 2) :
    ∃ T, G.Block T ∧ 1 < T.card ∧ x ∈ T ∧ z ∈ T ∧
      (G.nb x).card = 2 ∧ (G.nb z).card = 2 := by
  have pick {v : V} (hv : v ∈ G.verts) (hn : ¬ G.Block {v}) :
      ∃ T, G.Block T ∧ 1 < T.card ∧ v ∈ T := by
    obtain ⟨T,⟨ht,hm⟩,_⟩ := G.unique_block hv
    refine ⟨T,ht,?_,hm⟩
    by_contra! h
    exact hn ((eq_of_subset_of_card_le (singleton_subset_iff.mpr hm)
      (by rw [card_singleton]; exact h)).symm ▸ ht)
  by_cases hx : G.Block {x}
  · obtain ⟨T,ht,big,hz⟩ := pick (G.sub he) (fun hz => h hx hz he)
    obtain ⟨ez,hz'⟩ := pair_inside ht big hz dz
    have m := hz' (G.symm he)
    exact ⟨T,ht,big,m,hz,(pair_inside ht big m dx).1,ez⟩
  obtain ⟨T,ht,big,hx⟩ := pick (G.src he) hx
  obtain ⟨ex,hx'⟩ := pair_inside ht big hx dx
  have m := hx' he
  exact ⟨T,ht,big,hx,m,ex,(pair_inside ht big m dz).1⟩

/-- Every mark at the triangular terminal forces its companion in the same
component. In that component the two neighbours lie in one nonsingleton
block and have no edges to any other block. -/
theorem Fault.paired (p : Fault G c y S f B) (tri : G.HasTri (f 14)) {x : V}
    (hx : x ∈ B) (e : f 14 ∈ G.nb x) :
    ∃ z T, (G.restrict B).Block T ∧ 1 < T.card ∧ x ∈ T ∧ z ∈ T ∧ z ∈ G.nb x ∧
      f 14 ∈ G.nb z ∧ G.nb (f 14) = {f 12,x,z} ∧
      ((G.restrict B).nb x).card = 2 ∧ ((G.restrict B).nb z).card = 2 := by
  obtain ⟨z,hz,ex,ez,nb⟩ := p.other_tip tri (mem_sdiff.mp (p.off hx)).2 e
  have zb : z ∈ B := by
    by_contra hn
    exact hz (p.exit _ hx _ ex hn)
  have out : f 14 ∉ B := fun h => (mem_sdiff.mp (p.off h)).2
    (p.model.on_shore (by decide : 14 < board.length))
  have cap {u : V} (h : f 14 ∈ G.nb u) : ((G.restrict B).nb u).card ≤ 2 := by
    have := card_lt_card (show (G.restrict B).nb u ⊂ G.nb u from
      ⟨G.restrict_sub _ _,fun hh => out (G.restrict_mem.mp (hh h)).2.2⟩)
    have := G.bound u
    omega
  obtain ⟨T,ht,big,xt,zt,dx,dz⟩ := pair_block
    (p.linked.noAdjacentSingletons p.shade.live p.bad)
    (G.restrict_mem.mpr ⟨hx,ex,zb⟩) (cap e) (cap ez)
  exact ⟨z,T,ht,big,xt,zt,ex,ez,nb,dx,dz⟩

end Chroma.Bare
end

/- BarePoint -/
section
namespace Chroma.Bare
open Finset Oct

namespace Point

/-- For an increasing triple, exhibit a four-cycle, a six-cycle, or
a copy of one of the forbidden cores 56, 71, 79, 82. The new vertex is 15. -/
private def witness : ℕ → ℕ → ℕ → List ℕ
  | 0, 3, 6 => [0,15,0,7,6]
  | 0, 3, 8 => [0,15,0,1,8]
  | 0, 3, 9 => [0,15,3,2,9]
  | 0, 3, 10 => [0,15,3,4,10]
  | 0, 3, 11 => [1,15,0,7,6,5,11]
  | 0, 3, 13 => [3,56,0,1,2,3,15,13,12,7]
  | 0, 3, 14 => [3,56,0,1,2,3,15,14,12,7]
  | 0, 6, 8 => [0,15,0,1,8]
  | 0, 6, 9 => [0,15,0,7,6]
  | 0, 6, 10 => [0,15,0,7,6]
  | 0, 6, 11 => [0,15,0,7,6]
  | 0, 6, 13 => [0,15,0,7,6]
  | 0, 6, 14 => [0,15,0,7,6]
  | 0, 8, 9 => [0,15,0,1,8]
  | 0, 8, 10 => [0,15,0,1,8]
  | 0, 8, 11 => [0,15,0,1,8]
  | 0, 8, 13 => [0,15,0,1,8]
  | 0, 8, 14 => [0,15,0,1,8]
  | 0, 9, 10 => [1,15,9,2,3,4,10]
  | 0, 9, 11 => [1,15,0,7,6,5,11]
  | 0, 9, 13 => [3,56,0,1,2,9,15,13,12,7]
  | 0, 9, 14 => [3,56,0,1,2,9,15,14,12,7]
  | 0, 10, 11 => [1,15,0,7,6,5,11]
  | 0, 10, 13 => [3,71,7,12,13,15,10,4,5,6,0]
  | 0, 10, 14 => [3,71,7,12,14,15,10,4,5,6,0]
  | 0, 11, 13 => [1,15,0,7,6,5,11]
  | 0, 11, 14 => [1,15,0,7,6,5,11]
  | 0, 13, 14 => [0,15,13,12,14]
  | 3, 6, 8 => [1,15,6,7,0,1,8]
  | 3, 6, 9 => [0,15,3,2,9]
  | 3, 6, 10 => [0,15,3,4,10]
  | 3, 6, 11 => [0,15,6,5,11]
  | 3, 6, 13 => [3,56,6,5,4,3,15,13,12,7]
  | 3, 6, 14 => [3,56,6,5,4,3,15,14,12,7]
  | 3, 8, 9 => [0,15,3,2,9]
  | 3, 8, 10 => [0,15,3,4,10]
  | 3, 8, 11 => [3,56,3,2,1,8,15,11,5,4]
  | 3, 8, 13 => [3,71,1,2,3,15,13,12,7,0,8]
  | 3, 8, 14 => [3,71,1,2,3,15,14,12,7,0,8]
  | 3, 9, 10 => [0,15,3,2,9]
  | 3, 9, 11 => [0,15,3,2,9]
  | 3, 9, 13 => [0,15,3,2,9]
  | 3, 9, 14 => [0,15,3,2,9]
  | 3, 10, 11 => [0,15,3,4,10]
  | 3, 10, 13 => [0,15,3,4,10]
  | 3, 10, 14 => [0,15,3,4,10]
  | 3, 11, 13 => [3,71,5,4,3,15,13,12,7,6,11]
  | 3, 11, 14 => [3,71,5,4,3,15,14,12,7,6,11]
  | 3, 13, 14 => [0,15,13,12,14]
  | 6, 8, 9 => [1,15,6,7,0,1,8]
  | 6, 8, 10 => [1,15,6,7,0,1,8]
  | 6, 8, 11 => [0,15,6,5,11]
  | 6, 8, 13 => [1,15,6,7,0,1,8]
  | 6, 8, 14 => [1,15,6,7,0,1,8]
  | 6, 9, 10 => [1,15,9,2,3,4,10]
  | 6, 9, 11 => [0,15,6,5,11]
  | 6, 9, 13 => [3,71,7,12,13,15,9,2,1,0,6]
  | 6, 9, 14 => [3,71,7,12,14,15,9,2,1,0,6]
  | 6, 10, 11 => [0,15,6,5,11]
  | 6, 10, 13 => [3,56,6,5,4,10,15,13,12,7]
  | 6, 10, 14 => [3,56,6,5,4,10,15,14,12,7]
  | 6, 11, 13 => [0,15,6,5,11]
  | 6, 11, 14 => [0,15,6,5,11]
  | 6, 13, 14 => [0,15,13,12,14]
  | 8, 9, 10 => [1,15,9,2,3,4,10]
  | 8, 9, 11 => [3,71,2,1,8,15,11,5,4,3,9]
  | 8, 9, 13 => [3,71,1,2,9,15,13,12,7,0,8]
  | 8, 9, 14 => [3,71,1,2,9,15,14,12,7,0,8]
  | 8, 10, 11 => [3,71,4,5,11,15,8,1,2,3,10]
  | 8, 10, 13 => [3,82,1,2,3,4,5,6,7,0,8,15,10]
  | 8, 10, 14 => [3,82,1,2,3,4,5,6,7,0,8,15,10]
  | 8, 11, 13 => [3,79,7,0,1,8,15,11,5,6,12,13]
  | 8, 11, 14 => [3,79,7,0,1,8,15,11,5,6,12,14]
  | 8, 13, 14 => [0,15,13,12,14]
  | 9, 10, 11 => [1,15,9,2,3,4,10]
  | 9, 10, 13 => [1,15,9,2,3,4,10]
  | 9, 10, 14 => [1,15,9,2,3,4,10]
  | 9, 11, 13 => [3,82,2,3,4,5,6,7,0,1,9,15,11]
  | 9, 11, 14 => [3,82,2,3,4,5,6,7,0,1,9,15,11]
  | 9, 13, 14 => [0,15,13,12,14]
  | 10, 11, 13 => [3,71,5,4,10,15,13,12,7,6,11]
  | 10, 11, 14 => [3,71,5,4,10,15,14,12,7,6,11]
  | 10, 13, 14 => [0,15,13,12,14]
  | 11, 13, 14 => [0,15,13,12,14]
  | _, _, _ => []

private theorem checked : ∀ i ∈ ports, ∀ j ∈ ports, i < j →
    ∀ k ∈ ports, j < k → reject (Draw.star board i j k) 83 (witness i j k) = true := by
  decide +kernel

variable {V : Type} [DecidableEq V] {G : Frame V}

theorem forbidden (z : Final G) {i j k : ℕ} (hi : i ∈ ports) (hj : j ∈ ports)
    (hk : k ∈ ports) (ij : i < j) (jk : j < k) :
    ∀ v, ¬ G.Copy (Draw.star board i j k) v :=
  reject_sound z.toLongStage z.prior (checked i hi j hj ij k hk jk)

end Point
end Chroma.Bare
end

/- BareLeafCount -/
section
namespace Chroma.Bare
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S B T : Finset V}
  {c y f : ℕ → V}

/-- A nontrivial block which cannot be an end is distinct from both
leaves of the bridge tree. This uses neither the row list nor the size
bound on the number of edges leaving B. -/
theorem Fault.three_blocks (p : Fault G c y S f B) (ht : (G.restrict B).Block T)
    (big : 1 < T.card) (nonend : ∀ E, ¬ (G.restrict B).EndBlock T E) :
    3 ≤ (G.restrict B).blocks.card := by
  have split : ¬ (G.restrict B).Linked 2 := by
    intro h
    apply nonend ∅
    refine ⟨ht,big,empty_subset _,by simp,?_⟩
    intro _ _ _ _ e miss
    rw [h.block_eq ht] at miss
    exact (miss ((G.restrict B).sub e)).elim
  have no : (G.restrict B).cross T ≠ 1 := by
    intro h
    obtain ⟨x,y,d⟩ := ht.leaf_iff.mp h
    apply nonend {x}
    refine ⟨ht,big,singleton_subset_iff.mpr d.src,by simp,?_⟩
    intro _ hu hn _ e miss
    exact (hn (mem_singleton.mpr (d.only hu miss e).1)).elim
  obtain ⟨U,W,hu,hw,ne,u,w⟩ := p.linked.two_leaves split
  have tu : T ≠ U := fun eq => no (eq.symm ▸ u)
  have tw : T ≠ W := fun eq => no (eq.symm ▸ w)
  have sub : ({T,U,W} : Finset (Finset V)) ⊆ (G.restrict B).blocks :=
    insert_subset (Frame.mem_blocks.mpr ht) (insert_subset (Frame.mem_blocks.mpr hu)
      (singleton_subset_iff.mpr (Frame.mem_blocks.mpr hw)))
  have h := card_le_card sub
  rwa [card_insert_of_notMem (by simp [tu,tw]),card_pair ne] at h

end Chroma.Bare
end

/- BareLeafCases -/
section
namespace Chroma.Bare
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S B T E : Finset V}
  {c y f : ℕ → V}

/-- An isolated vertex of B would have three distinct neighbours on the board. -/
theorem Fault.no_single (p : Fault G c y S f B) : (G.restrict B).verts.card ≠ 1 := by
  rw [G.restrict_verts p.strict.1]
  intro one
  obtain ⟨a,eq⟩ := card_eq_one.mp one
  have ha : a ∈ B := by rw [eq]; simp
  have pick {x : V} (e : x ∈ G.nb a) : ∃ i ∈ ports, f i = x := by
    have hn : x ∉ B := by rw [eq,mem_singleton]; exact (G.ne e).symm
    exact p.port ha (mem_inter.mpr ⟨e,p.exit a ha _ e hn⟩)
  obtain ⟨u,v,w,uv,uw,vw,h⟩ := card_eq_three.mp (p.final.cubic a (p.strict.1 ha))
  have eu : u ∈ G.nb a := by rw [h]; simp
  have ev : v ∈ G.nb a := by rw [h]; simp
  have ew : w ∈ G.nb a := by rw [h]; simp
  obtain ⟨i,hi,rfl⟩ := pick eu
  obtain ⟨j,hj,rfl⟩ := pick ev
  obtain ⟨k,hk,rfl⟩ := pick ew
  have ij : i ≠ j := fun e => uv (congrArg f e)
  have ik : i ≠ k := fun e => uw (congrArg f e)
  have jk : j ≠ k := fun e => vw (congrArg f e)
  have ban {x y z : ℕ} (hx : x ∈ ports) (hy : y ∈ ports) (hz : z ∈ ports)
      (ex : f x ∈ G.nb a) (ey : f y ∈ G.nb a) (ez : f z ∈ G.nb a)
      (xy : x < y) (yz : y < z) : False := by
    obtain ⟨g,cop⟩ := p.draw_star ha hx hy hz ex ey ez
    exact Point.forbidden p.final hx hy hz xy yz g cop
  rcases lt_or_gt_of_ne ij with o|o
  · rcases lt_or_gt_of_ne jk with q|q
    · exact ban hi hj hk eu ev ew o q
    rcases lt_or_gt_of_ne ik with r|r
    · exact ban hi hk hj eu ew ev r q
    exact ban hk hi hj ew eu ev r o
  rcases lt_or_gt_of_ne ik with q|q
  · exact ban hj hi hk ev eu ew o q
  rcases lt_or_gt_of_ne jk with r|r
  · exact ban hj hk hi ev ew eu r q
  exact ban hk hj hi ew ev eu r o

/-- Mark every site except possibly one. The odd ring has length three
unless it yields a line of eight sites or a five- or seven-ring row. -/
private theorem Fault.end_triangle (p : Fault G c y S f B)
    (noθ : ¬ ∃ T E, (G.restrict B).EndBlock T E ∧ ¬ ((G.restrict B).restrict T).OddRing ∧
      ∃ R : ((G.restrict B).restrict T).Routes, R.Theta)
    (no8 : ¬ ∃ u w m, Row G B f 8 0 u w m)
    (no5 : ¬ ∃ u w m, Row G B f 4 5 u w m)
    (no7 : ¬ ∃ u w m, Row G B f 6 7 u w m)
    (d : (G.restrict B).EndBlock T E) {k : ℕ} (hk : k ≤ 3 - E.card) :
    ∃ u w m, T = (range 3).image u ∧ Row G B f k 3 u w m := by
  have odd : ((G.restrict B).restrict T).OddRing := by
    by_contra nr
    rcases p.thin _ d.block with h | h | ⟨_,R,t⟩
    · rw [(G.restrict B).restrict_verts d.block.2.1] at h
      exact d.big.ne h.symm
    · exact nr h
    exact noθ ⟨T,E,d,nr,R,t⟩
  obtain ⟨q,u,w,⟨r,eq⟩,hc,cov,h⟩ := d.ring_end odd
  have small := d.small
  have lo := hc.size
  rcases (show q = 3 ∨ q = 5 ∨ q = 7 ∨ 9 ≤ q by omega) with rfl|rfl|rfl|large
  · obtain ⟨m,row⟩ := p.row (q := 3) (h.trim hk) (.inr ⟨by omega,hc⟩)
    exact ⟨u,w,m,cov,row⟩
  · exact (no5 ⟨u,w,p.row (h.trim (by omega)) (.inr ⟨by decide,hc⟩)⟩).elim
  · exact (no7 ⟨u,w,p.row (h.trim (by omega)) (.inr ⟨by decide,hc⟩)⟩).elim
  exact (no8 ⟨u,w,p.row (h.trim (by omega)) (.inl rfl)⟩).elim

/-- Expose a whole terminal ring or two vertex-disjoint open rings.
Theta blocks are retained separately, so no even-girth assumption above
eight is used to produce the line of eight contacts. -/
theorem Fault.ends (p : Fault G c y S f B) :
    (∃ T E, (G.restrict B).EndBlock T E ∧ ¬ ((G.restrict B).restrict T).OddRing ∧
      ∃ R : ((G.restrict B).restrict T).Routes, R.Theta) ∨
    (∃ u w m, Row G B f 8 0 u w m) ∨
    (∃ u w m, Row G B f 4 5 u w m) ∨
    (∃ u w m, Row G B f 6 7 u w m) ∨
    (∃ u w m, Row G B f 3 3 u w m) ∨
    ∃ u w m v z n, Row G B f 2 3 u w m ∧ Row G B f 2 3 v z n ∧
      Disjoint ((range 3).image u) ((range 3).image v) := by
  refine or_iff_not_imp_left.mpr fun noθ =>
    or_iff_not_imp_left.mpr fun no8 =>
    or_iff_not_imp_left.mpr fun no5 =>
    or_iff_not_imp_left.mpr fun no7 => ?_
  rcases p.shade.ends p.linked p.bad with h|⟨T,d⟩|⟨T,E,U,F,d,e,sep⟩
  · exact (p.no_single h).elim
  · obtain ⟨u,w,m,_,r⟩ := p.end_triangle noθ no8 no5 no7 d (k := 3) (by simp)
    exact .inl ⟨u,w,m,r⟩
  have ht := d.small
  have hu := e.small
  obtain ⟨u,w,m,t,r⟩ := p.end_triangle noθ no8 no5 no7 d (k := 2) (by omega)
  obtain ⟨v,z,n,s,h⟩ := p.end_triangle noθ no8 no5 no7 e (k := 2) (by omega)
  rw [t,s] at sep
  exact .inr ⟨u,w,m,v,z,n,r,h,sep⟩

end Chroma.Bare
end

/- TriUnique -/
section
namespace Chroma.Bare
open Finset

/-- A leaf in a bad component must meet a vertex of full internal degree.
In the all-triangle case this rules out a double mark next to its marked mate. -/
theorem Final.no_leaf_pair {V : Type} [DecidableEq V] {G : Frame V} {B : Finset V}
    {x y : V} (H : Final G) (hB : B ⊂ G.verts) (linked : (G.restrict B).Linked 1)
    (bad : ¬ (G.restrict B).Filled) (xy : y ∈ (G.restrict B).nb x)
    (degx : ((G.restrict B).nb x).card = 1) (degy : ((G.restrict B).nb y).card ≤ 2) :
    False := by
  have apart := linked.noAdjacentSingletons (H.shade hB).live bad
  have leaf := Frame.block_singleton ((G.restrict B).src xy) degx.le
  have full := apart.full_neighbor leaf xy
  omega

end Chroma.Bare
end

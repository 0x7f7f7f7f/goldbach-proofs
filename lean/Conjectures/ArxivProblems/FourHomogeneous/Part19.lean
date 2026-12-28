import Conjectures.ArxivProblems.FourHomogeneous.Part02
import Conjectures.ArxivProblems.FourHomogeneous.Part03
import Conjectures.ArxivProblems.FourHomogeneous.Part06
import Conjectures.ArxivProblems.FourHomogeneous.Part07
import Conjectures.ArxivProblems.FourHomogeneous.Part11
import Conjectures.ArxivProblems.FourHomogeneous.Part12
import Conjectures.ArxivProblems.FourHomogeneous.Part15
import Conjectures.ArxivProblems.FourHomogeneous.Part16

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- KCLegs -/
section
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes} {x y : V}

def ShortArms (G : Frame V) : Prop :=
  ∀ ⦃x y : V⦄ ⦃l : List V⦄, G.Arm x y l → l.length ≤ 1

theorem LargeBad.joints (h : LargeBad R) : G.joints.Nonempty :=
  card_pos.mp (by have := h.many; omega)

theorem LargeBad.active (h : LargeBad R) (hs : G.ShortArms) :
    ∃ x ∈ G.joints, G.ActiveJoint x := by
  have hc := h.linked.card_eq_holes_add_joints h.size
  have ha : ¬ G.verts ⊆ G.joints := fun he => by
    have := h.marked
    have := card_le_card he
    omega
  obtain ⟨a,ha,hn⟩ := not_subset.mp ha
  obtain ⟨x,y,l,p,hm⟩ := (joint_or_arm h.linked h.size h.joints ha).resolve_left hn
  have := List.length_pos_of_mem hm
  have := hs p
  exact ⟨x,p.left_joint,y,l,p,by omega⟩

structure LockedMoves (R : G.Routes) : Prop extends LargeBad R where
  short : G.ShortArms
  star : ¬ ∃ D, R.StarMove D
  tri : ¬ ∃ D, R.TriangleMove D

namespace LockedMoves

theorem spread (h : LockedMoves R) (hx : G.ActiveJoint x) :
    (∃ u v, G.TightTriangle x u v) ∧ ∀ y ∈ R.core.nb x, G.ActiveJoint y := by
  obtain ⟨w,l,p,hw⟩ := hx
  have ht : ¬ (∀ a ∈ R.core.nb x, ∀ b ∈ R.core.nb x, b ∉ R.core.nb a) := fun e =>
    h.star (R.star_move h.stable (by have := h.many; omega) h.short e ⟨w,l,p,hw⟩)
  push Not at ht
  obtain ⟨u,hu,v,hv,huv⟩ := ht
  obtain ⟨i,j,k,hg⟩ := h.toLargeBad.triple.triangle_legs h.toLargeBad.cubic h.many hu hv huv
  obtain ⟨a,pa⟩ := R.core_mem_iff_arm.mp hu
  obtain ⟨b,pb⟩ := R.core_mem_iff_arm.mp hv
  obtain ⟨c,pc⟩ := R.core_mem_iff_arm.mp huv
  obtain ⟨d,pd⟩ := R.core_mem_iff_arm.mp hg.hiI
  obtain ⟨e,pe⟩ := R.core_mem_iff_arm.mp hg.hjJ
  obtain ⟨f,pf⟩ := R.core_mem_iff_arm.mp hg.hkK
  obtain ⟨ea,eb,ec,ed,ef⟩ :=
    R.triangle_rigid h.short h.star h.tri hg pa pb pc pd pe pf
  have hi : d.length = 1 := by
    have he := R.core_mem_iff_arm.mpr ⟨l,p⟩
    rw [hg.nbi,mem_insert,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · rw [R.arm_unique h.toLargeBad.simple p pa,ea] at hw
      contradiction
    · rw [R.arm_unique h.toLargeBad.simple p pb,eb] at hw
      contradiction
    · rwa [← R.arm_unique h.toLargeBad.simple p pd]
  constructor
  · rw [List.length_eq_zero_iff.mp ea] at pa
    rw [List.length_eq_zero_iff.mp eb] at pb
    rw [List.length_eq_zero_iff.mp ec] at pc
    exact ⟨u,v,pa,pb,pc⟩
  intro y hy
  rw [hg.nbi,mem_insert,mem_insert,mem_singleton] at hy
  rcases hy with rfl|rfl|rfl
  · exact ⟨j,e,pe,ed.symm.trans hi⟩
  · exact ⟨k,f,pf,ef.symm.trans (ed.symm.trans hi)⟩
  · exact ⟨x,_,pd.reverse,by rw [List.length_reverse,hi]⟩

theorem all_active (h : LockedMoves R) : ∀ z ∈ G.joints, G.ActiveJoint z := by
  have hl : R.core.Linked 1 :=
    fun S hs hn => le_trans (by decide : 1 ≤ 3) (h.toLargeBad.triple S hs hn)
  have inv : ∀ ⦃a b⦄, b ∈ R.core.nb a → (G.ActiveJoint a ↔ G.ActiveJoint b) :=
    fun _ _ he => ⟨fun ha => (h.spread ha).2 _ he,fun hb => (h.spread hb).2 _ (R.core.symm he)⟩
  obtain ⟨x,hx,ha⟩ := h.toLargeBad.active h.short
  exact fun _ hz => ((R.core.linked_one_iff_const.mp hl) _ inv hx hz).mp ha

theorem impossible (h : LockedMoves R) : False := by
  have hs := h.toLargeBad.simple
  obtain ⟨D,hD⟩ := layout_of_triangles R hs h.short h.all_active
    (fun z hz => (h.spread (h.all_active z hz)).1)
  obtain ⟨e,he⟩ := D.bicolor
  exact h.bad (R.fill_expansion h.linked h.size h.toLargeBad.joints hs D hD e he)

end LockedMoves

theorem LargeBad.moves (h : LargeBad R) :
    (∃ x y l, G.Arm x y l ∧ 2 ≤ l.length) ∨ (G.ShortArms ∧
      ((∃ D, R.StarMove D) ∨ ∃ D, R.TriangleMove D)) := by
  by_cases hs : G.ShortArms
  · refine .inr ⟨hs,?_⟩
    by_contra! hn
    exact LockedMoves.impossible ⟨h,hs,not_exists.mpr hn.1,not_exists.mpr hn.2⟩
  unfold ShortArms at hs
  push Not at hs
  exact .inl hs

end Chroma.Frame
end

/- KCRegion -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes} {D : Finset V}

namespace Routes

def LongMove (R : G.Routes) (D : Finset V) : Prop :=
  ∃ x y l, D = {x,y} ∧ G.Arm x y l ∧ 2 ≤ l.length ∧ R.Simple

structure Region (R : G.Routes) (D : Finset V) : Prop where
  shape : R.LongMove D ∨ (G.ShortArms ∧ (R.StarMove D ∨ R.TriangleMove D))
  sub : D ⊆ G.joints
  size : 2 ≤ D.card ∧ D.card ≤ 5
  width : 4 ≤ R.crossing D ∧ R.crossing D ≤ 6
  marked : ∃ x ∈ D, ∃ y ∈ D, ∃ l, G.Arm x y l ∧ 0 < l.length
  linked : (R.core.restrict (G.joints \ D)).Linked 1
  fill : R.CanFill D

def remainder (R : G.Routes) (D : Finset V) := G.restrict (G.verts \ R.zone D)
def skeleton (R : G.Routes) (D : Finset V) := R.core.restrict (G.joints \ D)

theorem Region.nonempty (hd : R.Region D) : D.Nonempty :=
  card_pos.mp (by have := hd.size; omega)

theorem Region.outside (hd : R.Region D) (h : LargeBad R) :
    (G.joints \ D).Nonempty := card_pos.mp (by
  rw [card_sdiff_of_subset hd.sub]
  have := hd.size
  have := h.many
  omega)

theorem Region.data (hd : R.Region D) (h : LargeBad R) (kc : G.Below) :
    (R.remainder D).Shade ∧ (R.remainder D).Linked 1 ∧ ¬ (R.remainder D).Filled :=
  ⟨kc.residue R h.linked h.stable hd.sub hd.nonempty,
    R.residue_linked h.linked h.size hd.sub (hd.outside h) hd.linked,
    fun hf => h.bad (R.fill_zone h.simple hd.sub hf hd.fill)⟩

theorem Region.stage (hd : R.Region D) (h : LargeBad R) :
    (R.skeleton D).P3 ∧ (R.skeleton D).Linked 1 ∧
    (R.skeleton D).holes = R.crossing D ∧ (R.skeleton D).verts = G.joints \ D := by
  have hs : G.joints \ D ⊆ R.core.verts := sdiff_subset
  refine ⟨h.triple.p3_of_three.restrict hs,hd.linked,?_,R.core.restrict_verts hs⟩
  rw [skeleton,R.core.holes_restrict hs,h.cubic.boundary hs,R.core_cross h.simple sdiff_subset,
    R.crossing_compl hd.sub]

theorem Region.count (hd : R.Region D) (h : LargeBad R) :
    (R.skeleton D).blocks.card + 2 ≤ R.crossing D := by
  obtain ⟨hp,hl,hw,hv⟩ := hd.stage h
  by_cases hh : (R.skeleton D).Linked 2
  · have hn : (R.skeleton D).verts.Nonempty := by rw [hv]; exact hd.outside h
    rw [hh.blocks_eq hn,card_singleton]
    have := hd.width
    omega
  have := hp.block_excess hl hh
  omega

theorem Region.shore (hd : R.Region D) (h : LargeBad R)
    {T : Finset V} (ht : (R.skeleton D).Block T) :
    T ⊂ G.joints ∧ 3 ≤ R.crossing T ∧
      R.crossing T + (R.skeleton D).blocks.card ≤ R.crossing D + 1 := by
  obtain ⟨hp,hl,hw,hv⟩ := hd.stage h
  have hu := ht.2.1
  rw [hv] at hu
  have hs : T ⊂ G.joints := by
    obtain ⟨x,hx⟩ := hd.nonempty
    exact ⟨hu.trans sdiff_subset,fun e => (mem_sdiff.mp (hu (e (hd.sub hx)))).2 hx⟩
  refine ⟨hs,h.stable T hs ht.1,?_⟩
  have hb := hp.block_boundary_le hl ht
  rw [hw,skeleton,R.core.boundary_restrict hu,h.cubic.boundary hs.1,
    R.core_cross h.simple hs.1] at hb
  exact hb

end Routes

theorem LargeBad.region (h : LargeBad R) : ∃ D, R.Region D := by
  rcases h.moves with ⟨x,y,l,p,hl⟩|⟨hs,⟨D,hd⟩|⟨D,hd⟩⟩
  · refine ⟨{x,y},.inl ⟨x,y,l,rfl,p,hl,h.simple⟩,
      insert_subset p.left_joint (singleton_subset_iff.mpr p.right_joint),?_,?_,
      ⟨x,mem_insert_self _ _,y,by simp,l,p,by omega⟩,
      R.core_residue_arm h.simple h.stable p,R.canFill_long h.simple p hl⟩
    · rw [card_pair p.ne]; decide
    · rw [R.crossing_arm h.simple p]; decide
  · obtain ⟨x,hx,y,hy,l,p,he⟩ := hd.mark
    exact ⟨D,.inr ⟨hs,.inl hd⟩,hd.sub,by rw [hd.card]; decide,
      by rw [hd.cross]; decide,⟨x,hx,y,hy,l,p,by omega⟩,hd.linked,hd.fill⟩
  · obtain ⟨x,hx,y,hy,l,p,he⟩ := hd.mark
    exact ⟨D,.inr ⟨hs,.inr hd⟩,hd.sub,by rw [hd.card]; decide,
      by rw [hd.cross]; decide,⟨x,hx,y,hy,l,p,by omega⟩,hd.linked,hd.fill⟩

end Chroma.Frame
end

/- KCExterior -/
section
/-! Exterior arms of the blocks that remain after a region move. -/
namespace Chroma.Frame.Routes.Region
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {D T U : Finset V} {x y v : V} {l : List V}

theorem lift_block (hd : R.Region D) (h : LargeBad R) (ht : (R.skeleton D).Block T) :
    (R.remainder D).Block (R.zone T) :=
  R.residue_block h.simple h.linked h.size hd.sub ht

private theorem surviving (ht : (R.skeleton D).Block T) : T ⊆ G.joints \ D :=
  ht.2.1.trans inter_subset_right

theorem restrict_lift (hd : R.Region D) (ht : (R.skeleton D).Block T) :
    (R.remainder D).restrict (R.zone T) = G.restrict (R.zone T) :=
  G.restrict_restrict (R.zone_sub_residue hd.sub (surviving ht))

/-- Any nonsingleton block has an exit in the original graph. Its source
has at least two internal neighbours and hence is an original joint. -/
theorem block_origin (hd : R.Region D) (h : LargeBad R)
    (hu : (R.remainder D).Block U) (hn : 1 < U.card) :
    ∃ T, (R.skeleton D).Block T ∧ U = R.zone T := by
  have hs : U ⊆ G.verts \ R.zone D := hu.2.1.trans inter_subset_right
  have hp : U ⊂ G.verts := by
    obtain ⟨z,hz⟩ := hd.nonempty
    refine ⟨hs.trans sdiff_subset,fun e => ?_⟩
    exact (mem_sdiff.mp (hs (e (mem_filter.mp (hd.sub hz)).1))).2 (R.zone_in hz)
  obtain ⟨x,hx,y,he,hy,_⟩ := h.linked.two_edges hp hu.1
  have hc : (G.restrict U).Linked 2 := by
    rw [← G.restrict_restrict hs]
    exact hu.2.2.1
  have hdg := hc.degree (by rwa [G.restrict_verts hp.1]) (by rwa [G.restrict_verts hp.1])
    (x := x)
  have hlt := card_lt_card (show (G.restrict U).nb x ⊂ G.nb x from
    ⟨G.restrict_sub _ _,fun e => hy (G.restrict_mem.mp (e he)).2.2⟩)
  have hj : x ∈ G.joints := mem_joints.mpr (by have := G.bound x; omega)
  have hxs : x ∈ (R.skeleton D).verts := by
    rw [(hd.stage h).2.2.2]
    exact mem_sdiff.mpr ⟨hj,fun e => (mem_sdiff.mp (hs hx)).2 (R.zone_in e)⟩
  obtain ⟨T,⟨ht,hxt⟩,_⟩ := (R.skeleton D).unique_block hxs
  exact ⟨T,ht,hu.eq_of_mem (hd.lift_block h ht) hx (R.zone_in hxt)⟩

/-- Every internal vertex of an arm leaving a core block survives alone,
including the arms going into the deleted region. -/
theorem outer_singleton (hd : R.Region D) (h : LargeBad R)
    (ht : (R.skeleton D).Block T) (p : G.Arm x y l)
    (hx : x ∈ T) (hy : y ∉ T) (hv : v ∈ l) : (R.remainder D).Block {v} := by
  have hvr : v ∈ (R.remainder D).verts :=
    mem_inter.mpr ⟨p.in_verts hv,R.residue_arm hd.sub (surviving ht hx) p hv⟩
  obtain ⟨U,⟨hu,hvu⟩,_⟩ := (R.remainder D).unique_block hvr
  by_cases hn : 1 < U.card
  · obtain ⟨S,hs,rfl⟩ := hd.block_origin h hu hn
    obtain ⟨hxs,hys⟩ := (R.arm_mem_zone_iff (surviving hs |>.trans sdiff_subset) p hv).mp hvu
    exact (hy (hs.eq_of_mem ht hxs hx ▸ hys)).elim
  have he := eq_of_subset_of_card_le (singleton_subset_iff.mpr hvu)
    (by rw [card_singleton]; omega)
  rwa [he]

theorem outer_length (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (ht : (R.skeleton D).Block T) (p : G.Arm x y l) (hx : x ∈ T) (hy : y ∉ T) :
    l.length ≤ 1 := by
  match l with
  | [] | [_] => simp
  | a :: b :: l =>
    obtain ⟨hp,hl,hb⟩ := hd.data h kc
    have ha := hd.outer_singleton h ht p hx hy (List.mem_cons_self ..)
    have hb' := hd.outer_singleton h ht p hx hy (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have he := p.line
    rw [Line] at he
    have hab : b ∈ G.nb a := he.2.2.2.head_mem
    exact (hl.noAdjacentSingletons hp.live hb ha hb' (G.restrict_mem.mpr
      ⟨R.residue_arm hd.sub (surviving ht hx) p (List.mem_cons_self ..),hab,
        R.residue_arm hd.sub (surviving ht hx) p
          (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩)).elim

/-- An exterior arm of a non-ring block cannot have even one internal
vertex, as that would give adjacent blocks with soft colorings. -/
theorem direct_of_nonring (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (ht : (R.skeleton D).Block T) (hr : ¬ (G.restrict (R.zone T)).OddRing)
    (p : G.Arm x y l) (hx : x ∈ T) (hy : y ∉ T) : l = [] := by
  cases l with
  | nil => rfl
  | cons a l =>
    obtain ⟨hp,hl,hb⟩ := hd.data h kc
    have hz := hd.lift_block h ht
    have hs := hd.outer_singleton h ht p hx hy (List.mem_cons_self ..)
    have ha : a ∉ R.zone T := fun e => hy ((R.arm_mem_zone_iff
      (surviving ht |>.trans sdiff_subset) p (List.mem_cons_self ..)).mp e).2
    have he : a ∈ (R.remainder D).nb x :=
      G.restrict_mem.mpr ⟨R.residue_joint hd.sub (surviving ht hx),p.head_mem,
        R.residue_arm hd.sub (surviving ht hx) p (List.mem_cons_self ..)⟩
    rw [← hd.restrict_lift ht] at hr
    exact (hb (hl.filled_of_adj_soft hp.live hz hs
      (fun e => ha (e.symm ▸ mem_singleton_self a)) (R.zone_in hx) (mem_singleton_self _) he
      (hp.nonring hl hb hz hr) (hs.softAll_of_one (card_singleton _)))).elim

/-- At least one of two adjacent core blocks expands to an odd ring. -/
theorem odd_of_adj (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (ht : (R.skeleton D).Block T) (hu : (R.skeleton D).Block U) (hne : T ≠ U)
    (hx : x ∈ T) (hy : y ∈ U) (he : y ∈ (R.skeleton D).nb x) :
    (G.restrict (R.zone T)).OddRing ∨ (G.restrict (R.zone U)).OddRing := by
  by_cases hr : (G.restrict (R.zone T)).OddRing
  · exact .inl hr
  right
  obtain ⟨l,p⟩ := R.core_mem_iff_arm.mp (R.core.restrict_sub _ _ he)
  have hyt : y ∉ T := fun h' => hne (ht.eq_of_mem hu h' hy)
  rw [hd.direct_of_nonring h kc ht hr p hx hyt] at p
  have hyz : y ∉ R.zone T :=
    mt (R.zone_joint (surviving ht |>.trans sdiff_subset) p.right_joint).mp hyt
  have he' : y ∈ (R.remainder D).nb x :=
    G.restrict_mem.mpr ⟨R.residue_joint hd.sub (surviving ht hx),p.head_mem,
      R.residue_joint hd.sub (surviving hu hy)⟩
  obtain ⟨hp,hl,hb⟩ := hd.data h kc
  rw [← hd.restrict_lift ht] at hr
  rw [← hd.restrict_lift hu]
  exact hp.odd_neighbor hl hb (hd.lift_block h ht) (hd.lift_block h hu)
    (fun e => hyz (e.symm ▸ R.zone_in hy)) (R.zone_in hx) (R.zone_in hy) he' hr

end Chroma.Frame.Routes.Region
end

/- KCBlockSize -/
section
/-! Counting the joints in each surviving core block. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {D T : Finset V} {x : V}

theorem OddRing.degree (ho : G.OddRing) (hx : x ∈ G.verts) : (G.nb x).card = 2 := by
  obtain ⟨l,p,hv,_⟩ := ho
  rw [← hv,List.mem_toFinset] at hx
  exact p.degree hx

theorem OddRing.no_joints (ho : G.OddRing) : G.joints = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have he := ho.degree (mem_filter.mp hx).1
  rw [mem_joints.mp hx] at he
  contradiction

theorem Listed.nonring_joints (hl : G.Listed) (hr : ¬ G.OddRing) :
    G.joints.card = 2 ∨ G.joints.card = 4 ∨ G.joints.card = 6 := by
  obtain ⟨r,he|he⟩ := hl.resolve_left hr
  · rcases he with he|he|he|he
    · exact .inl he.1
    all_goals rw [board_joint_count he]; decide
  rw [board_joint_count he]; decide

namespace Routes
variable (R)

theorem zone_nb_image (ht : T ⊆ G.joints) (hx : x ∈ T) :
    (R.core.restrict T).nb x = ((G.restrict (R.zone T)).nb x).image (R.dst x) := by
  ext y
  rw [R.core.restrict_mem,mem_image]
  constructor
  · rintro ⟨_,he,hy⟩
    obtain ⟨_,a,ha,rfl⟩ := R.core_mem.mp he
    exact ⟨a,G.restrict_mem.mpr ⟨R.zone_in hx,ha,(R.zone_touch ht hx ha).mpr hy⟩,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨_,ha,hz⟩ := G.restrict_mem.mp ha
    exact ⟨hx,R.core_mem.mpr ⟨ht hx,a,ha,rfl⟩,(R.zone_touch ht hx ha).mp hz⟩

theorem zone_degree (hR : R.Simple) (ht : T ⊆ G.joints) (hx : x ∈ T) :
    ((G.restrict (R.zone T)).nb x).card = ((R.core.restrict T).nb x).card := by
  rw [R.zone_nb_image ht hx,card_image_of_injOn
    ((hR x (ht hx)).mono (coe_subset.mpr (G.restrict_sub _ _)))]

theorem zone_joints (hR : R.Simple) (ht : T ⊆ G.joints) :
    (G.restrict (R.zone T)).joints = (R.core.restrict T).joints := by
  ext x
  by_cases hx : x ∈ T
  · rw [mem_joints,mem_joints,R.zone_degree hR ht hx]
  constructor
  · intro hj
    have hz := (mem_inter.mp (mem_filter.mp hj).1).2
    have he := mem_joints.mp hj
    have hg : x ∈ G.joints := mem_joints.mpr (by rw [← G.restrict_full he]; exact he)
    exact (hx ((R.zone_joint ht hg).mp hz)).elim
  · exact fun hj => (hx (mem_inter.mp (mem_filter.mp hj).1).2).elim

/-- In a nonsingleton bridgeless core block the exit vertices are exactly
the joints that lose one neighbour upon restriction. -/
theorem zone_card (hR : R.Simple) (ht : T ⊆ G.joints) (hc : (R.core.restrict T).Linked 2)
    (hn : 1 < T.card) : T.card = R.crossing T + (G.restrict (R.zone T)).joints.card := by
  have h3 := hc.three_of_two (by rwa [R.core.restrict_verts ht])
  have he := hc.card_eq_holes_add_joints h3
  rw [R.core.restrict_verts ht,R.core.holes_restrict ht,(R.core_cubic hR).boundary ht,
    R.core_cross hR ht,← R.zone_joints hR ht] at he
  exact he

namespace Region
variable {R}

theorem card_eq (hd : R.Region D) (h : LargeBad R) (ht : (R.skeleton D).Block T)
    (hn : 1 < T.card) : T.card = R.crossing T + (G.restrict (R.zone T)).joints.card := by
  have hs : T ⊆ G.joints \ D := ht.2.1.trans inter_subset_right
  refine R.zone_card h.simple (hd.shore h ht).1.1 ?_ hn
  rw [← R.core.restrict_restrict hs]
  exact ht.2.2.1

theorem zone_listed (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (ht : (R.skeleton D).Block T) (hn : 1 < T.card) : (G.restrict (R.zone T)).Listed := by
  obtain ⟨hp,hl,hb⟩ := hd.data h kc
  rw [← hd.restrict_lift ht]
  exact hp.bad_block hl hb (hd.lift_block h ht) (hn.trans_le (card_le_card R.zone_in))

/-- The actual odd ring has degree two at every surviving original joint.
Its core therefore has at least three vertices, even when block size is
not given in advance. -/
theorem three_of_odd (hd : R.Region D) (h : LargeBad R) (ht : (R.skeleton D).Block T)
    (hr : (G.restrict (R.zone T)).OddRing) : 3 ≤ T.card := by
  obtain ⟨x,hx⟩ := ht.1
  have hs := (hd.shore h ht).1.1
  have he := hr.degree (x := x) (by rw [G.restrict_verts (R.zone_sub hs)]; exact R.zone_in hx)
  rw [R.zone_degree h.simple hs hx] at he
  have hv := R.core.restrict_verts hs
  have hlt := card_lt_card (show (R.core.restrict T).nb x ⊂ (R.core.restrict T).verts from
    ⟨(R.core.restrict T).nb_sub x,fun e =>
      (R.core.restrict T).loop x (e (by rwa [hv]))⟩)
  rw [hv,he] at hlt
  exact hlt

theorem card_of_odd (hd : R.Region D) (h : LargeBad R) (ht : (R.skeleton D).Block T)
    (hr : (G.restrict (R.zone T)).OddRing) : T.card = R.crossing T := by
  have h3 := hd.three_of_odd h ht hr
  rw [hd.card_eq h ht (by omega),hr.no_joints,card_empty,add_zero]

theorem card_of_nonring (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (ht : (R.skeleton D).Block T) (hn : 1 < T.card)
    (hr : ¬ (G.restrict (R.zone T)).OddRing) :
    T.card = R.crossing T + 2 ∨ T.card = R.crossing T + 4 ∨ T.card = R.crossing T + 6 := by
  have he := (hd.zone_listed h kc ht hn).nonring_joints hr
  rw [hd.card_eq h ht hn]
  omega

theorem five_of_nonring (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (ht : (R.skeleton D).Block T) (hn : 1 < T.card)
    (hr : ¬ (G.restrict (R.zone T)).OddRing) : 5 ≤ T.card := by
  have := hd.card_of_nonring h kc ht hn hr
  have := (hd.shore h ht).2.1
  omega

theorem odd_iff_card (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (ht : (R.skeleton D).Block T) : (G.restrict (R.zone T)).OddRing ↔ T.card = R.crossing T := by
  refine ⟨hd.card_of_odd h ht,fun he => ?_⟩
  by_contra hr
  have := (hd.shore h ht).2.1
  have := hd.card_of_nonring h kc ht (by omega) hr
  omega

theorem card_bound (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (ht : (R.skeleton D).Block T) : T.card ≤ 12 := by
  by_cases hn : 1 < T.card
  · have := hd.card_eq h ht hn
    have := (hd.zone_listed h kc ht hn).bound
    have := (hd.shore h ht).2.2
    have := hd.width
    have : 0 < (R.skeleton D).blocks.card := card_pos.mpr ⟨T,mem_blocks.mpr ht⟩
    omega
  omega

end Region
end Routes
end Chroma.Frame
end

/- SelectedWidth -/
section
namespace Chroma.Frame.Selected
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {t : Fin 3 → V}

theorem three_verts (h : G.Selected t) : 3 ≤ G.verts.card := by
  obtain ⟨x,hx⟩ := h.hj
  exact (mem_joints.mp hx).symm.le.trans (card_le_card (G.nb_sub x))

theorem not_ring (h : G.Selected t) : ¬ G.OddRing :=
  fun ho => h.hj.ne_empty ho.no_joints

theorem three_holes (h : G.Selected t) : 3 ≤ G.holes := by
  have hs : univ.image t ⊆ G.verts := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (G.nb (t i)).card by rw [h.degree]; decide)
    exact G.src hy
  calc
    3 = ∑ _ ∈ univ.image t, (1 : ℕ) := by simp [card_image_of_injective _ h.inj]
    _ = ∑ x ∈ univ.image t, (3 - (G.nb x).card) := by
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      rw [h.degree]
    _ ≤ G.holes := sum_le_sum_of_subset hs

/-- Every disjoint triple of successive internal vertices uses at least
one selected vertex. Count the triples from the start of the line. -/
private theorem line_bound (ht : G.Tight t) {x y : V} {l : List V}
    (p : G.Line y x l) (hd : l.Nodup) :
    l.length ≤ 3 * (l.toFinset ∩ univ.image t).card + 2 := by
  induction n : l.length using Nat.strong_induction_on generalizing x l with
  | ind n ih =>
    rcases l with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> simp only [List.length_nil,List.length_cons] at n
    · omega
    · omega
    · omega
    simp only [List.nodup_cons,List.mem_cons,not_or] at hd
    obtain ⟨⟨_,hac,ha⟩,⟨_,hb⟩,hc,hd⟩ := hd
    have hs : l.toFinset ∩ univ.image t ⊂ (a :: b :: c :: l).toFinset ∩ univ.image t := by
      refine ⟨inter_subset_inter ?_ (Subset.refl _),fun back => ?_⟩
      · intro z hz
        exact List.mem_toFinset.mpr (.tail _ (.tail _ (.tail _ (List.mem_toFinset.mp hz))))
      have free {z : V} (hz : z ∈ a :: b :: c :: l) (hn : z ∉ l) : G.Spare t z := by
        refine ⟨p.degree hz,fun i he => hn (List.mem_toFinset.mp (mem_inter.mp (back ?_)).1)⟩
        exact mem_inter.mpr ⟨List.mem_toFinset.mpr hz,mem_image.mpr ⟨i,mem_univ _,he.symm⟩⟩
      rw [Line,Line,Line] at p
      obtain ⟨_,_,_,hab,_,_,hbc,_⟩ := p
      exact hac (ht a b c (free (by simp) ha) (free (by simp) hb) (free (by simp) hc) hab hbc)
    rw [Line,Line,Line] at p
    obtain ⟨_,_,_,_,_,_,_,_,_,q⟩ := p
    have := ih l.length (by omega) q hd rfl
    have := card_lt_card hs
    omega

theorem width_le_eleven (h : G.Selected t) (ht : G.Tight t) {R : G.Routes} {x p : V}
    (hx : x ∈ G.joints) (hp : p ∈ G.nb x) : R.width x p ≤ 11 := by
  have q := R.arm hx hp
  have := line_bound ht q.line q.nodup
  have hc := card_le_card (show (R.path x p).toFinset ∩ univ.image t ⊆ univ.image t from
    inter_subset_right)
  rw [card_image_of_injective _ h.inj,card_univ,Fintype.card_fin] at hc
  unfold Routes.width
  omega

end Chroma.Frame.Selected
end

/- ArmTable -/
section
/-! Reading literal tables from a chart. The coordinate (i,0) names
joint i. For j positive, (k,j) names the j-th internal vertex along
the route departing from exit k. -/
namespace Chroma.Board.ArmTable
open Finset

variable {V : Type} {G : Frame V}

private def point (x y : V) (l : List V) (i : ℕ) : V :=
  ((x :: l).drop i).headD y

private theorem last_point (x y : V) (l : List V) :
    point x y l l.length = l.reverse.headD x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    exact (ih a).trans (Frame.splitArm_last [] l a x).symm

variable [DecidableEq V] {R : G.Routes} {v p : ℕ → V} {P : Board} {k i : ℕ}
  {t : Fin 3 → V}

private theorem point_nb {x y : V} {l : List V} (h : G.Line y x l) (hi : i < l.length) :
    G.nb (point x y l (i+1)) = {point x y l i,point x y l (i+2)} := by
  induction l generalizing i x with
  | nil => exact (Nat.not_lt_zero _ hi).elim
  | cons a l ih =>
    rw [Frame.Line] at h
    cases i with
    | zero => exact h.2.1
    | succ i => exact ih h.2.2.2 (Nat.lt_of_succ_lt_succ hi)

abbrev Pos := ℕ × ℕ

def active (P : Board) (z : Pos) : Prop :=
  if z.2 = 0 then z.1 < P.size else z.1 < 3*P.size ∧ z.2 ≤ P.span z.1

def walk (P : Board) (k i : ℕ) : Pos :=
  if i = 0 then (k/3,0) else if P.span k < i then (P.mate k/3,0) else (k,i)

def first (P : Board) (k : ℕ) : Pos :=
  if k < P.mate k then walk P k 1 else walk P (P.mate k) (P.span k)

def row (P : Board) (z : Pos) : Finset Pos :=
  let k := z.1
  if z.2 = 0 then {first P (3*k),first P (3*k+1),first P (3*k+2)}
  else {walk P k (z.2-1),walk P k (z.2+1)}

def readAt (R : G.Routes) (v p : ℕ → V) (z : Pos) : V :=
  let k := z.1
  if z.2 = 0 then v k
  else point (v (k/3)) (R.dst (v (k/3)) (p k)) (R.path (v (k/3)) (p k)) z.2

variable (h : P.Chart R v p)
include h

private theorem walk_eq (hk : k < 3*P.size) (i : ℕ) :
    readAt R v p (walk P k i) =
      point (v (k/3)) (R.dst (v (k/3)) (p k)) (R.path (v (k/3)) (p k)) i := by
  unfold walk
  split
  next hi => subst i; rfl
  next hi =>
    split
    next hi' =>
      have hl : (v (k/3) :: R.path (v (k/3)) (p k)).length ≤ i := by
        rw [List.length_cons,← Frame.Routes.width,h.width k hk]
        exact hi'
      rw [point,List.drop_eq_nil_of_le hl,List.headD_nil,h.dst k hk]
      rfl
    next => exact ite_eq_right hi

private theorem first_eq (hk : k < 3*P.size) : readAt R v p (first P k) = p k := by
  unfold first
  split
  · rw [walk_eq h hk]
    exact R.head (h.joint (by omega)) (h.port_mem hk)
  · have hm := h.bound k hk
    rw [walk_eq h hm,← h.span_mate hk,← h.width _ hm,Frame.Routes.width,last_point,
      ← Frame.Routes.back,h.back _ hm,h.mate_mate hk]

theorem read_ok {z : Pos} (hz : active P z) :
    readAt R v p z ∈ G.verts ∧ G.nb (readAt R v p z) = (row P z).image (readAt R v p) := by
  obtain ⟨k,i⟩ := z
  cases i with
  | zero =>
    change k < P.size at hz
    refine ⟨(mem_filter.mp (h.joint hz)).1,?_⟩
    change G.nb (v k) =
      ({first P (3*k),first P (3*k+1),first P (3*k+2)} : Finset Pos).image _
    rw [h.row _ hz,image_insert,image_insert,image_singleton,
      first_eq h (by omega),first_eq h (by omega),first_eq h (by omega)]
  | succ i =>
    change k < 3*P.size ∧ i+1 ≤ P.span k at hz
    have hi : i < (R.path (v (k/3)) (p k)).length :=
      by rw [← Frame.Routes.width,h.width k hz.1]; exact hz.2
    have hb := point_nb (R.arm (h.joint (by omega)) (h.port_mem hz.1)).line hi
    refine ⟨G.src (hb.symm ▸ mem_insert_self _ _),?_⟩
    change G.nb (point (v (k/3)) (R.dst (v (k/3)) (p k)) (R.path (v (k/3)) (p k)) (i+1)) =
      ({walk P k i,walk P k (i+2)} : Finset Pos).image _
    rw [image_insert,image_singleton,walk_eq h hz.1,walk_eq h hz.1,hb]

omit h

def Witness (P : Board) (j : ℕ) (a : List Pos) : Prop :=
  let s := specialTables[j]?.getD []
  let u := fun i : ℕ => a[i]?.getD (0,0)
  0 < s.length ∧ WellFormed s ∧
    2 * s.length = 2 * P.size + ∑ k ∈ range (3*P.size), P.span k ∧
    ∀ i < s.length, active P (u i) ∧ row P (u i) = (typed s i).image u

instance (P : Board) (j : ℕ) (a : List Pos) : Decidable (Witness P j a) := by
  unfold Witness WellFormed active
  infer_instance

theorem has (hs : G.Selected t) (ho : P.Occurs R) (hw : ∃ j a, Witness P j a) :
    ∃ s ∈ specialTables, G.Has s := by
  obtain ⟨v,p,ch⟩ := ho
  obtain ⟨j,a,hj⟩ := hw
  let s := specialTables[j]?.getD []
  let u := fun i : ℕ => a[i]?.getD (0,0)
  let f := readAt R v p ∘ u
  have hn : 0 < s.length := hj.1
  have hm : s ∈ specialTables := by
    unfold s
    cases he : specialTables[j]? with
    | none => unfold s at hn; rw [he] at hn; exact (Nat.not_lt_zero _ hn).elim
    | some b => exact List.mem_of_getElem? he
  have he : G.verts.card = s.length := by
    have hc : 2 * s.length = 2 * P.size + ∑ k ∈ range (3*P.size), P.span k := hj.2.2.1
    rw [← ch.holes hs.linked hs.three_verts hs.hj,ch.size_eq] at hc
    rw [hs.linked.card_eq_holes_add_joints hs.three_verts]
    omega
  have hnb (i : ℕ) (hi : i < s.length) : G.nb (f i) = (typed s i).image f := by
    change G.nb (readAt R v p (u i)) = _
    rw [(read_ok ch (hj.2.2.2 i hi).1).2,(hj.2.2.2 i hi).2,image_image]
  let S := (range s.length).image f
  have hS : S ⊆ G.verts := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact (read_ok ch (hj.2.2.2 i (mem_range.mp hi)).1).1
  have hz : G.cross S = 0 := by
    apply sum_eq_zero
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have hu := mem_range.mp hi
    rw [hnb _ hu,sdiff_eq_empty_iff_subset.mpr (image_mono f (hj.2.1 i hu)),card_empty]
  have hv : G.verts = (range s.length).image f := by
    apply Subset.antisymm _ hS
    by_contra he
    have := hs.linked S ⟨hS,he⟩ ⟨f 0,mem_image_of_mem f (mem_range.mpr hn)⟩
    omega
  exact ⟨s,hm,f,hv,card_image_iff.mp (by rw [← hv,he,card_range]),hnb⟩

end Chroma.Board.ArmTable
end

/- ArmShapes -/
section
namespace Chroma.Board.ArmTable

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes} {t : Fin 3 → V}

theorem quad (hs : G.Selected t) (h : Among R tetra tetraIndex fourShort) :
    ∃ s ∈ specialTables, G.Has s := by
  obtain ⟨x,hx,hi⟩ := h
  have he : ∀ x ∈ fourShort, ShortLift.Short (tetra.withCode tetraIndex x) := by
    unfold ShortLift.Short
    decide +kernel
  apply has hs (ShortLift.chart hi (he x hx))
  simp only [fourShort,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact ⟨15,[(0,0),(1,0),(2,0),(3,0),(1,1),(2,1),(4,1),(5,1)],by decide +kernel⟩
  · exact ⟨15,[(0,0),(2,0),(1,0),(3,0),(0,1),(2,1),(4,1),(8,1)],by decide +kernel⟩
  · exact ⟨15,[(0,0),(3,0),(1,0),(2,0),(0,1),(1,1),(5,1),(8,1)],by decide +kernel⟩

/-- All arms except the chosen one are recovered exactly by the code. -/
def Single (P : Board) (idx x k r : ℕ) : Prop :=
  k < 3*P.size ∧ bitPair x (dataIx idx k) = r ∧
    ∀ j < 3*P.size, j ≠ k → j ≠ P.mate k → bitPair x (dataIx idx j) < 2

instance (P : Board) (idx x k r : ℕ) : Decidable (Single P idx x k r) := by
  unfold Single
  infer_instance

def stretch (P : Board) (idx x k m : ℕ) : Board :=
  {P with span := fun j => if j = k ∨ j = P.mate k then m else bitPair x (dataIx idx j)}

theorem recover_bound {P : Board} {idx x k r : ℕ} (ht : ∀ ⦃x y : V⦄ ⦃l : List V⦄, G.Arm x y l → l.length ≤ 11)
    (h : InstanceOf R P idx x) (hc : Single P idx x k r) :
    ∃ m, armRep m = r ∧ m ≤ 11 ∧ (stretch P idx x k m).Occurs R := by
  obtain ⟨w,⟨v,p,ch⟩,hw⟩ := h
  refine ⟨w k,(hw k hc.1).trans hc.2.1,?_,v,p,ch.verts,ch.inj,ch.row,ch.bound,ch.dst,ch.back,?_⟩
  · have h₁ : k/3 < P.size := by have := hc.1; omega
    have h₂ : R.width (v (k/3)) (p k) ≤ 11 := ht (R.arm (ch.joint h₁) (ch.port_mem hc.1))
    rw [ch.width k hc.1] at h₂
    exact h₂
  intro j hj
  refine (ch.width j hj).trans ?_
  change w j = if j = k ∨ j = P.mate k then w k else bitPair x (dataIx idx j)
  split
  next e =>
    rcases e with e|e
    · rw [e]
    · rw [e]; exact ch.span_mate hc.1
  next e =>
    have h₁ := hc.2.2 j hj (fun a => e (.inl a)) (fun a => e (.inr a))
    have h₂ : armRep (w j) = bitPair x (dataIx idx j) := hw j hj
    unfold armRep at h₂
    split at h₂ <;> omega

def arm (k m : ℕ) : List Pos := (List.range m).map fun i => (k,i+1)

def evenList : List ℕ := [2,4,6,8,10]

theorem even_mem {m : ℕ} (hp : 0 < m) (he : m % 2 = 0) (hb : m ≤ 11) : m ∈ evenList := by
  simp only [evenList,List.mem_cons,List.not_mem_nil,or_false]
  omega

private def RungMap (x k : ℕ) (a : List Pos) (rev : Bool) : Prop :=
  Single prism prismIndex x k 2 ∧
    ∀ m ∈ evenList, Witness (stretch prism prismIndex x k m) (15 + m/2)
      (a ++ if rev then (arm k m).reverse else arm k m)

private instance (x k : ℕ) (a : List Pos) (rev : Bool) : Decidable (RungMap x k a rev) := by
  unfold RungMap
  infer_instance

private theorem rung_map (x : ℕ) (hx : x ∈ rung) : ∃ k a rev, RungMap x k a rev := by
  simp only [rung,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,[(1,0),(2,0),(0,0),(4,0),(5,0),(3,0),(4,1)],false,by decide +kernel⟩
  · exact ⟨5,[(0,0),(2,0),(1,0),(3,0),(5,0),(4,0),(1,1)],false,by decide +kernel⟩
  · exact ⟨8,[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(0,1)],false,by decide +kernel⟩
  · exact ⟨8,[(3,0),(4,0),(5,0),(0,0),(1,0),(2,0),(10,1)],true,by decide +kernel⟩
  · exact ⟨5,[(3,0),(5,0),(4,0),(0,0),(2,0),(1,0),(11,1)],true,by decide +kernel⟩
  · exact ⟨2,[(4,0),(5,0),(3,0),(1,0),(2,0),(0,0),(14,1)],true,by decide +kernel⟩

theorem rung_has_bound (hs : G.Selected t) (ht : ∀ ⦃x y : V⦄ ⦃l : List V⦄, G.Arm x y l → l.length ≤ 11) (h : Among R prism prismIndex rung) :
    ∃ s ∈ specialTables, G.Has s := by
  obtain ⟨x,hx,h⟩ := h
  obtain ⟨k,a,rev,he⟩ := rung_map x hx
  obtain ⟨m,hm,hb,ho⟩ := recover_bound ht h he.1
  have hu : m ∈ evenList := by
    unfold armRep at hm
    split at hm
    · omega
    · exact even_mem (by omega) (by omega) hb
  exact has hs ho ⟨_,_,he.2 m hu⟩

theorem twin_has_bound (hs : G.Selected t) (ht : ∀ ⦃x y : V⦄ ⦃l : List V⦄, G.Arm x y l → l.length ≤ 11) (h : Among R twin twinIndex twinBad) :
    ∃ s ∈ specialTables, G.Has s := by
  obtain ⟨x,hx,h⟩ := h
  have he : ∀ x ∈ twinBad, Single twin twinIndex x 4 (bitPair x 4) ∧ bitPair x 4 % 2 = 1 :=
    by decide +kernel
  obtain ⟨m,hm,hb,ho⟩ := recover_bound ht h (he x hx).1
  have hu : m ∈ [1,3,5,7,9,11] := by
    have hp := (he x hx).2
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    unfold armRep at hm
    split at hm <;> omega
  have hmap : ∀ x ∈ twinBad, ∀ m ∈ [1,3,5,7,9,11], armRep m = bitPair x 4 →
      Witness (stretch twin twinIndex x 4 m) (21 + m/2)
        ([(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(1,1),(7,1),(11,1)] ++ arm 4 m) := by
    decide +kernel
  exact has hs ho ⟨_,_,hmap x hx m hu hm⟩

end Chroma.Board.ArmTable
end

/- SelectedTables -/
section
namespace Chroma
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes} {t : Fin 3 → V}

namespace Board.ArmTable

private def parallelBoard (m n : ℕ) : Board :=
  ⟨2,fun k => (k+3) % 6,fun k => if k % 3 = 0 then 0 else if k % 3 = 1 then m else n⟩

private theorem parallel_occurs {x y a b : V} (h : R.Theta) (hj : G.joints = {x,y})
    (hx : G.nb x = {y,a,b}) : (parallelBoard (R.width x a) (R.width x b)).Occurs R := by
  have hj' := hj.trans (pair_comm _ _)
  have hy : y ∈ G.nb x := by rw [hx]; simp
  have ha : a ∈ G.nb x := by rw [hx]; simp
  have hb : b ∈ G.nb x := by rw [hx]; simp
  have e₁ := R.pair_back hj hy
  have e₂ := R.pair_back hj ha
  have e₃ := R.pair_back hj hb
  have hz := (R.pair_zero hj hy).mpr rfl
  let v := fun i : ℕ => if i = 0 then x else y
  let p := fun i : ℕ => ([y,a,b,R.back x y,R.back x a,R.back x b][i]?).getD x
  have hv : (range 2).image v = G.joints := by
    rw [show range 2 = {0,1} by decide,image_insert,image_singleton,hj]
    rfl
  have hi : Set.InjOn v (↑(range 2) : Set ℕ) := card_image_iff.mp (by rw [hv,h.1,card_range])
  refine ⟨v,p,hv,hi,?_,?_,?_,?_,?_⟩
  · intro i hi
    change i < 2 at hi
    interval_cases i
    · exact hx
    · change G.nb y = {R.back x y,R.back x a,R.back x b}
      rw [← R.pair_back_image hj',hx,image_insert,image_insert,image_singleton]
  · change ∀ k < 6, (k+3) % 6 < 6
    exact fun _ _ => Nat.mod_lt _ (by decide)
  · intro k hk
    change k < 6 at hk
    apply R.pair_dst
    · interval_cases k <;> simp [parallelBoard,v] <;> first | exact hj | exact hj'
    · interval_cases k <;>
        first | exact hy | exact ha | exact hb | exact e₁.1 | exact e₂.1 | exact e₃.1
  · intro k hk
    change k < 6 at hk
    interval_cases k <;> first | rfl | exact e₁.2.1 | exact e₂.2.1 | exact e₃.2.1
  · intro k hk
    change k < 6 at hk
    interval_cases k <;>
      first | rfl | exact hz | exact e₁.2.2.trans hz | exact e₂.2.2 | exact e₃.2.2

private theorem theta_map : ∀ m ∈ evenList, ∀ n ∈ evenList, m ≤ n →
    Witness (parallelBoard m n) ((m/2-1)*(12-m/2)/2 + (n/2-m/2))
      ([(0,0),(1,0)] ++ arm 1 m ++ arm 2 n) := by
  decide +kernel

theorem theta_has_bound (hs : G.Selected t) (ht : ∀ ⦃x y : V⦄ ⦃l : List V⦄, G.Arm x y l → l.length ≤ 11) (h : R.Theta) :
    ∃ s ∈ specialTables, G.Has s := by
  obtain ⟨x,y,_,hj⟩ := card_eq_two.mp h.1
  obtain ⟨hy,he⟩ := R.theta_out h hj
  have hx : x ∈ G.joints := by rw [hj]; simp
  have hc : ((G.nb x).erase y).card = 2 := by rw [card_erase_of_mem hy,Frame.mem_joints.mp hx]
  have hm (a : V) (ha : a ∈ (G.nb x).erase y) : R.width x a ∈ evenList := by
    obtain ⟨h₁,h₂⟩ := mem_erase.mp ha
    exact even_mem (Nat.pos_of_ne_zero ((R.pair_zero hj h₂).not.mpr h₁))
      (Nat.even_iff.mp (he a h₂)) (ht (R.arm hx h₂))
  have sorted (a b : V) (hab : (G.nb x).erase y = {a,b}) (hle : R.width x a ≤ R.width x b) :
      ∃ s ∈ specialTables, G.Has s := by
    have he' : G.nb x = {y,a,b} := by rw [← hab,insert_erase hy]
    have hw := theta_map _ (hm a (by rw [hab]; simp)) _ (hm b (by rw [hab]; simp)) hle
    exact has hs (parallel_occurs h hj he') ⟨_,_,hw⟩
  obtain ⟨a,b,_,hab⟩ := card_eq_two.mp hc
  rcases le_total (R.width x a) (R.width x b) with hle|hle
  · exact sorted _ _ hab hle
  · exact sorted _ _ (hab.trans (pair_comm a b)) hle

end Board.ArmTable

open Board

theorem Frame.Selected.special_tables_bound (hs : G.Selected t) (ht : ∀ ⦃x y : V⦄ ⦃l : List V⦄, G.Arm x y l → l.length ≤ 11) (hl : G.Listed) :
    ∃ s ∈ specialTables, G.Has s := by
  rcases hl with h|⟨R,(h|h|h|h)|h⟩
  · exact (hs.not_ring h).elim
  · exact ArmTable.theta_has_bound hs ht h
  · exact ArmTable.quad hs h
  · exact ArmTable.rung_has_bound hs ht h
  · exact ArmTable.twin_has_bound hs ht h
  · have := holes_two h hs.linked hs.three_verts hs.hj
    have := hs.three_holes
    omega

theorem Frame.Selected.special_tables (hs : G.Selected t) (ht : G.Tight t) (hl : G.Listed) :
    ∃ s ∈ specialTables, G.Has s := by
  refine hs.special_tables_bound ?_ hl
  intro x y l p
  obtain ⟨R⟩ := Frame.has_routes hs.linked hs.three_verts
  have he := hs.width_le_eleven (R := R) ht p.left_joint p.head_mem
  rwa [Frame.Routes.width,(R.of_arm p).2] at he

end Chroma
end

/- OSLeafLaw -/
section
namespace Chroma
open Finset Chroma.Frame

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}

theorem Frame.Routes.Region.leaf_arm {D : Finset V} {x y : V} {l : List V}
    (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (hx : x ∈ G.joints \ D) (hn : ((R.skeleton D).nb x).card ≤ 1)
    (p : G.Arm x y l) : l = [] := by
  have hb : (R.skeleton D).Block {x} :=
    block_singleton (by rwa [(hd.stage h).2.2.2]) hn
  refine hd.direct_of_nonring h kc hb ?_ p (mem_singleton_self _) (fun e => ?_)
  · intro hr
    have := hd.three_of_odd h hb hr
    rw [card_singleton] at this
    contradiction
  · exact p.ne (mem_singleton.mp e).symm

namespace OS
variable {g : Core} {d : Finset ℕ} {f : ℕ → V} {m t b : ℕ}

theorem outside_of_model (hm : R.core.Models g.table f) (hs : d ⊆ range g.table.length)
    {x : ℕ} (hx : x < g.table.length) (ho : x ∉ d) : f x ∈ G.joints \ d.image f := by
  refine mem_sdiff.mpr ⟨?_,fun e => ?_⟩
  · rw [← R.core_verts,hm.verts]
    exact mem_image_of_mem f (mem_range.mpr hx)
  · obtain ⟨y,hy,he⟩ := mem_image.mp e
    exact ho (hm.inj (hs hy) (mem_range.mpr hx) he ▸ hy)

theorem testLeaf_sound (hm : R.core.Models g.table f) (hs : d ⊆ range g.table.length)
    (hd : R.Region (d.image f)) (h : LargeBad R) (kc : G.Below)
    {x : ℕ} {y : V} {l : List V} (hx : testLeaf g d x = true) (p : G.Arm (f x) y l) :
    l = [] := by
  rw [testLeaf,decide_eq_true_eq] at hx
  obtain ⟨hx,ho,hn⟩ := hx
  refine hd.leaf_arm h kc (outside_of_model hm hs hx ho) ?_ p
  suffices hsub : (R.skeleton (d.image f)).nb (f x) ⊆ (typed g.table x \ d).image f from
    (card_le_card hsub).trans (card_image_le.trans hn)
  intro v hv
  obtain ⟨_,he,hv⟩ := R.core.restrict_mem.mp hv
  rw [hm.nb x hx] at he
  obtain ⟨j,hj,rfl⟩ := mem_image.mp he
  exact mem_image.mpr ⟨j,mem_sdiff.mpr ⟨hj,fun hj' =>
    (mem_sdiff.mp hv).2 (mem_image_of_mem f hj')⟩,rfl⟩

theorem testBlank_sound (hm : R.core.Models g.table f)
    (ha : ∀ (i : ℕ) (hi : i < g.edges.length), ∃ l,
      G.Arm (f g.edges[i].1) (f g.edges[i].2) l ∧ l.length = armLength m t i)
    (ht : m &&& t = 0) (hd : R.Region (d.image f)) (h : LargeBad R) (kc : G.Below)
    (hs : d ⊆ range g.table.length) (hb : b < 2^g.edges.length)
    (hc : (List.range g.edges.length).all (testBlank g d t b) = true) : m &&& b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit]
  by_cases hi : i < g.edges.length
  · have he := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
    simp only [testBlank,List.getElem?_eq_getElem hi,Option.getD_some,
      Bool.or_eq_true,Bool.not_eq_true'] at he
    obtain ⟨l,p,hl⟩ := ha i hi
    rcases he with ((hz|hz)|hz)|hz
    · rw [hz,Bool.and_false]
    · have ht' := congrArg (fun a => a.testBit i) ht
      rw [Nat.testBit_and,hz,Bool.and_true,Nat.zero_testBit] at ht'
      rw [ht',Bool.false_and]
    all_goals
      have he : l.length = 0 := by
        first
        | rw [testLeaf_sound hm hs hd h kc hz p]; rfl
        | rw [← List.length_reverse,testLeaf_sound hm hs hd h kc hz p.reverse]; rfl
      rw [he,armLength] at hl
      cases hm' : m.testBit i
      · exact Bool.false_and _
      · rw [hm'] at hl
        simp at hl
        omega
  · rw [Nat.testBit_lt_two_pow (hb.trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi))),Bool.and_false]

end OS
end Chroma
end

/- OSCircuit -/
section
namespace Chroma.OS

theorem roll_lt {n : ℕ} (hn : 0 < n) (i : ℕ) : roll n i < n := by
  unfold roll
  split <;> omega

theorem roll_prev {n i : ℕ} (hi : i < n) : ∃ j < n, roll n j = i := by
  by_cases h : i = 0
  · exact ⟨n-1,by omega,by rw [roll,ite_eq_right (by omega),h]⟩
  exact ⟨i-1,by omega,by rw [roll,ite_eq_left (by omega)]; omega⟩

theorem roll_induct {n i : ℕ} {P : ℕ → Prop} (hi : i < n) (hp : P i)
    (step : ∀ j < n, P j → P (roll n j)) : ∀ j < n, P j := by
  have fw {a : ℕ} (ha : P a) (b : ℕ) (hab : a ≤ b) (hb : b < n) : P b := by
    induction b,hab using Nat.le_induction with
    | base => exact ha
    | succ b _ ih =>
      rw [← show roll n b = b + 1 from ite_eq_left hb]
      exact step b (by omega) (ih (by omega))
  have h0 := step (n-1) (by omega) (fw hp _ (by omega) (by omega))
  rw [roll,ite_eq_right (by omega)] at h0
  exact fun j => fw h0 j (Nat.zero_le _)

end Chroma.OS

namespace Chroma.Frame
open Finset Chroma.OS

variable {V : Type} [DecidableEq V] {B : Frame V} {n : ℕ} {v : ℕ → V} {T : Finset V}

/-- A simple cycle in a frame.  Extra edges between its vertices are allowed. -/
structure Circuit (B : Frame V) (n : ℕ) (v : ℕ → V) : Prop where
  size : 3 ≤ n
  inj : Set.InjOn v (↑(range n) : Set ℕ)
  edge : ∀ i < n, v (roll n i) ∈ B.nb (v i)

namespace Circuit
variable (c : B.Circuit n v)
include c

omit [DecidableEq V] in
theorem pos : 0 < n := lt_of_lt_of_le (by decide) c.size

omit [DecidableEq V] in
theorem no_reverse {i j : ℕ} (hi : i < n) (hj : j < n)
    (he : v (roll n i) = v j) : v (roll n j) ≠ v i := by
  intro he'
  have h₁ := c.inj (mem_range.mpr (roll_lt c.pos i)) (mem_range.mpr hj) he
  have h₂ := c.inj (mem_range.mpr (roll_lt c.pos j)) (mem_range.mpr hi) he'
  have := c.size
  unfold roll at h₁ h₂
  split at h₁ <;> split at h₂ <;> omega

/-- A cycle never crosses a bridge. -/
theorem no_bridge {i : ℕ} (hi : i < n) (S : Finset V) :
    ¬ B.Bridge S (v i) (v (roll n i)) := by
  intro hb
  have hstep : ∀ j < n, v j ∉ S → v (roll n j) ∉ S := by
    intro j hj h₁ h₂
    obtain ⟨he,he'⟩ := hb.only h₂ h₁ (B.symm (c.edge j hj))
    exact c.no_reverse hj hi he he'.symm
  exact roll_induct (P := fun k => v k ∉ S) (roll_lt c.pos i)
    (mem_sdiff.mp hb.dst).2 hstep i hi hb.src

theorem one_block (hl : B.Linked 1) :
    ∃ T, B.Block T ∧ 1 < T.card ∧ ∀ i < n, v i ∈ T := by
  obtain ⟨T,⟨ht,h0⟩,_⟩ := B.unique_block (B.src (c.edge 0 c.pos))
  have hall : ∀ i < n, v i ∈ T := by
    apply roll_induct (P := fun i => v i ∈ T) c.pos h0
    intro i hi hx
    by_contra hy
    obtain ⟨S,hb⟩ := hl.bridge_of_exit ht hx (c.edge i hi) hy
    exact c.no_bridge hi S hb
  exact ⟨T,ht,one_lt_card_iff.mpr ⟨_,_,h0,hall _ (roll_lt c.pos 0),B.ne (c.edge 0 c.pos)⟩,hall⟩

theorem edge_cases (hall : ∀ i < n, v i ∈ T)
    (deg : ∀ x ∈ T, ((B.restrict T).nb x).card = 2)
    {x y : V} (hx : x ∈ (range n).image v) (hy : y ∈ (B.restrict T).nb x) :
    ∃ j < n, (x = v j ∧ y = v (roll n j)) ∨ (y = v j ∧ x = v (roll n j)) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hi' := mem_range.mp hi
  obtain ⟨j,hj,hji⟩ := roll_prev hi'
  have h₁ : v j ∈ (B.restrict T).nb (v i) := by
    have he := c.edge j hj
    rw [hji] at he
    exact B.restrict_mem.mpr ⟨hall i hi',B.symm he,hall j hj⟩
  have h₂ : v (roll n i) ∈ (B.restrict T).nb (v i) :=
    B.restrict_mem.mpr ⟨hall i hi',c.edge i hi',hall _ (roll_lt c.pos i)⟩
  have hn := c.no_reverse hj hi' (congrArg v hji)
  have he := eq_of_subset_of_card_le (insert_subset h₂ (singleton_subset_iff.mpr h₁))
    (by rw [deg _ (hall i hi'),card_pair hn])
  rw [← he,mem_insert,mem_singleton] at hy
  rcases hy with hy|hy
  · exact ⟨i,hi',.inl ⟨rfl,hy⟩⟩
  exact ⟨j,hj,.inr ⟨hy,congrArg v hji.symm⟩⟩

theorem covers (ht : B.Block T) (hall : ∀ i < n, v i ∈ T)
    (deg : ∀ x ∈ T, ((B.restrict T).nb x).card = 2) : (range n).image v = T := by
  have hs : (range n).image v ⊆ T := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact hall i (mem_range.mp hi)
  by_contra hne
  have hss : (range n).image v ⊂ (B.restrict T).verts := by
    rw [B.restrict_verts ht.2.1]
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hs,hne⟩
  obtain ⟨x,hx,y,hy,hn,_⟩ := ht.2.2.1.two_edges hss
    ⟨_,mem_image_of_mem v (mem_range.mpr c.pos)⟩
  obtain ⟨j,hj,⟨_,rfl⟩|⟨rfl,_⟩⟩ := c.edge_cases hall deg hx hy
  · exact hn (mem_image_of_mem v (mem_range.mpr (roll_lt c.pos j)))
  exact hn (mem_image_of_mem v (mem_range.mpr hj))

end Circuit
end Chroma.Frame
end

/- OSLeaf -/
section
namespace Chroma.OS
open Finset

variable {V : Type} [DecidableEq V] {H : Frame V}
  {A : Finset V} {x y : V} {l : List V} {n : ℕ}

/-- The recorded singleton positions really are singleton blocks. -/
def Realized (H : Frame V) (t : Tile) : Prop :=
  ∃ f, H.Models t.table f ∧ ∀ i ∈ t.single, H.Block {f i}

def PureBlocks (H : Frame V) : Prop :=
  H.NoAdjacentSingletons ∧
  ∀ T, H.Block T → 1 < T.card → (H.restrict T).joints = ∅

theorem PureBlocks.left (p : PureBlocks H) (h : H.Bridge A x y) : PureBlocks (H.restrict A) := by
  refine ⟨fun _ _ hx hy he => p.1 (h.block_of_left hx) (h.block_of_left hy)
    (H.restrict_sub _ _ he),fun T ht hc => ?_⟩
  rw [H.restrict_restrict (ht.2.1.trans inter_subset_right)]
  exact p.2 _ (h.block_of_left ht) hc

private theorem line_step (q : H.Line x y l) (hi : n < l.length) :
    H.nb ((y :: l).getD (n+1) x) = {(y :: l).getD n x,(y :: l).getD (n+2) x} := by
  induction l generalizing y n with
  | nil => contradiction
  | cons z r ih =>
    rw [Frame.Line] at q
    cases n with
    | zero =>
      cases r with
      | nil => exact q.2.1
      | cons => exact q.2.1
    | succ n => exact ih q.2.2.2 (Nat.lt_of_succ_lt_succ hi)

private theorem first_row (p : H.Circle (x :: y :: l)) :
    H.nb x = {y,(x :: y :: l).getD ((x :: y :: l).length-1) x} := by
  obtain ⟨u,v,t,e,_,_,_,hx⟩ := p
  obtain ⟨rfl,e₁⟩ := List.cons.inj e
  obtain ⟨rfl,rfl⟩ := List.cons.inj e₁
  have ht : (x :: y :: l).length - 1 < (x :: y :: l).length := by simp
  rw [hx,List.getD_eq_getElem _ _ ht,List.getLast_eq_getElem]
  rfl

theorem cycle_model (p : H.Circle l) (he : l.toFinset = H.verts) :
    H.Has (cycleTile l.length).table := by
  obtain ⟨x,y,t,rfl,hne,nd,q,hx⟩ := p
  let L := x :: y :: t
  let f := fun i => L.getD i x
  have hn : (cycleTile L.length).table.length = L.length := by simp [cycleTile]
  have hi : Set.InjOn f (↑(range L.length) : Set ℕ) := by
    intro i a j b e
    replace a := mem_range.mp a
    replace b := mem_range.mp b
    unfold f at e
    rw [List.getD_eq_getElem _ _ a,List.getD_eq_getElem _ _ b] at e
    exact congrArg Fin.val (List.nodup_iff_injective_get.mp nd (a₁ := ⟨i,a⟩) (a₂ := ⟨j,b⟩) e)
  change H.Has (cycleTile L.length).table
  refine ⟨f,?_,by rwa [hn],?_⟩
  · rw [hn,← he]
    symm
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i,h,rfl⟩ := mem_image.mp hz
      unfold f
      rw [List.getD_eq_getElem _ _ (mem_range.mp h)]
      exact List.mem_toFinset.mpr (List.getElem_mem _)
    · rw [card_image_of_injOn hi,card_range,List.toFinset_card_of_nodup nd]
  · intro i e
    rw [hn] at e
    have elem (j : ℕ) (hj : j < L.length) :
        typed (cycleTile L.length).table j =
          (if j = 0 then [1,L.length-1] else [j-1, if j+1 < L.length then j+1 else 0]).toFinset := by
      unfold typed
      rw [List.getElem?_eq_getElem (by rwa [hn])]
      simp only [cycleTile,Option.getD_some,List.getElem_map,List.getElem_range]
    rw [elem i e]
    cases i with
    | zero =>
      rw [ite_eq_left rfl,List.toFinset_cons,List.toFinset_cons,List.toFinset_nil,
        insert_empty_eq,image_insert,image_singleton]
      exact first_row (x := x) (y := y) (l := t) ⟨x,y,t,rfl,hne,nd,q,hx⟩
    | succ i =>
      rw [ite_eq_right (Nat.succ_ne_zero _),List.toFinset_cons,List.toFinset_cons,
        List.toFinset_nil,insert_empty_eq,image_insert,image_singleton,Nat.add_sub_cancel]
      have step := line_step q (Nat.lt_of_succ_lt_succ e)
      change H.nb (f (i+1)) = {f i,f (i+2)} at step
      rw [step]
      split
      · rfl
      next h =>
        have hf : f (i+2) = f 0 := by
          unfold f
          rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
          rfl
        rw [hf]

theorem leaf (p : PureBlocks H) (hl : H.Linked 2) (hn : H.verts.Nonempty)
    (hu : H.holes ≤ 6) : ∃ t ∈ tiles H.holes, Realized H t := by
  have hb := hl.whole_block hn
  by_cases h : 1 < H.verts.card
  · have hd := p.2 _ hb h
    rw [H.restrict_self] at hd
    have h3 := hl.three_of_two h
    obtain ⟨l,q,hq⟩ := Frame.circle_of_no_joints hl h3 hd
    have hn := List.toFinset_card_of_nodup q.nodup
    rw [hq] at hn
    have he : H.holes = l.length := by
      rw [← hn]
      have := hl.card_eq_holes_add_joints h3
      rwa [hd,card_empty,add_zero,eq_comm] at this
    rw [he] at hu ⊢
    obtain ⟨f,hf⟩ := cycle_model q hq
    exact ⟨_,cycle_mem (h3.trans_eq hn) hu,f,hf,by simp [cycleTile]⟩
  · have := card_pos.mpr hn
    obtain ⟨x,e⟩ := card_eq_one.mp (show H.verts.card = 1 by omega)
    have he : H.nb x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact H.ne hy (mem_singleton.mp (e ▸ H.sub hy : y ∈ ({x} : Finset V))).symm
    have eq : H.holes = 3 := by rw [Frame.holes,e,sum_singleton,he,card_empty]
    rw [eq]
    refine ⟨_,one_mem,fun _ => x,⟨?_,?_,?_⟩,fun _ _ => ?_⟩
    · change H.verts = (range 1).image (fun _ => x)
      rw [e,range_one,image_singleton]
    · intro i hi j hj _
      have : i < 1 := mem_range.mp hi
      have : j < 1 := mem_range.mp hj
      omega
    · intro i hi
      change i < 1 at hi
      obtain rfl : i = 0 := by omega
      rw [he,show typed oneTile.table 0 = ∅ by decide,image_empty]
    · rwa [e] at hb

end Chroma.OS
end

/- OSJoin -/
section
namespace Chroma.OS
open Finset

variable {V : Type} {f g : ℕ → V} {i j n m : ℕ} {s t : Table}

def link (n : ℕ) (f g : ℕ → V) (k : ℕ) := if k < n then f k else g (k - n)

theorem link_left (hi : i < n) : link n f g i = f i := ite_eq_left hi

theorem link_right (n i : ℕ) (f g : ℕ → V) : link n f g (n+i) = g i := by
  rw [link,ite_eq_right (by omega),Nat.add_sub_cancel_left]

def perm (n : ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ i < n, a i < n ∧ ∀ j < i, a j ≠ a i

instance (n : ℕ) (a : ℕ → ℕ) : Decidable (perm n a) := by unfold perm; infer_instance

def at4 (a i : ℕ) := (a >>> (4*i)) % 16

variable [DecidableEq V] {H : Frame V} {X : Finset V}

structure Listing (H : Frame V) (n : ℕ) (f : ℕ → V) : Prop where
  verts : H.verts = (range n).image f
  inj : Set.InjOn f (↑(range n) : Set ℕ)

theorem Listing.card (h : Listing H n f) : H.verts.card = n := by
  rw [h.verts,card_image_of_injOn h.inj,card_range]

theorem Listing.reindex (h : Listing H n f) {a : ℕ → ℕ} (ha : perm n a) :
    Listing H n (f ∘ a) := by
  have hi : Set.InjOn a (↑(range n) : Set ℕ) := by
    intro i e j e' eq
    rcases lt_trichotomy i j with lt|hj|gt
    · exact ((ha j (mem_range.mp e')).2 _ lt).elim eq
    · exact hj
    · exact ((ha i (mem_range.mp e)).2 _ gt).elim eq.symm
  have he : (range n).image a = range n := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (ha k (mem_range.mp hk)).1
    · rw [card_image_of_injOn hi]
  have hv : H.verts = (range n).image (f ∘ a) := by rw [h.verts,← image_image,he]
  exact ⟨hv,card_image_iff.mp (by rw [← hv,h.card,card_range])⟩

theorem link_list (hs : X ⊆ H.verts) (ha : (H.restrict X).Models s f)
    (hb : (H.restrict (H.verts \ X)).Models t g) :
    Listing H (s.length + t.length) (link s.length f g) := by
  have xa := ha.verts
  have xb := hb.verts
  rw [H.restrict_verts hs] at xa
  rw [H.restrict_verts sdiff_subset] at xb
  have h1 : X.card = s.length := by rw [xa,card_image_of_injOn ha.inj,card_range]
  have h2 : (H.verts \ X).card = t.length := by rw [xb,card_image_of_injOn hb.inj,card_range]
  have hc : H.verts.card = s.length + t.length := by
    have := card_sdiff_add_card_eq_card hs
    omega
  have hv : H.verts = (range (s.length + t.length)).image (link s.length f g) := by
    ext z
    constructor
    · intro hz
      by_cases h : z ∈ X
      · rw [xa] at h
        obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        replace hi := mem_range.mp hi
        exact mem_image.mpr ⟨i,mem_range.mpr (by omega),link_left hi⟩
      · have he : z ∈ H.verts \ X := mem_sdiff.mpr ⟨hz,h⟩
        rw [xb] at he
        obtain ⟨j,hj,rfl⟩ := mem_image.mp he
        replace hj := mem_range.mp hj
        exact mem_image.mpr ⟨s.length+j,mem_range.mpr (by omega),link_right ..⟩
    · intro hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      replace hi := mem_range.mp hi
      unfold link
      split
      next h =>
        apply hs
        rw [xa]
        exact mem_image_of_mem _ (mem_range.mpr h)
      next h =>
        apply sdiff_subset (t := X)
        rw [xb]
        exact mem_image_of_mem _ (mem_range.mpr (by omega))
  exact ⟨hv,card_image_iff.mp (by rw [← hv,hc,card_range])⟩

theorem link_image_left (hs : WellFormed s) (hi : i < s.length) :
    (typed s i).image (link s.length f g) = (typed s i).image f :=
  image_congr (fun _ hx => link_left (mem_range.mp (hs _ hi hx)))

theorem link_image_right (s t : Table) (f g : ℕ → V) (j : ℕ) :
    ((typed t j).image (s.length+·)).image (link s.length f g) = (typed t j).image g := by
  rw [image_image]
  exact image_congr (fun _ _ => link_right ..)

end Chroma.OS
end

/- LawDef -/
section
namespace Chroma.Law
open Finset OS

abbrev Ink := ZMod 3

structure Net (X J : Type) [DecidableEq X] [DecidableEq J] where
  pts : Finset X
  rows : Finset J
  line : J → Finset X
  isM : J → Bool
  weight : J → X → Ink
  bias : J → Ink
  inside : ∀ j ∈ rows, line j ⊆ pts
  small : ∀ j ∈ rows, 1 ≤ (line j).card ∧ (line j).card ≤ 3
  full : ∀ x ∈ pts, (rows.filter fun j => x ∈ line j).card = 3
  oneM : ∀ x ∈ pts, ∀ j ∈ rows, x ∈ line j → isM j = true →
    ∀ k ∈ rows, x ∈ line k → isM k = true → j = k
  double : ∀ j ∈ rows, isM j = true → (line j).card = 2
  unit : ∀ j ∈ rows, ∀ x ∈ line j, weight j x ≠ 0
  sign : ∀ j ∈ rows, ∀ x ∈ line j, ∀ y ∈ line j, x ≠ y →
    weight j y = if isM j then -weight j x else weight j x

namespace Net
variable {X J : Type} [DecidableEq X] [DecidableEq J] (A : Net X J)

def touch (x : X) := A.rows.filter fun j => x ∈ A.line j

def value (c : X → Ink) (j : J) : Ink :=
  A.bias j + ∑ x ∈ A.line j, A.weight j x * c x

def Good (c : X → Ink) (S : Finset X) : Prop :=
  ∀ j ∈ A.rows, A.line j ⊆ S → A.value c j ≠ 0

def Solves : Prop := ∃ c : X → Ink, A.Good c A.pts

def Next (x y : X) : Prop := ∃ j ∈ A.rows, x ∈ A.line j ∧ y ∈ A.line j

def Linked (T : Finset X) : Prop :=
  ∀ S ⊂ T, S.Nonempty → ∃ x ∈ S, ∃ y ∈ T \ S, A.Next x y

def Adj (m : Bool) (x y : X) : Prop :=
  ∃ j ∈ A.rows, A.isM j = m ∧ x ∈ A.line j ∧ y ∈ A.line j

def NoBox : Prop :=
  ∀ x y z w : X, [x,y,z,w].Nodup → A.Adj true x y → A.Adj false y z →
    A.Adj true z w → A.Adj false w x → False

def EvenList (r : ℕ → J) (n : ℕ) : Prop :=
  ((range n).filter (fun i => A.isM (r i))).card % 2 = 0

structure Belt (n : ℕ) (v : ℕ → X) (r : ℕ → J) : Prop where
  size : 2 ≤ n
  xinj : Set.InjOn v (↑(range n) : Set ℕ)
  rinj : Set.InjOn r (↑(range n) : Set ℕ)
  mem : ∀ i < n, r i ∈ A.rows
  left : ∀ i < n, v i ∈ A.line (r i)
  right : ∀ i < n, v (roll n i) ∈ A.line (r i)
  parity : A.EvenList r n

def Contains (n : ℕ) : Prop := ∃ v r, A.Belt n v r

def Shortest (n : ℕ) : Prop := ∀ m < n, ¬ A.Contains m

def PairAt (T : Finset X) (j : J) (x y : X) : Prop :=
  j ∈ A.rows ∧ x ≠ y ∧ A.line j ∩ T = {x,y}

def Alone (T : Finset X) (j : J) (x : X) : Prop :=
  j ∈ A.rows ∧ A.line j ∩ T = {x}

def Free (T : Finset X) (x : X) : Prop := ∀ j, ¬ A.Alone T j x

def Smooth (n : ℕ) (v : ℕ → X) (r : ℕ → J) : Prop :=
  (∀ i < n, A.PairAt ((range n).image v) (r i) (v i) (v (roll n i))) ∧
    ∀ i < n, ∃ j, A.Alone ((range n).image v) j (v i)

def Break (T : Finset X) : Prop :=
  ∃ x ∈ T, ∃ y ∈ T, A.Free T x ∧ ∃ j, A.PairAt T j x y ∧
    ((∃ k, A.Alone T k y) ∨ (∃ k, A.PairAt T k x y ∧ A.isM j ≠ A.isM k))

end Net
end Chroma.Law
end

/- LawOrbit -/
section
namespace Chroma.Law.Net
open Finset OS
variable {X J : Type} [DecidableEq X] [DecidableEq J] (A : Net X J)

def Step : X ⊕ J → X ⊕ J → Prop
  | .inl x, .inr j | .inr j, .inl x => j ∈ A.rows ∧ x ∈ A.line j
  | _, _ => False

def cost : X ⊕ J → X ⊕ J → ℕ
  | .inl x, .inr j | .inr j, .inl x =>
    if A.isM j = true ∧ A.weight j x = 1 then 1 else 0
  | _, _ => 0

structure Orbit (n : ℕ) (z : ℕ → X ⊕ J) : Prop where
  size : 4 ≤ n
  inj : Set.InjOn z (↑(range n) : Set ℕ)
  edge : ∀ i < n, A.Step (z i) (z (roll n i))
  parity : (∑ i ∈ range n, A.cost (z i) (z (roll n i))) % 2 = 0

def alternate (v : ℕ → X) (r : ℕ → J) (i : ℕ) : X ⊕ J :=
  if i % 2 = 0 then .inl (v (i/2)) else .inr (r (i/2))

theorem step_symm {a b : X ⊕ J} (h : A.Step a b) : A.Step b a := by
  cases a <;> cases b <;> exact h

theorem cost_symm (a b : X ⊕ J) : A.cost a b = A.cost b a := by
  cases a <;> cases b <;> rfl

end Chroma.Law.Net
end

/- ThinRows -/
section
namespace Chroma.Board.ArmTable
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {P : Board} {R : G.Routes}

/-- A list of chart coordinates whose full rows agree with a table enumerates
the frame if its length is correct and the frame is linked. -/
theorem has_of_rows (hl : G.Linked 2) (ho : P.Occurs R) {s : Table} {a : List Pos}
    (hw : 0 < s.length ∧ WellFormed s ∧ G.verts.card = s.length ∧
      ∀ i < s.length, active P (a[i]?.getD (0,0)) ∧
        row P (a[i]?.getD (0,0)) = (typed s i).image (fun j => a[j]?.getD (0,0))) :
    G.Has s := by
  obtain ⟨v,p,ch⟩ := ho
  let u := fun i : ℕ => a[i]?.getD (0,0)
  let f := readAt R v p ∘ u
  have hnb (i : ℕ) (hi : i < s.length) : G.nb (f i) = (typed s i).image f := by
    change G.nb (readAt R v p (u i)) = _
    rw [(read_ok ch (hw.2.2.2 i hi).1).2,(hw.2.2.2 i hi).2,image_image]
  let S := (range s.length).image f
  have hS : S ⊆ G.verts := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact (read_ok ch (hw.2.2.2 i (mem_range.mp hi)).1).1
  have hz : G.cross S = 0 := by
    apply sum_eq_zero
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have hu := mem_range.mp hi
    rw [hnb _ hu,sdiff_eq_empty_iff_subset.mpr (image_mono f (hw.2.1 i hu)),card_empty]
  have hv : G.verts = (range s.length).image f := by
    apply Subset.antisymm _ hS
    by_contra he
    have := hl S ⟨hS,he⟩ ⟨f 0,mem_image_of_mem f (mem_range.mpr hw.1)⟩
    omega
  exact ⟨f,hv,card_image_iff.mp (by rw [← hv,hw.2.2.1,card_range]),hnb⟩

end Chroma.Board.ArmTable
end

/- LawBow -/
section
namespace Chroma.Law.Net
open Finset
variable {X J : Type} [DecidableEq X] [DecidableEq J] (A : Net X J)

def MinOrbit (n : ℕ) : Prop :=
  ∀ m < n, ∀ w, ¬ A.Orbit m w

def bowLen {α : Type} : Option α → ℕ
  | none => 1
  | some _ => 2

def bowCost (a b : X ⊕ J) : Option (X ⊕ J) → ℕ
  | none => A.cost a b
  | some c => A.cost a c + A.cost c b

def ShortGap (n a b : ℕ) : Prop :=
  a+2 = b ∨ b+2 = a ∨ a+2 = n+b ∨ b+2 = n+a

structure Bow (n : ℕ) (z : ℕ → X ⊕ J) (a b : ℕ) (q : Option (X ⊕ J)) : Prop where
  left : a < n
  right : b < n
  apart : (a+2 ≤ b ∧ b+2 ≤ n+a) ∨ (b+2 ≤ a ∧ a+2 ≤ n+b)
  walk : match q with
    | none => A.Step (z a) (z b)
    | some c => A.Step (z a) c ∧ A.Step c (z b) ∧ ∀ i < n, z i ≠ c

variable {A} {n a b : ℕ} {z : ℕ → X ⊕ J} {q : Option (X ⊕ J)}

theorem Bow.swap (h : A.Bow n z a b q) : A.Bow n z b a q := by
  refine ⟨h.right,h.left,h.apart.symm,?_⟩
  have hw := h.walk
  cases q with
  | none => exact A.step_symm hw
  | some c => exact ⟨A.step_symm hw.2.1,A.step_symm hw.1,hw.2.2⟩

end Chroma.Law.Net
end

/- LawGap -/
section
namespace Chroma.Law.Net
open OS
variable {X J : Type} [DecidableEq X] [DecidableEq J] {A : Net X J}
  {n a b : ℕ} {z : ℕ → X ⊕ J} {q : Option (X ⊕ J)}

theorem Step.noTriangle {x y w : X ⊕ J} (h : A.Step x y) (g : A.Step y w) :
    ¬ A.Step x w := by
  cases x <;> cases y <;> cases w <;> simp [Step] at *

theorem Orbit.noDiag (ho : A.Orbit n z) (ha : a < n) :
    ¬ A.Step (z a) (z (roll n (roll n a))) :=
  (ho.edge a ha).noTriangle (ho.edge _ (roll_lt (by omega) a))

theorem Bow.apart_plus (h : A.Bow n z a b q) (ho : A.Orbit n z) (hab : a < b) :
    4 ≤ b - a + bowLen q ∧ 4 ≤ n - b + a + bowLen q := by
  have ha := h.left
  have hb := h.right
  have hd := h.apart
  have he := h.walk
  cases q with
  | some x => rw [bowLen]; omega
  | none =>
    have h₁ : a + 2 ≠ b := by
      intro h₂
      apply ho.noDiag ha
      rw [show roll n (roll n a) = b by
        simp only [roll]; split_ifs <;> omega]
      exact he
    have h₂ : b + 2 ≠ n + a := by
      intro h₃
      apply ho.noDiag hb
      rw [show roll n (roll n b) = a by
        simp only [roll]; split_ifs <;> omega]
      exact A.step_symm he
    rw [bowLen]
    omega

end Chroma.Law.Net
end

/- LawWay -/
section
namespace Chroma.Law.Net
open Finset OS
variable {X J : Type} [DecidableEq X] [DecidableEq J] {A : Net X J}
  {n a b c d l k : ℕ} {z : ℕ → X ⊕ J} {q r : Option (X ⊕ J)} {P Q : ℕ → Prop}

def toll (A : Net X J) (n : ℕ) (z : ℕ → X ⊕ J) (i : ℕ) : ℕ :=
  ∑ j ∈ range i, A.cost (z j) (z (roll n j))

theorem Orbit.toll_roll (ho : A.Orbit n z) (ha : a < n) :
    (A.toll n z a + A.toll n z (roll n a) + A.cost (z a) (z (roll n a))) % 2 = 0 := by
  have h : A.toll n z (a+1) = A.toll n z a + A.cost (z a) (z (roll n a)) :=
    sum_range_succ _ _
  by_cases hu : a+1 < n
  · rw [show roll n a = a+1 from ite_eq_left hu] at h ⊢
    omega
  have ht : A.toll n z (a+1) % 2 = 0 := by
    rw [show a+1 = n by omega]
    exact ho.parity
  have hz : A.toll n z (roll n a) = 0 := by
    rw [show roll n a = 0 from ite_eq_right hu]
    simp [toll]
  omega

/-- A directed arc of the orbit. Both endpoint indices belong to the allowed support. -/
def Way (A : Net X J) (n : ℕ) (z : ℕ → X ⊕ J) (a b l : ℕ) (P : ℕ → Prop) : Prop :=
  0 < l ∧ ∃ f : ℕ → ℕ, f 0 = a ∧ f l = b ∧
    (∀ i ≤ l, f i < n ∧ P (f i)) ∧
    (∀ i ≤ l, ∀ j ≤ l, f i = f j → i = j) ∧
    ∀ i < l, A.Step (z (f i)) (z (f (i+1))) ∧
      (A.toll n z (f i) + A.toll n z (f (i+1)) +
        A.cost (z (f i)) (z (f (i+1)))) % 2 = 0

theorem Orbit.way_of_index (ho : A.Orbit n z) (hl : 0 < l) (f : ℕ → ℕ)
    (hf : f 0 = a) (hg : f l = b) (hs : ∀ i ≤ l, f i < n ∧ P (f i))
    (hi : ∀ i ≤ l, ∀ j ≤ l, f i = f j → i = j)
    (he : ∀ i < l, f (i+1) = roll n (f i)) : A.Way n z a b l P := by
  refine ⟨hl, f, hf, hg, hs, hi, ?_⟩
  intro i h
  rw [he _ h]
  exact ⟨ho.edge _ (hs i h.le).1, ho.toll_roll (hs i h.le).1⟩

theorem Orbit.way (ho : A.Orbit n z) (hab : a < b) (hb : b < n) :
    A.Way n z a b (b-a) (fun i => a ≤ i ∧ i ≤ b) := by
  refine ho.way_of_index (by omega) (fun i => a+i) rfl (by omega) ?_ ?_ ?_
  · intro i hi
    omega
  · intro i hi j hj h
    omega
  · intro i hi
    show a+(i+1) = roll n (a+i)
    unfold roll
    split <;> omega

theorem Orbit.wrap (ho : A.Orbit n z) (hab : a < b) (hb : b < n) :
    A.Way n z b a (n-b+a) (fun i => b ≤ i ∨ i ≤ a) := by
  let f (i : ℕ) := if b+i < n then b+i else b+i-n
  refine ho.way_of_index (by omega) f ?_ ?_ ?_ ?_ ?_
  · simp [f,hb]
  · unfold f
    split <;> omega
  · intro i hi
    dsimp [f]
    split <;> omega
  · intro i hi j hj h
    dsimp [f] at h
    split_ifs at h <;> omega
  · intro i hi
    dsimp [f,roll]
    split_ifs <;> omega

theorem Way.rev (h : A.Way n z a b l P) : A.Way n z b a l P := by
  obtain ⟨hl,f,hf,hg,hs,hi,he⟩ := h
  refine ⟨hl, fun i => f (l-i), hg, by simpa using hf, ?_, ?_, ?_⟩
  · exact fun i _ => hs _ (Nat.sub_le _ _)
  · intro i h₁ j h₂ h
    have hh := hi _ (Nat.sub_le l i) _ (Nat.sub_le l j) h
    omega
  · intro i h
    obtain ⟨he₁,he₂⟩ := he (l-(i+1)) (by omega)
    rw [show l-(i+1)+1 = l-i by omega] at he₁ he₂
    refine ⟨A.step_symm he₁, ?_⟩
    rw [A.cost_symm, Nat.add_comm (A.toll n z _)]
    exact he₂

end Chroma.Law.Net
end

/- LawRing -/
section
namespace Chroma.Law.Net
open Finset OS

variable {X J : Type} [DecidableEq X] [DecidableEq J] {A : Net X J}
  {n : ℕ} {v : ℕ → X} {r : ℕ → J} {z : ℕ → X ⊕ J}

private theorem ringRollE {i : ℕ} (hi : i < n) :
    roll (2*n) (2*i) = 2*i + 1 :=
  ite_eq_left (by omega)

private theorem ringRollO (n i : ℕ) :
    roll (2*n) (2*i+1) = 2 * roll n i := by
  unfold roll
  split <;> split <;> omega

private theorem ringPairSum (f : ℕ → ℕ) (m : ℕ) :
    ∑ i ∈ range (2*m), f i = ∑ i ∈ range m, (f (2*i) + f (2*i+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih, add_assoc]

private theorem ringCostPair {x y : X} {j : J} (hj : j ∈ A.rows)
    (hx : x ∈ A.line j) (hy : y ∈ A.line j) (hne : x ≠ y) :
    A.cost (.inl x) (.inr j) + A.cost (.inr j) (.inl y) =
      if A.isM j = true then 1 else 0 := by
  by_cases hm : A.isM j = true
  · have hsign := A.sign j hj x hx y hy hne
    rw [ite_eq_left hm] at hsign
    have unit : ∀ a : Ink, a ≠ 0 →
        (if a = 1 then 1 else 0) + (if -a = 1 then 1 else 0) = (1:ℕ) := by decide
    simpa only [cost,hm,true_and,ite_true,hsign] using unit _ (A.unit j hj x hx)
  simp [cost,hm]

private theorem ringCost (hn : 2 ≤ n)
    (hv : ∀ i < n, z (2*i) = .inl (v i))
    (hr : ∀ i < n, z (2*i+1) = .inr (r i))
    (hinj : Set.InjOn v (↑(range n) : Set ℕ))
    (hmem : ∀ i < n, r i ∈ A.rows)
    (hl : ∀ i < n, v i ∈ A.line (r i))
    (hd : ∀ i < n, v (roll n i) ∈ A.line (r i)) :
    (∑ i ∈ range (2*n), A.cost (z i) (z (roll (2*n) i))) =
      ((range n).filter fun i => A.isM (r i)).card := by
  rw [ringPairSum, Finset.card_filter]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  have hp := roll_lt (show 0 < n by omega) i
  rw [ringRollE h,ringRollO,hv i h,hr i h,hv _ hp]
  apply ringCostPair (hmem i h) (hl i h) (hd i h)
  intro he
  have hh := hinj hi (mem_range.mpr hp) he
  unfold roll at hh
  split at hh <;> omega

theorem Belt.orbit (h : A.Belt n v r) : A.Orbit (2*n) (alternate v r) := by
  have hv : ∀ i, alternate v r (2*i) = .inl (v i) := by
    intro i
    rw [alternate, ite_eq_left (by omega), show 2*i/2 = i by omega]
  have hr : ∀ i, alternate v r (2*i+1) = .inr (r i) := by
    intro i
    rw [alternate, ite_eq_right (by omega), show (2*i+1)/2 = i by omega]
  refine ⟨by have := h.size; omega, ?_, ?_, ?_⟩
  · intro i hi j hj he
    have ei := mem_range.mp hi
    have ej := mem_range.mp hj
    unfold alternate at he
    split at he <;> split at he
    · have := h.xinj (mem_range.mpr (show i/2 < n by omega))
        (mem_range.mpr (show j/2 < n by omega)) (Sum.inl.inj he)
      omega
    · contradiction
    · contradiction
    · have := h.rinj (mem_range.mpr (show i/2 < n by omega))
        (mem_range.mpr (show j/2 < n by omega)) (Sum.inr.inj he)
      omega
  · intro k hk
    obtain ⟨i,hi,rfl|rfl⟩ : ∃ i < n, k = 2*i ∨ k = 2*i+1 := ⟨k/2,by omega,by omega⟩
    · rw [ringRollE hi,hv,hr]
      exact ⟨h.mem i hi,h.left i hi⟩
    rw [ringRollO,hr,hv]
    exact ⟨h.mem i hi,h.right i hi⟩
  rw [ringCost h.size (fun i _ => hv i) (fun i _ => hr i) h.xinj h.mem h.left h.right]
  exact h.parity

private theorem ringRollInj {i j : ℕ} (hi : i < n) (hj : j < n)
    (he : roll n i = roll n j) : i = j := by
  unfold roll at he
  split at he <;> split at he <;> omega

theorem Orbit.shift (h : A.Orbit n z) : A.Orbit n (fun i => z (roll n i)) := by
  have hp := roll_lt (show 0 < n by have := h.size; omega)
  refine ⟨h.size, ?_, fun i _ => h.edge _ (hp i), ?_⟩
  · intro i hi j hj he
    exact ringRollInj (mem_range.mp hi) (mem_range.mp hj)
      (h.inj (mem_range.mpr (hp i)) (mem_range.mpr (hp j)) he)
  have hsum : (∑ i ∈ range n, A.cost (z (roll n i)) (z (roll n (roll n i)))) =
      ∑ i ∈ range n, A.cost (z i) (z (roll n i)) := by
    apply sum_bij (fun i _ => roll n i)
    · exact fun i _ => mem_range.mpr (hp i)
    · exact fun _ hi _ hj => ringRollInj (mem_range.mp hi) (mem_range.mp hj)
    · intro i hi
      obtain ⟨j,hj,he⟩ := roll_prev (mem_range.mp hi)
      exact ⟨j,mem_range.mpr hj,he⟩
    exact fun _ _ => rfl
  rw [hsum]
  exact h.parity

private def ringSide : X ⊕ J → ℕ
  | .inl _ => 0
  | .inr _ => 1

private theorem ringSwitch {a b : X ⊕ J} (h : A.Step a b) :
    ringSide a + ringSide b = 1 := by
  cases a <;> cases b <;> first | rfl | exact False.elim h

private theorem orbitLeft (h : A.Orbit n z) (h0 : ringSide (z 0) = 0) :
    ∃ m, n = 2*m ∧ A.Contains m := by
  have hs := h.size
  have side : ∀ i < n, ringSide (z i) = i % 2 := by
    intro i hi
    induction i with
    | zero => exact h0
    | succ i ih =>
      have he := ringSwitch (h.edge i (by omega))
      rw [roll,ite_eq_left hi,ih (by omega)] at he
      omega
  obtain ⟨m,rfl⟩ : ∃ m, n = 2*m := by
    have he := ringSwitch (h.edge (n-1) (by omega))
    rw [roll,ite_eq_right (by omega),h0,side _ (by omega)] at he
    exact ⟨n/2,by omega⟩
  have hm : 2 ≤ m := by omega
  have pair : ∀ i < m, ∃ x j, z (2*i) = .inl x ∧ z (2*i+1) = .inr j := by
    intro i hi
    have hl := side (2*i) (by omega)
    have hr := side (2*i+1) (by omega)
    cases he : z (2*i) with
    | inr _ => rw [he,ringSide] at hl; omega
    | inl x =>
      cases hf : z (2*i+1) with
      | inl _ => rw [hf,ringSide] at hr; omega
      | inr j => exact ⟨x,j,rfl,rfl⟩
  choose v r hp using fun i => pair (i % m) (Nat.mod_lt _ (by omega))
  have hv : ∀ i < m, z (2*i) = .inl (v i) := by
    intro i hi
    simpa only [Nat.mod_eq_of_lt hi] using (hp i).1
  have hr : ∀ i < m, z (2*i+1) = .inr (r i) := by
    intro i hi
    simpa only [Nat.mod_eq_of_lt hi] using (hp i).2
  have hx : Set.InjOn v (↑(range m) : Set ℕ) := by
    intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have := h.inj (mem_range.mpr (show 2*i < 2*m by omega))
      (mem_range.mpr (show 2*j < 2*m by omega)) (by rw [hv i hi',hv j hj',he])
    omega
  have hj : Set.InjOn r (↑(range m) : Set ℕ) := by
    intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have := h.inj (mem_range.mpr (show 2*i+1 < 2*m by omega))
      (mem_range.mpr (show 2*j+1 < 2*m by omega)) (by rw [hr i hi',hr j hj',he])
    omega
  have hl : ∀ i < m, r i ∈ A.rows ∧ v i ∈ A.line (r i) := by
    intro i hi
    have he := h.edge (2*i) (by omega)
    rw [ringRollE hi,hv i hi,hr i hi] at he
    exact he
  have hd : ∀ i < m, v (roll m i) ∈ A.line (r i) := by
    intro i hi
    have he := h.edge (2*i+1) (by omega)
    rw [ringRollO,hr i hi,hv _ (roll_lt (by omega) i)] at he
    exact he.2
  have hmem := fun i hi => (hl i hi).1
  have hleft := fun i hi => (hl i hi).2
  refine ⟨m,rfl,v,r,hm,hx,hj,hmem,hleft,hd,?_⟩
  have hp' := h.parity
  rw [ringCost hm hv hr hx hmem hleft hd] at hp'
  exact hp'

theorem Orbit.contains (h : A.Orbit n z) : ∃ m, n = 2*m ∧ A.Contains m := by
  have he := ringSwitch (h.edge 0 (by have := h.size; omega))
  by_cases h0 : ringSide (z 0) = 0
  · exact orbitLeft h h0
  exact orbitLeft h.shift (by omega)

end Chroma.Law.Net
end

/- LawShot -/
section
namespace Chroma.Law.Net
open Finset OS
variable {X J : Type} [DecidableEq X] [DecidableEq J] {A : Net X J}
  {n a b c d l k : ℕ} {z : ℕ → X ⊕ J} {q r : Option (X ⊕ J)} {P Q : ℕ → Prop}
variable {x y w : X ⊕ J} {u v : ℕ} {R S : X ⊕ J → Prop}

/-- The last vertex is omitted from the support. Such pieces join without sharing vertices. -/
def Shot (A : Net X J) (x y : X ⊕ J) (l u : ℕ) (R : X ⊕ J → Prop) : Prop :=
  ∃ f : ℕ → X ⊕ J, f 0 = x ∧ f l = y ∧
    (∀ i < l, R (f i)) ∧
    (∀ i < l, ∀ j < l, f i = f j → i = j) ∧
    (∀ i < l, A.Step (f i) (f (i+1))) ∧
    (∑ i ∈ range l, A.cost (f i) (f (i+1))) % 2 = u % 2

theorem Shot.thenShot (h : A.Shot x y l u R) (g : A.Shot y w k v S)
    (hsep : ∀ t, R t → S t → False) :
    A.Shot x w (l+k) (u+v) (fun t => R t ∨ S t) := by
  obtain ⟨f,hf₀,hf₁,hs,hi,he,hc⟩ := h
  obtain ⟨p,hp₀,hp₁,gs,gi,ge,gc⟩ := g
  let r (i : ℕ) := if i < l then f i else p (i-l)
  have hleft (i : ℕ) (h : i ≤ l) : r i = f i := by
    rcases h.eq_or_lt with rfl | heq
    · simp [r,hp₀,hf₁]
    · simp [r,heq]
  have hright (i : ℕ) : r (l+i) = p i := by simp [r]
  have hrest (i : ℕ) (h : l ≤ i) : r i = p (i-l) := by
    simp [r, Nat.not_lt_of_ge h]
  refine ⟨r, (hleft _ (Nat.zero_le _)).trans hf₀, (hright k).trans hp₁, ?_, ?_, ?_, ?_⟩
  · intro i h
    by_cases h₁ : i < l
    · rw [hleft _ h₁.le]
      exact .inl (hs _ h₁)
    rw [hrest _ (by omega)]
    exact .inr (gs _ (by omega))
  · intro i h₁ j h₂ h
    by_cases h₃ : i < l <;> by_cases h₄ : j < l
    · rw [hleft _ h₃.le,hleft _ h₄.le] at h
      exact hi i h₃ j h₄ h
    · rw [hleft _ h₃.le,hrest _ (by omega)] at h
      exact (hsep _ (hs i h₃) (h.symm ▸ gs (j-l) (by omega))).elim
    · rw [hrest _ (by omega),hleft _ h₄.le] at h
      exact (hsep _ (hs j h₄) (h ▸ gs (i-l) (by omega))).elim
    · rw [hrest _ (by omega),hrest _ (by omega)] at h
      have hm := gi (i-l) (by omega) (j-l) (by omega) h
      omega
  · intro i h
    by_cases h₁ : i < l
    · rw [hleft _ h₁.le,hleft _ h₁]
      exact he i h₁
    rw [hrest _ (by omega),hrest _ (by omega),show i+1-l = i-l+1 by omega]
    exact ge _ (by omega)
  · have h₁ : (∑ i ∈ range l, A.cost (r i) (r (i+1))) =
        ∑ i ∈ range l, A.cost (f i) (f (i+1)) := by
      refine sum_congr rfl fun i h => ?_
      have hh := mem_range.mp h
      rw [hleft _ hh.le,hleft _ hh]
    have h₂ : (∑ i ∈ range k, A.cost (r (l+i)) (r (l+i+1))) =
        ∑ i ∈ range k, A.cost (p i) (p (i+1)) := by
      refine sum_congr rfl fun i _ => ?_
      rw [hright,Nat.add_assoc,hright]
    rw [sum_range_add,h₁,h₂,Nat.add_mod,hc,gc,← Nat.add_mod]

theorem Shot.bound (h : A.Shot x x l u R) (hm : A.MinOrbit n) (hl : 4 ≤ l)
    (hu : u % 2 = 0) : n ≤ l := by
  obtain ⟨f,hf₀,hf₁,hs,hi,he,hc⟩ := h
  have hr (i : ℕ) (hi : i < l) : f (roll l i) = f (i+1) := by
    unfold roll
    split
    · rfl
    rw [show i+1 = l by omega,hf₁,hf₀]
  by_contra! hlt
  apply hm _ hlt f
  refine ⟨hl, fun _ h₁ _ h₂ => hi _ (mem_range.mp h₁) _ (mem_range.mp h₂), ?_, ?_⟩
  · intro i hi
    rw [hr _ hi]
    exact he _ hi
  · have heq : (∑ i ∈ range l, A.cost (f i) (f (roll l i))) =
        ∑ i ∈ range l, A.cost (f i) (f (i+1)) := by
      refine sum_congr rfl fun i h => ?_
      rw [hr _ (mem_range.mp h)]
    rw [heq,hc,hu]

end Chroma.Law.Net
end

/- LawOdd -/
section
namespace Chroma.Law.Net
open Finset OS
variable {X J : Type} [DecidableEq X] [DecidableEq J] {A : Net X J}
  {n a b c d l k : ℕ} {z : ℕ → X ⊕ J} {q r : Option (X ⊕ J)} {P Q : ℕ → Prop}
variable {x y w : X ⊕ J} {u v : ℕ} {R S : X ⊕ J → Prop}

theorem Shot.enlarge (h : A.Shot x y l u R) (g : ∀ t, R t → S t) :
    A.Shot x y l u S := by
  obtain ⟨f,h₁,h₂,hs,hi,he,hc⟩ := h
  exact ⟨f,h₁,h₂,fun i h => g _ (hs i h),hi,he,hc⟩

theorem Shot.single (h : A.Step x y) : A.Shot x y 1 (A.cost x y) (fun t => t = x) := by
  let f (i : ℕ) := if i = 0 then x else y
  refine ⟨f,rfl,rfl,?_,?_,?_,?_⟩
  · intro i hi
    rw [show i=0 by omega]
    rfl
  · intro i hi j hj _
    omega
  · intro i hi
    rw [show i=0 by omega]
    exact h
  · simp [f]

theorem Bow.shot (h : A.Bow n z a b q) :
    A.Shot (z a) (z b) (bowLen q) (A.bowCost (z a) (z b) q) (fun t => t = z a ∨ q = some t) := by
  have ha := h.left
  have hw := h.walk
  cases q with
  | none => exact (Shot.single hw).enlarge fun _ ht => .inl ht
  | some t =>
    have he := (Shot.single hw.1).thenShot (Shot.single hw.2.1)
      (fun _ h₁ h₂ => hw.2.2 a ha (h₁.symm.trans h₂))
    apply he.enlarge
    rintro _ (h'|rfl)
    · exact .inl h'
    · exact .inr rfl

def ArcMem (n : ℕ) (z : ℕ → X ⊕ J) (P : ℕ → Prop) (t : X ⊕ J) : Prop :=
  ∃ i < n, P i ∧ z i = t

theorem Bow.outside (h : A.Bow n z a b q) (ht : ArcMem n z P x) : q ≠ some x := by
  rintro rfl
  obtain ⟨i,hi,_,he⟩ := ht
  exact h.walk.2.2 i hi he

theorem Way.shoot (h : A.Way n z a b l P) (ho : A.Orbit n z) :
    A.Shot (z a) (z b) l (A.toll n z a + A.toll n z b)
      (fun t => ArcMem n z P t ∧ t ≠ z b) := by
  obtain ⟨_,f,hf,hg,hs,hi,he⟩ := h
  refine ⟨fun i => z (f i),congrArg z hf,congrArg z hg,?_,?_,fun i h => (he _ h).1,?_⟩
  · intro i h
    refine ⟨⟨_,(hs i h.le).1,(hs i h.le).2,rfl⟩,?_⟩
    intro heq
    rw [← hg] at heq
    have hh := ho.inj (mem_range.mpr (hs i h.le).1) (mem_range.mpr (hs l le_rfl).1) heq
    exact h.ne (hi _ h.le _ le_rfl hh)
  · intro i h₁ j h₂ heq
    exact hi _ h₁.le _ h₂.le (ho.inj (mem_range.mpr (hs i h₁.le).1) (mem_range.mpr (hs j h₂.le).1) heq)
  · have H (k : ℕ) (hk : k ≤ l) :
        (∑ i ∈ range k, A.cost (z (f i)) (z (f (i+1)))) % 2 =
          (A.toll n z (f 0) + A.toll n z (f k)) % 2 := by
      induction k with
      | zero => rw [sum_range_zero]; omega
      | succ i ih =>
        have h₁ := ih (by omega)
        have h₂ := (he i hk).2
        rw [sum_range_succ]
        omega
    rw [← hf,← hg]
    exact H l le_rfl

theorem Way.follow (h : A.Way n z a b l P) (ho : A.Orbit n z) (hq : A.Bow n z b c q) :
    A.Shot (z a) (z c) (l + bowLen q)
      (A.toll n z a + A.toll n z b + A.bowCost (z b) (z c) q)
      (fun t => ArcMem n z P t ∨ q = some t) := by
  have hj := (h.shoot ho).thenShot hq.shot (by
    rintro t ⟨ht,hn⟩ (he|he)
    · exact hn he
    · exact hq.outside ht he)
  apply hj.enlarge
  rintro t (h₁|rfl|h₂)
  · exact .inl h₁.1
  · obtain ⟨_,f,_,rfl,hs,_⟩ := h
    exact .inl ⟨f l,(hs l le_rfl).1,(hs l le_rfl).2,rfl⟩
  · exact .inr h₂

theorem bowCost_swap (A : Net X J) (x y : X ⊕ J) (q : Option (X ⊕ J)) :
    A.bowCost x y q = A.bowCost y x q := by
  cases q with
  | none => exact A.cost_symm x y
  | some t =>
    simp only [bowCost]
    rw [A.cost_symm x t, A.cost_symm t y, Nat.add_comm]

theorem Orbit.bow_odd_lt (ho : A.Orbit n z) (hm : A.MinOrbit n) (hn : 6 ≤ n)
    (hq : A.Bow n z a b q) (hab : a < b) :
    (A.toll n z a + A.toll n z b + A.bowCost (z a) (z b) q) % 2 = 1 := by
  by_contra h
  have hb := hq.right
  have hz : (A.toll n z b + A.toll n z a + A.bowCost (z a) (z b) q) % 2 = 0 := by omega
  have hh := hq.apart_plus ho hab
  have h₁ := ((ho.way hab hb).rev.follow ho hq).bound hm hh.1 hz
  have h₂ := ((ho.wrap hab hb).follow ho hq).bound hm hh.2 hz
  have hq' : bowLen q ≤ 2 := by cases q <;> simp [bowLen]
  omega

theorem Orbit.bow_odd (ho : A.Orbit n z) (hm : A.MinOrbit n) (hn : 6 ≤ n)
    (hq : A.Bow n z a b q) : (A.toll n z a + A.toll n z b + A.bowCost (z a) (z b) q) % 2 = 1 := by
  rcases lt_or_ge a b with h|h
  · exact ho.bow_odd_lt hm hn hq h
  rw [Nat.add_comm (A.toll n z a),A.bowCost_swap]
  exact ho.bow_odd_lt hm hn hq.swap (by have := hq.apart; omega)

theorem Orbit.short_gap_odd (ho : A.Orbit n z) (hm : A.MinOrbit n) (hn : 6 ≤ n)
    (hq : A.Bow n z a b q) (hab : a+2=b ∨ a+2=n+b) :
    (A.cost (z a) (z (roll n a)) + A.cost (z (roll n a)) (z b) +
      A.bowCost (z a) (z b) q) % 2 = 1 := by
  have ha := hq.left
  have hb := hq.right
  have h₁ := ho.toll_roll ha
  have h₂ := ho.toll_roll (roll_lt (by omega : 0 < n) a)
  have h₃ := ho.bow_odd hm hn hq
  rw [show roll n (roll n a) = b by simp only [roll]; split_ifs <;> omega] at h₂
  omega

end Chroma.Law.Net
end

/- LawSmall -/
section
namespace Chroma.Law.Net
open Finset OS
variable {X J : Type} [DecidableEq X] [DecidableEq J] {A : Net X J}
  {n a b c d : ℕ} {v : ℕ → X} {r : ℕ → J} {q t : Option (X ⊕ J)}

namespace Belt.Small

private structure Tie (A : Net X J) (i : J) (x y : X) : Prop where
  mem : i ∈ A.rows
  fst : x ∈ A.line i
  snd : y ∈ A.line i

variable {x y z w : X} {i j k l u : J}

private theorem side (h : A.Belt n v r) (e : ℕ) (he : e < n) :
    Tie A (r e) (v e) (v (roll n e)) :=
  ⟨h.mem e he,h.left e he,h.right e he⟩

private theorem Tie.rev (p : Tie A i x y) : Tie A i y x :=
  ⟨p.mem,p.snd,p.fst⟩

private theorem Tie.adj (p : Tie A i x y) {m : Bool} (hm : A.isM i = m) : A.Adj m x y :=
  ⟨i,p.mem,hm,p.fst,p.snd⟩

private theorem Tie.other (p : Tie A i x y) (q : Tie A j y z) (ne : i ≠ j)
    (mi : A.isM i = true) : A.isM j = false :=
  Bool.eq_false_iff.mpr fun mj => ne (A.oneM y (A.inside i p.mem p.snd)
    i p.mem p.snd mi j q.mem q.fst mj)

private theorem diff {α : Type} {f : ℕ → α}
    (hi : Set.InjOn f (↑(range n) : Set ℕ)) (h : a < n ∧ b < n ∧ a ≠ b) : f a ≠ f b :=
  fun e => h.2.2 (hi (mem_range.mpr h.1) (mem_range.mpr h.2.1) e)

private theorem list_inj {α : Type} (s : List α) (a : α) (h : s.Nodup) :
    Set.InjOn (fun i => s[i]?.getD a) (↑(range s.length) : Set ℕ) := by
  intro i hi j hj e
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  change s[i]?.getD a = s[j]?.getD a at e
  rw [List.getElem?_eq_getElem hi',List.getElem?_eq_getElem hj'] at e
  exact (h.getElem_inj_iff (hi := hi') (hj := hj')).mp e

private theorem avoidI {m : ℕ} (hs : A.Shortest n) (lo : 2 ≤ m) (lt : m < n)
    (vx : Set.InjOn v (↑(range m) : Set ℕ)) (rj : Set.InjOn r (↑(range m) : Set ℕ))
    (p : ∀ e < m, Tie A (r e) (v e) (v (roll m e)) ∧ A.isM (r e) = false) : False := by
  refine hs m lt ⟨v,r,lo,vx,rj,fun e he => (p e he).1.mem,fun e he => (p e he).1.fst,
    fun e he => (p e he).1.snd,?_⟩
  unfold EvenList
  rw [filter_eq_empty_iff.mpr (fun e he => Bool.eq_false_iff.mp (p e (mem_range.mp he)).2)]
  rfl

private theorem two (hs : A.Shortest 3) (p : Tie A i x y) (q : Tie A j x y)
    (xy : x ≠ y) (ij : i ≠ j) (mi : A.isM i = false) (mj : A.isM j = false) : False := by
  refine avoidI (m := 2) hs le_rfl (by decide)
    (list_inj [x,y] x (by simp [xy])) (list_inj [i,j] i (by simp [ij])) ?_
  intro e he
  interval_cases e
  · exact ⟨p,mi⟩
  exact ⟨q.rev,mj⟩

private theorem three (hs : A.Shortest 4) (p : Tie A i x y) (q : Tie A j y z)
    (s : Tie A k z x) (hx : [x,y,z].Nodup) (hr : [i,j,k].Nodup)
    (mi : A.isM i = false) (mj : A.isM j = false) (mk : A.isM k = false) : False := by
  refine avoidI (m := 3) hs (by decide) (by decide)
    (list_inj [x,y,z] x hx) (list_inj [i,j,k] i hr) ?_
  intro e he
  interval_cases e
  · exact ⟨p,mi⟩
  · exact ⟨q,mj⟩
  exact ⟨s,mk⟩

/-- A third incidence on a triangle row gives a repeated pair of I rows. -/
private theorem extra (hs : A.Shortest 3) (p : Tie A i x y) (q : Tie A j y z)
    (s : Tie A k z x) (hx : [x,y,z].Nodup) (hr : [i,j,k].Nodup)
    (hxj : x ∈ A.line j) : False := by
  simp at hx hr
  obtain ⟨⟨xy,xz⟩,yz⟩ := hx
  obtain ⟨⟨ij,ik⟩,jk⟩ := hr
  have mj : A.isM j = false := by
    apply Bool.eq_false_iff.mpr
    intro m
    have sub : ({x,y,z} : Finset X) ⊆ A.line j :=
      insert_subset hxj (insert_subset q.fst (singleton_subset_iff.mpr q.snd))
    have hle := card_le_card sub
    rw [A.double j q.mem m] at hle
    simp [xy,xz,yz] at hle
  cases mi : A.isM i
  · exact two hs p ⟨q.mem,hxj,q.fst⟩ xy ij mi mj
  exact two hs s.rev ⟨q.mem,hxj,q.snd⟩ xz (Ne.symm jk) (p.rev.other s.rev ik mi) mj

private theorem single (h : A.Belt 3 v r) (hs : A.Shortest 3)
    (hb : A.Bow (2*3) (alternate v r) a b none) (lt : a < b) : False := by
  have step : A.Step (alternate v r a) (alternate v r b) := hb.walk
  have ne : a % 2 ≠ b % 2 := by
    intro e
    unfold alternate at step
    rw [e] at step
    split at step <;> exact step
  have p : Tie A (r 0) (v 0) (v 1) := side h 0 (by decide)
  have q : Tie A (r 1) (v 1) (v 2) := side h 1 (by decide)
  have s : Tie A (r 2) (v 2) (v 0) := side h 2 (by decide)
  have vx : [v 0,v 1,v 2].Nodup := by
    simp
    exact ⟨⟨diff h.xinj (by decide),diff h.xinj (by decide)⟩,diff h.xinj (by decide)⟩
  have rj : [r 0,r 1,r 2].Nodup := by
    simp
    exact ⟨⟨diff h.rinj (by decide),diff h.rinj (by decide)⟩,diff h.rinj (by decide)⟩
  have ha := hb.apart
  have hr := hb.right
  have loc : (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 5) := by omega
  rcases loc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact extra hs p q s vx rj step.2
  · exact extra hs s p q (by simp at vx ⊢; grind only) (by simp at rj ⊢; grind only) step.2
  exact extra hs q s p (by simp at vx ⊢; grind only) (by simp at rj ⊢; grind only) step.2

/-- On a four-cycle with one diagonal, an M side forces the opposite
side to be M by testing the triangle through the diagonal. -/
private theorem force (hs : A.Shortest 4) (hn : A.NoBox)
    (p : Tie A i x y) (q : Tie A j y z) (s : Tie A k z w) (t : Tie A l w x)
    (f : Tie A u w y) (hx : [x,y,z,w].Nodup) (hr : [i,j,k,l,u].Nodup)
    (mi : A.isM i = true) : False := by
  simp at hr
  obtain ⟨⟨ij,_,il,iu⟩,⟨jk,_,ju⟩,⟨_,ku⟩,_⟩ := hr
  have mj := p.other q ij mi
  have ml := p.rev.other t.rev il mi
  have mu := p.other f.rev iu mi
  cases mk : A.isM k
  · exact three hs q s f (List.nodup_cons.mp hx).2
      (by simp; exact ⟨⟨jk,ju⟩,ku⟩) mj mk mu
  exact hn x y z w hx (p.adj mi) (q.adj mj) (s.adj mk) (t.adj ml)

private theorem box (h : A.Belt 4 v r) (hs : A.Shortest 4) (hn : A.NoBox)
    (p : Tie A i (v 0) (v 2)) (q : Tie A j (v 1) (v 3))
    (hi : ∀ e < 4, r e ≠ i) (hj : ∀ e < 4, r e ≠ j) (ij : i ≠ j) : False := by
  have a : Tie A (r 0) (v 0) (v 1) := side h 0 (by decide)
  have b : Tie A (r 1) (v 1) (v 2) := side h 1 (by decide)
  have c : Tie A (r 2) (v 2) (v 3) := side h 2 (by decide)
  have d : Tie A (r 3) (v 3) (v 0) := side h 3 (by decide)
  have vx : [v 0,v 1,v 2,v 3].Nodup := by
    simp
    exact ⟨⟨diff h.xinj (by decide),diff h.xinj (by decide),diff h.xinj (by decide)⟩,
      ⟨diff h.xinj (by decide),diff h.xinj (by decide)⟩,diff h.xinj (by decide)⟩
  have rj : [r 0,r 1,r 2,r 3,i,j].Nodup := by
    simp
    exact ⟨⟨diff h.rinj (by decide),diff h.rinj (by decide),diff h.rinj (by decide),
      hi 0 (by decide),hj 0 (by decide)⟩,⟨diff h.rinj (by decide),diff h.rinj (by decide),
      hi 1 (by decide),hj 1 (by decide)⟩,⟨diff h.rinj (by decide),hi 2 (by decide),
      hj 2 (by decide)⟩,⟨hi 3 (by decide),hj 3 (by decide)⟩,ij⟩
  by_cases ma : A.isM (r 0) = true
  · exact force hs hn a b c d q.rev vx (by simp at rj ⊢; grind only) ma
  by_cases mb : A.isM (r 1) = true
  · exact force hs hn b c d a p (by simp at vx ⊢; grind only) (by simp at rj ⊢; grind only) mb
  by_cases mp : A.isM i = true
  · exact force hs hn p b.rev q d c.rev (by simp at vx ⊢; grind only) (by simp at rj ⊢; grind only) mp
  exact three hs a b p.rev (by simp at vx ⊢; grind only) (by simp at rj ⊢; grind only)
    (Bool.eq_false_iff.mpr ma) (Bool.eq_false_iff.mpr mb) (Bool.eq_false_iff.mpr mp)

private theorem outside (hb : A.Bow (2*n) (alternate v r) a b (some (.inr i))) :
    a % 2 = 0 ∧ b % 2 = 0 ∧ Tie A i (v (a/2)) (v (b/2)) ∧ ∀ e < n, r e ≠ i := by
  obtain ⟨h₁,h₂,off⟩ := hb.walk
  have free : ∀ e < n, r e ≠ i := by
    intro e he eq
    apply off (2*e+1) (by omega)
    rw [alternate,ite_eq_right (by omega),show (2*e+1)/2 = e by omega,eq]
  unfold alternate at h₁ h₂
  split at h₁
  · rename_i ha
    split at h₂
    · rename_i hb'
      exact ⟨ha,hb',⟨h₁.1,h₁.2,h₂.2⟩,free⟩
    exact False.elim h₂
  exact False.elim h₁

end Belt.Small

open Belt.Small in
theorem Belt.no_cross_small (h : A.Belt n v r) (h3 : 3 ≤ n) (hs : A.Shortest n) (hn : A.NoBox)
    (h₁ : A.Bow (2*n) (alternate v r) a b q) (h₂ : A.Bow (2*n) (alternate v r) c d t)
    (h₁' : ∀ j, q = some j → ∃ k, j = Sum.inr k) (h₂' : ∀ j, t = some j → ∃ k, j = Sum.inr k)
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hne : q ≠ t ∨ q = none)
    (hlo : 2*n ≤ 2*(bowLen q + bowLen t)) : False := by
  cases q with
  | none =>
    have e : n = 3 := by cases t <;> simp [bowLen] at hlo <;> omega
    subst n
    exact single h hs h₁ (by omega)
  | some q =>
    cases t with
    | none =>
      have e : n = 3 := by simp [bowLen] at hlo; omega
      subst n
      exact single h hs h₂ (by omega)
    | some t =>
      obtain ⟨i,rfl⟩ := h₁' q rfl
      obtain ⟨j,rfl⟩ := h₂' t rfl
      obtain ⟨ea,eb,p,hi⟩ := outside h₁
      obtain ⟨ec,ed,s,hj⟩ := outside h₂
      have hd := h₂.right
      simp [bowLen] at hlo
      have e : n = 4 ∧ a = 0 ∧ c = 2 ∧ b = 4 ∧ d = 6 := by omega
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := e
      exact box h hs hn p s hi hj (by rintro rfl; simp at hne)

end Chroma.Law.Net
end

/- LawConnect -/
section
namespace Chroma.Law.Net
open Finset OS

variable {X J : Type} [DecidableEq X] [DecidableEq J] {A : Net X J} {n i k : ℕ}
    {v : ℕ → X} {r : ℕ → J} {x : X}

theorem shortest_orbit (hs : A.Shortest n) : A.MinOrbit (2*n) := by
  intro m hm z h
  obtain ⟨k,rfl,hk⟩ := h.contains
  exact hs k (by omega) hk

theorem roll_unique (hi : i < n) (hk : k < n) (he : roll n i = roll n k) : i = k := by
  unfold roll at he
  split_ifs at he <;> omega

theorem roll_diff (hn : 2 ≤ n) (hi : i < n) : i ≠ roll n i := by
  unfold roll
  split <;> omega

namespace Belt
variable (h : A.Belt n v r)
include h

theorem sub : (range n).image v ⊆ A.pts := by
  rintro a ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
  exact A.inside _ (h.mem _ (mem_range.mp hj)) (h.left _ (mem_range.mp hj))

theorem inhabited : ((range n).image v).Nonempty :=
  ⟨v 0,mem_image_of_mem _ (mem_range.mpr (lt_of_lt_of_le (by decide : 0 < 2) h.size))⟩

theorem along (hi : i < n) : A.Next (v i) (v (roll n i)) :=
  ⟨r i,h.mem i hi,h.left i hi,h.right i hi⟩

theorem after (_hi : i < n) : roll n i < n := roll_lt (by have := h.size; omega) i

theorem step_ne (hi : i < n) : v i ≠ v (roll n i) :=
  fun e => roll_diff h.size hi
    (h.xinj (mem_range.mpr hi) (mem_range.mpr (h.after hi)) e)

omit [DecidableEq J] h in
theorem leaves {S : Finset X} (hs : S ⊂ (range n).image v) (hn : S.Nonempty) :
    ∃ i < n, v i ∈ S ∧ v (roll n i) ∉ S := by
  by_contra! hno
  obtain ⟨u,hu⟩ := hn
  obtain ⟨k,hk,rfl⟩ := mem_image.mp (hs.1 hu)
  apply hs.2
  intro y hy
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hy
  exact roll_induct (P := fun i => v i ∈ S) (mem_range.mp hk) hu hno l (mem_range.mp hl)

theorem erase_linked (x : X) (hx : x ∈ (range n).image v) :
    A.Linked (((range n).image v).erase x) := by
  let C := (range n).image v
  intro S hs hn
  let U := C.erase x \ S
  have hu : U.Nonempty := sdiff_nonempty.mpr hs.2
  have ssub : S ⊂ C := ⟨hs.1.trans (erase_subset _ _),fun e =>
    (notMem_erase _ _) (hs.1 (e hx))⟩
  have usub : U ⊂ C := ⟨sdiff_subset.trans (erase_subset _ _),fun e =>
    (notMem_erase _ _) (mem_sdiff.mp (e hx)).1⟩
  obtain ⟨i,hi,si,sn⟩ := leaves ssub hn
  obtain ⟨j,hj,uj,un⟩ := leaves usub hu
  have fi : v (roll n i) ∈ C := mem_image_of_mem _ (mem_range.mpr (h.after hi))
  have fj : v (roll n j) ∈ C := mem_image_of_mem _ (mem_range.mpr (h.after hj))
  by_cases ei : v (roll n i) = x
  · have ej : v (roll n j) ≠ x := by
      intro e
      have ht := roll_unique hi hj (h.xinj (mem_range.mpr (h.after hi))
        (mem_range.mpr (h.after hj)) (ei.trans e.symm))
      exact (mem_sdiff.mp uj).2 (ht ▸ si)
    have sj : v (roll n j) ∈ S :=
      by_contra fun he => un (mem_sdiff.mpr ⟨mem_erase.mpr ⟨ej,fj⟩,he⟩)
    exact ⟨_,sj,_,uj,r j,h.mem j hj,h.right j hj,h.left j hj⟩
  exact ⟨_,si,_,mem_sdiff.mpr ⟨mem_erase.mpr ⟨ei,fi⟩,sn⟩,h.along hi⟩

end Belt
end Chroma.Law.Net
end

/- LawPole -/
section
namespace Chroma.Law.Net
open Finset OS
variable {X J : Type} [DecidableEq X] [DecidableEq J] {A : Net X J}
  {n : ℕ} {v : ℕ → X} {r : ℕ → J}

theorem Belt.pole_bow (h : A.Belt n v r) {j : J} (hj : j ∈ A.rows)
    (ho : j ∉ (range n).image r) {i k : ℕ} (hi : i < n) (hk : k < n) (hik : i ≠ k)
    (hx : v i ∈ A.line j) (hy : v k ∈ A.line j) :
    A.Bow (2*n) (alternate v r) (2*i) (2*k) (some (.inr j)) := by
  have := h.size
  refine ⟨by omega, by omega, by omega, ?_⟩
  have he : ∀ m, alternate v r (2*m) = .inl (v m) := by
    intro m
    rw [alternate, ite_eq_left (by omega), show 2*m/2 = m by omega]
  rw [he,he]
  refine ⟨⟨hj,hx⟩,⟨hj,hy⟩,?_⟩
  intro t ht htj
  unfold alternate at htj
  split at htj
  · contradiction
  exact ho (mem_image.mpr ⟨t/2,mem_range.mpr (by omega),Sum.inr.inj htj⟩)

/-- Three incidences would give three odd bow equations with even total. -/
theorem Belt.no_triple (h : A.Belt n v r) (hs : A.MinOrbit (2*n)) (ge : 3 ≤ n)
    {j : J} (hj : j ∈ A.rows) (ho : j ∉ (range n).image r) :
    (A.line j ∩ (range n).image v).card ≤ 2 := by
  have odd {a b : ℕ} (hb : A.Bow (2*n) (alternate v r) a b (some (.inr j))) :=
    h.orbit.bow_odd hs (by omega) hb
  by_contra hn
  have hc : (A.line j ∩ (range n).image v).card ≤ 3 :=
    (card_le_card inter_subset_left).trans (A.small j hj).2
  obtain ⟨x,y,w,hxy,hxw,hyw,he⟩ := card_eq_three.mp
    (show (A.line j ∩ (range n).image v).card = 3 by omega)
  obtain ⟨hx,hx'⟩ := mem_inter.mp (show x ∈ A.line j ∩ (range n).image v by rw [he]; simp)
  obtain ⟨hy,hy'⟩ := mem_inter.mp (show y ∈ A.line j ∩ (range n).image v by rw [he]; simp)
  obtain ⟨hw,hw'⟩ := mem_inter.mp (show w ∈ A.line j ∩ (range n).image v by rw [he]; simp)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx'
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hy'
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hw'
  have h₁ := odd (h.pole_bow hj ho (mem_range.mp hi) (mem_range.mp hk)
    (fun e => hxy (congrArg v e)) hx hy)
  have h₂ := odd (h.pole_bow hj ho (mem_range.mp hi) (mem_range.mp hl)
    (fun e => hxw (congrArg v e)) hx hw)
  have h₃ := odd (h.pole_bow hj ho (mem_range.mp hk) (mem_range.mp hl)
    (fun e => hyw (congrArg v e)) hy hw)
  rw [bowCost,A.cost_symm (.inr j) (alternate v r (2*k))] at h₁
  rw [bowCost] at h₂ h₃
  omega

private theorem pole_two {x y : X} {j k : J} (hxy : x ≠ y) (hjk : j ≠ k)
    (hj : j ∈ A.rows) (hk : k ∈ A.rows) (hxj : x ∈ A.line j) (hyj : y ∈ A.line j)
    (hxk : x ∈ A.line k) (hyk : y ∈ A.line k) (hm : A.isM j = A.isM k) :
    A.Contains 2 := by
  refine ⟨fun t => if t = 0 then x else y, fun t => if t = 0 then j else k,
    by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb he
    have ha' := mem_range.mp ha
    have hb' := mem_range.mp hb
    dsimp only at he
    split_ifs at he <;> first | omega | exact (hxy he).elim | exact (hxy he.symm).elim
  · intro a ha b hb he
    have ha' := mem_range.mp ha
    have hb' := mem_range.mp hb
    dsimp only at he
    split_ifs at he <;> first | omega | exact (hjk he).elim | exact (hjk he.symm).elim
  · intro t ht
    obtain rfl|rfl : t = 0 ∨ t = 1 := by omega
    · exact hj
    · exact hk
  · intro t ht
    obtain rfl|rfl : t = 0 ∨ t = 1 := by omega
    · exact hxj
    · exact hyk
  · intro t ht
    obtain rfl|rfl : t = 0 ∨ t = 1 := by omega
    · exact hyj
    · exact hxk
  · unfold EvenList
    rw [card_filter,sum_range_succ,sum_range_succ,sum_range_zero]
    simp only [↓reduceIte, Nat.one_ne_zero, hm]
    split <;> decide

theorem Belt.pole_kinds (h : A.Belt n v r) (hs : A.Shortest n) (ge : 3 ≤ n)
    {j : J} (hj : j ∈ A.rows) (ho : j ∉ (range n).image r)
    {i : ℕ} (hi : i < n) (hx : v i ∈ A.line j) (hy : v (roll n i) ∈ A.line j) :
    A.isM j ≠ A.isM (r i) := by
  intro he
  have hxy : v i ≠ v (roll n i) := by
    intro e
    have := h.xinj (mem_range.mpr hi) (mem_range.mpr (roll_lt (by omega) i)) e
    unfold roll at this
    split at this <;> omega
  have hjr : j ≠ r i := fun e => ho (mem_image.mpr ⟨i,mem_range.mpr hi,e.symm⟩)
  exact hs 2 ge (pole_two hxy hjr hj (h.mem i hi) hx hy (h.left i hi) (h.right i hi) he)

theorem Belt.two_I (h : A.Belt 2 v r) :
    A.isM (r 0) = false ∧ A.isM (r 1) = false := by
  have hx : v 1 ∈ A.line (r 0) := h.right 0 (by decide)
  have hy := h.left 1 (by decide)
  have hj := h.mem 0 (by decide)
  have hk := h.mem 1 (by decide)
  have hm : A.isM (r 0) = true → A.isM (r 1) = true → False := by
    intro h0 h1
    have he := A.oneM _ (A.inside _ hj hx) _ hj hx h0 _ hk hy h1
    exact absurd (h.rinj (mem_range.mpr (by decide)) (mem_range.mpr (by decide)) he) (by decide)
  have hp := h.parity
  unfold EvenList at hp
  rw [card_filter,sum_range_succ,sum_range_succ,sum_range_zero] at hp
  revert hm hp
  cases A.isM (r 0) <;> cases A.isM (r 1) <;> decide

end Chroma.Law.Net
end

/- LawSpur -/
section
namespace Chroma.Law.Net
open Finset OS
variable {X J : Type} [DecidableEq X] [DecidableEq J] {A : Net X J} {n i k a b : ℕ}
    {v : ℕ → X} {r : ℕ → J} {j t : J}

structure Spare (A : Net X J) (n : ℕ) (v : ℕ → X) (r : ℕ → J) (i : ℕ) (j : J) : Prop where
  index : i < n
  row : j ∈ A.rows
  mem : v i ∈ A.line j
  off : ∀ k < n, r k = j → k ≠ i ∧ roll n k ≠ i

namespace Belt
variable (h : A.Belt n v r)
include h

theorem at_pt (hi : i < n) : v i ∈ A.pts := A.inside _ (h.mem i hi) (h.left i hi)

theorem spare (hi : i < n) : ∃ j, A.Spare n v r i j := by
  obtain ⟨a,ha,he⟩ := roll_prev hi
  have hx : (A.touch (v i)).card = 3 := A.full _ (h.at_pt hi)
  obtain ⟨j,hj,hout⟩ := exists_mem_notMem_of_card_lt_card
    (show ({r a,r i} : Finset J).card < (A.touch (v i)).card from by
      have := card_insert_le (r a) {r i}
      rw [card_singleton] at this
      omega)
  obtain ⟨hm,hd⟩ := mem_filter.mp hj
  refine ⟨j,hi,hm,hd,fun k hk e => ⟨?_,?_⟩⟩
  · rintro rfl
    exact hout (mem_insert_of_mem (mem_singleton.mpr e.symm))
  intro hk'
  have eq := roll_unique ha hk (he.trans hk'.symm)
  exact hout (mem_insert.mpr (.inl (e.symm.trans (congrArg r eq.symm))))

theorem spare_unique (p : A.Spare n v r i j) (q : A.Spare n v r i t) : j = t := by
  obtain ⟨a,ha,he⟩ := roll_prev p.index
  have ne : r a ≠ r i := by
    intro e
    exact (roll_diff h.size ha) ((h.rinj (mem_range.mpr ha) (mem_range.mpr p.index) e).trans he.symm)
  have ja : j ≠ r a := fun e => (p.off _ ha e.symm).2 he
  have ji : j ≠ r i := fun e => (p.off _ p.index e.symm).1 rfl
  have ha' : r a ∈ A.touch (v i) :=
    mem_filter.mpr ⟨h.mem a ha,he ▸ h.right a ha⟩
  have hi' : r i ∈ A.touch (v i) := mem_filter.mpr ⟨h.mem i p.index,h.left i p.index⟩
  have hs : ({j,r a,r i} : Finset J) = A.touch (v i) := by
    apply eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨p.row,p.mem⟩)
      (insert_subset ha' (singleton_subset_iff.mpr hi')))
    rw [A.full _ (h.at_pt p.index)]
    simp [ja,ji,ne]
  have ht : t ∈ A.touch (v i) := mem_filter.mpr ⟨q.row,q.mem⟩
  rw [← hs,mem_insert,mem_insert,mem_singleton] at ht
  rcases ht with ht|ht|ht
  · exact ht.symm
  · exact ((q.off _ ha ht.symm).2 he).elim
  exact ((q.off _ q.index ht.symm).1 rfl).elim

theorem alone_spare (hi : i < n) (hj : A.Alone ((range n).image v) j (v i)) :
    A.Spare n v r i j := by
  have hc : v i ∈ A.line j ∩ (range n).image v := hj.2.symm ▸ mem_singleton_self _
  refine ⟨hi,hj.1,(mem_inter.mp hc).1,?_⟩
  intro k hk eq
  subst j
  have pt (l : ℕ) (hl : l < n) (hx : v l ∈ A.line (r k)) : v l = v i :=
    mem_singleton.mp (hj.2 ▸ (mem_inter.mpr ⟨hx,mem_image_of_mem _ (mem_range.mpr hl)⟩ :
      v l ∈ A.line (r k) ∩ (range n).image v))
  exact (h.step_ne hk ((pt _ hk (h.left k hk)).trans (pt _ (h.after hk) (h.right k hk)).symm)).elim

theorem free_of_spare (p : A.Spare n v r i j) (hk : k < n) (ne : k ≠ i) (hm : v k ∈ A.line j) :
    A.Free ((range n).image v) (v i) := by
  intro t ht
  have he := h.spare_unique p (h.alone_spare p.index ht)
  subst t
  have ha : v k ∈ A.line j ∩ (range n).image v :=
    mem_inter.mpr ⟨hm,mem_image_of_mem _ (mem_range.mpr hk)⟩
  rw [ht.2,mem_singleton] at ha
  exact ne (h.xinj (mem_range.mpr hk) (mem_range.mpr p.index) ha)

omit h in
theorem second_of_free (p : A.Spare n v r i j)
    (hf : A.Free ((range n).image v) (v i)) :
    ∃ k < n, k ≠ i ∧ v k ∈ A.line j := by
  by_contra! hn
  apply hf j
  refine ⟨p.row,Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_inter.mpr
    ⟨p.mem,mem_image_of_mem _ (mem_range.mpr p.index)⟩))⟩
  intro x hx
  obtain ⟨ha,hb⟩ := mem_inter.mp hx
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
  by_cases he : k = i
  · exact mem_singleton.mpr (congrArg v he)
  exact (hn _ (mem_range.mp hk) he ha).elim

end Belt
end Chroma.Law.Net
end

/- LawCommon -/
section
namespace Chroma.Law.Net
open Finset
variable {X J : Type} [DecidableEq X] [DecidableEq J] {A : Net X J}
  {n a b c d : ℕ} {z : ℕ → X ⊕ J} {q t : Option (X ⊕ J)} {u : X ⊕ J}

private theorem stepCover {p : X ⊕ J} (h : A.Step p u) :
    ∃ S : Finset (X ⊕ J), S.card ≤ 3 ∧ ∀ w, A.Step w u → w ∈ S := by
  cases u with
  | inl x =>
    have hx : x ∈ A.pts := by
      cases p with
      | inl y => exact False.elim h
      | inr j => exact A.inside j h.1 h.2
    refine ⟨(A.touch x).image Sum.inr, card_image_le.trans (A.full x hx).le, ?_⟩
    rintro (y|j) hs
    · exact False.elim hs
    exact mem_image.mpr ⟨j,mem_filter.mpr hs,rfl⟩
  | inr j =>
    have hj : j ∈ A.rows := by
      cases p with
      | inl x => exact h.1
      | inr k => exact False.elim h
    refine ⟨(A.line j).image Sum.inl,card_image_le.trans (A.small j hj).2,?_⟩
    rintro (x|k) hs
    · exact mem_image.mpr ⟨x,hs.2,rfl⟩
    exact False.elim hs

/-- A shared intermediate vertex has at most three neighbours. -/
theorem Orbit.bow_common (ho : A.Orbit n z)
    (p : A.Bow n z a b (some u)) (s : A.Bow n z c d (some u)) :
    a = c ∨ a = d ∨ b = c ∨ b = d := by
  by_contra! he
  obtain ⟨hac,had,hbc,hbd⟩ := he
  have hab : a ≠ b := by have := p.apart; omega
  have hcd : c ≠ d := by have := s.apart; omega
  have pw := p.walk
  have sw := s.walk
  obtain ⟨S,hs,hS⟩ := stepCover pw.1
  have sub : ({a,b,c,d} : Finset ℕ) ⊆ range n := by
    simp only [insert_subset_iff,singleton_subset_iff,mem_range]
    exact ⟨p.left,p.right,s.left,s.right⟩
  have him : ({a,b,c,d} : Finset ℕ).image z ⊆ S := by
    rw [image_subset_iff]
    simp only [forall_mem_insert,mem_singleton,forall_eq]
    exact ⟨hS _ pw.1,hS _ (A.step_symm pw.2.1),hS _ sw.1,hS _ (A.step_symm sw.2.1)⟩
  have hc := (card_le_card him).trans hs
  rw [card_image_of_injOn (ho.inj.mono (coe_subset.mpr sub))] at hc
  simp [hab,hac,had,hbc,hbd,hcd] at hc

theorem Orbit.bow_separate (ho : A.Orbit n z)
    (p : A.Bow n z a b q) (s : A.Bow n z c d t)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    q ≠ t ∨ q = none := by
  by_cases he : q = t
  · subst t
    cases q with
    | none => exact .inr rfl
    | some u =>
      rcases ho.bow_common p s with e | e | e | e <;> contradiction
  exact .inl he

end Chroma.Law.Net
end

/- LawSmooth -/
section
namespace Chroma.Law.Net.Belt
open Finset OS

namespace Shift

/-- A relation contains both pairs with the prescribed switch, or both
opposite pairs and at least one pair with the prescribed switch. -/
def Carry (m : Bool) (P : Bool → Bool → Prop) : Prop :=
  (∀ x, P x (x ^^ m)) ∨ (∀ x, P x (x ^^ !m)) ∧ ∃ x, P x (x ^^ m)

theorem Carry.join {P Q R : Bool → Bool → Prop} {m n : Bool}
    (p : Carry m P) (q : Carry n Q)
    (app : ∀ x y z, P x y → Q y z → R x z) : Carry (m ^^ n) R := by
  have both (a b : Bool) (pa : ∀ x, P x (x ^^ a)) (qb : ∀ y, Q y (y ^^ b)) :
      ∀ x, R x (x ^^ (a ^^ b)) := by
    intro x
    rw [← Bool.xor_assoc]
    exact app _ _ _ (pa x) (qb _)
  rcases p with p | ⟨p,x,hx⟩ <;> rcases q with q | ⟨q,y,hy⟩
  · exact .inl (both m n p q)
  · refine .inr ⟨by rw [← Bool.xor_not]; exact both m (!n) p q, y ^^ m, ?_⟩
    have hy' : (y ^^ m ^^ m) = y := by rw [Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
    rw [← Bool.xor_assoc,hy']
    exact app _ y _ (by simpa only [hy'] using p (y ^^ m)) hy
  · refine .inr ⟨by rw [← Bool.not_xor]; exact both (!m) n p q, x, ?_⟩
    rw [← Bool.xor_assoc]
    exact app _ _ _ hx (q _)
  · exact .inl (by simpa only [Bool.not_xor_not] using both (!m) (!n) p q)

def odd (m : ℕ → Bool) (k : ℕ) : Bool :=
  decide (((range k).filter fun i => m i).card % 2 = 1)

theorem odd_succ (m : ℕ → Bool) (k : ℕ) : odd m (k+1) = (odd m k ^^ m k) := by
  unfold odd
  rw [range_add_one,filter_insert]
  cases m k
  · simp
  · rw [ite_eq_left rfl,card_insert_of_notMem (by simp),Bool.xor_true]
    apply Bool.eq_iff_iff.mpr
    simp
    omega

theorem path (m : ℕ → Bool) (P : ℕ → Bool → Bool → Prop)
    (k : ℕ) (hp : ∀ i < k, Carry (m i) (P i)) :
    Carry (odd m k) (fun x y => ∃ g : ℕ → Bool,
      g 0 = x ∧ g k = y ∧ ∀ i < k, P i (g i) (g (i+1))) := by
  induction k with
  | zero =>
    rw [show odd m 0 = false by simp [odd]]
    exact .inl fun x => ⟨fun _ => x,rfl,(Bool.xor_false _).symm,by simp⟩
  | succ k ih =>
    rw [odd_succ]
    refine (ih (fun i hi => hp i (by omega))).join (hp k (by omega)) ?_
    rintro x y z ⟨g,h0,hk,hg⟩ hy
    refine ⟨fun i => if i ≤ k then g i else z,by simp [h0],by simp,?_⟩
    intro i hi
    by_cases h : i = k
    · subst i
      simpa [hk] using hy
    simpa [show i ≤ k by omega, show i+1 ≤ k by omega] using hg i (by omega)

theorem loop {n : ℕ} (m : ℕ → Bool) (P : ℕ → Bool → Bool → Prop)
    (hp : ∀ i < n, Carry (m i) (P i)) (he : ((range n).filter fun i => m i).card % 2 = 0) :
    ∃ g : ℕ → Bool, ∀ i < n, P i (g i) (g (roll n i)) := by
  have h := path m P n hp
  rw [show odd m n = false by simp [odd,he]] at h
  have fix {R : Bool → Bool → Prop} (hR : Carry false R) : ∃ x, R x x := by
    rcases hR with hR | ⟨_,x,hx⟩
    · exact ⟨false,hR false⟩
    exact ⟨x,by simpa using hx⟩
  obtain ⟨x,g,h0,hn,hg⟩ := fix h
  refine ⟨g,fun i hi => ?_⟩
  unfold roll
  split
  · exact hg i hi
  rw [h0,← hn,← show i+1 = n by omega]
  exact hg i hi

def eps (x : Bool) : Ink := if x then -1 else 1

theorem unary : ∀ b a : Ink, a ≠ 0 → ∀ x, b + a * (-b / a + eps x) ≠ 0 := by
  decide +kernel

theorem binary : ∀ (m : Bool) (b a t u : Ink), a ≠ 0 → Carry m
    (fun x y => b + (a * (t + eps x) + (if m then -a else a) * (u + eps y)) ≠ 0) := by
  unfold Carry
  decide +kernel

variable {X J : Type} [DecidableEq X] [DecidableEq J]
  {A : Net X J} {n : ℕ} {v : ℕ → X} {r : ℕ → J}

/-- The two incident belt rows and the unary row exhaust all three positions. -/
theorem classify (h : A.Belt n v r) (sm : A.Smooth n v r)
    {i : ℕ} (hi : i < n) {a : J} (ha : A.Alone ((range n).image v) a (v i))
    {j : J} (hj : j ∈ A.rows) (hx : v i ∈ A.line j) :
    j = a ∨ ∃ k < n, j = r k := by
  obtain ⟨d,hd,he⟩ := roll_prev hi
  have hd' := h.right d hd
  rw [he] at hd'
  have ha' : v i ∈ A.line a :=
    (mem_inter.mp (ha.2.symm ▸ mem_singleton_self (v i) :
      v i ∈ A.line a ∩ (range n).image v)).1
  have hn (k : ℕ) (hk : k < n) : r k ≠ a := by
    intro hk'
    have hp := (sm.1 k hk).2.2
    rw [hk',ha.2] at hp
    have ht := congrArg card hp
    rw [card_singleton,card_pair (sm.1 k hk).2.1] at ht
    omega
  have hne : r i ≠ r d := by
    intro hr
    have := h.rinj (mem_range.mpr hi) (mem_range.mpr hd) hr
    have := h.size
    unfold roll at he
    split at he <;> omega
  have hs : ({r i,r d,a} : Finset J) ⊆ A.touch (v i) :=
    insert_subset (mem_filter.mpr ⟨h.mem i hi,h.left i hi⟩)
      (insert_subset (mem_filter.mpr ⟨h.mem d hd,hd'⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨ha.1,ha'⟩)))
  have eq := eq_of_subset_of_card_le hs (by
    rw [touch,A.full _ (A.inside _ hj hx),card_insert_of_notMem (by simp [hne,hn i hi]),
      card_pair (hn d hd)])
  have hm : j ∈ A.touch (v i) := mem_filter.mpr ⟨hj,hx⟩
  rw [← eq,mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with h' | h' | h'
  · exact .inr ⟨i,hi,h'⟩
  · exact .inr ⟨d,hd,h'⟩
  exact .inl h'

end Shift

open Shift

variable {X J : Type} [DecidableEq X] [DecidableEq J]
  {A : Net X J} {n : ℕ} {v : ℕ → X} {r : ℕ → J}

/-- Center each two-element list at the value excluded by its unary row.
The pair constraints compose with a switch exactly at the matching rows. -/
theorem smooth_solve (h : A.Belt n v r) (sm : A.Smooth n v r) (c : X → Ink)
    (hc : A.Good c (A.pts \ ((range n).image v))) : A.Solves := by
  have : Nonempty J := ⟨r 0⟩
  choose! a ha using sm.2
  let T := (range n).image v
  let b (j : J) := A.bias j + ∑ x ∈ A.line j \ T, A.weight j x * c x
  let t (i : ℕ) := -b (a i) / A.weight (a i) (v i)
  let paint (i : ℕ) (x : Bool) := t i + eps x
  let P (i : ℕ) (x y : Bool) := b (r i) + (A.weight (r i) (v i) * paint i x +
    A.weight (r i) (v (roll n i)) * paint (roll n i) y) ≠ 0
  have hp : ∀ i < n, Carry (A.isM (r i)) (P i) := by
    intro i hi
    dsimp [P]
    rw [A.sign _ (h.mem i hi) _ (h.left i hi) _ (h.right i hi) (sm.1 i hi).2.1]
    exact binary _ _ _ (t i) (t (roll n i)) (A.unit _ (h.mem i hi) _ (h.left i hi))
  obtain ⟨g,hg⟩ := loop (fun i => A.isM (r i)) P hp h.parity
  let idx := Function.invFunOn v (↑(range n) : Set ℕ)
  let f (x : X) := if x ∈ T then paint (idx x) (g (idx x)) else c x
  have hf (i : ℕ) (hi : i < n) : f (v i) = paint i (g i) := by
    dsimp [f,idx]
    rw [ite_eq_left (mem_image_of_mem v (mem_range.mpr hi)),
      h.xinj.leftInvOn_invFunOn (mem_range.mpr hi)]
  refine ⟨f,fun j hj hj' => ?_⟩
  have hout : ∑ x ∈ A.line j \ T, A.weight j x * f x =
      ∑ x ∈ A.line j \ T, A.weight j x * c x := by
    exact sum_congr rfl fun x hx => by simp [f,(mem_sdiff.mp hx).2]
  have hv : A.value f j = b j + ∑ x ∈ A.line j ∩ T, A.weight j x * f x := by
    unfold value
    rw [← sum_inter_add_sum_sdiff (A.line j) T,hout,add_comm (∑ x ∈ A.line j ∩ T, _),
      ← add_assoc]
  rw [hv]
  by_cases he : A.line j ∩ T = ∅
  · have hd := disjoint_iff_inter_eq_empty.mpr he
    rw [he,sum_empty,add_zero]
    dsimp [b]
    rw [sdiff_eq_self_of_disjoint hd]
    exact hc j hj fun x hx => mem_sdiff.mpr ⟨hj' hx,disjoint_left.mp hd hx⟩
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr he
  obtain ⟨hx,hx'⟩ := mem_inter.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx'
  have hi' := mem_range.mp hi
  rcases classify h sm hi' (ha i hi') hj hx with rfl | ⟨k,hk,rfl⟩
  · rw [(ha i hi').2,sum_singleton,hf i hi']
    exact unary (b (a i)) _ (A.unit _ hj _ hx) (g i)
  rw [(sm.1 k hk).2.2,sum_pair (sm.1 k hk).2.1,hf k hk,hf _ (roll_lt (by omega) k)]
  exact hg k hk

end Chroma.Law.Net.Belt
end

/- LawCut -/
section
namespace Chroma.Law.Net
open Finset OS
variable {X J : Type} [DecidableEq X] [DecidableEq J] {A : Net X J}
  {n a b c d l k : ℕ} {z : ℕ → X ⊕ J} {q r : Option (X ⊕ J)} {P Q : ℕ → Prop}

theorem bowLen_bounds {α : Type} (q : Option α) : 1 ≤ bowLen q ∧ bowLen q ≤ 2 := by
  cases q <;> simp [bowLen]

theorem Orbit.splice (ho : A.Orbit n z) (hm : A.MinOrbit n) (hn : 6 ≤ n)
    (h₁ : A.Way n z a b l P) (h₂ : A.Way n z c d k Q)
    (hp : ∀ i < n, P i → Q i → False)
    (hq : A.Bow n z b c q) (hr : A.Bow n z d a r)
    (hqr : ∀ u, q = some u → r = some u → False) :
    n ≤ l + k + bowLen q + bowLen r := by
  have hh := (h₁.follow ho hq).thenShot (h₂.follow ho hr) (by
    rintro t (ht|ht) (hu|hu)
    · obtain ⟨i,hi,hi',hei⟩ := ht
      obtain ⟨j,hj,hj',hej⟩ := hu
      have he := ho.inj (mem_range.mpr hi) (mem_range.mpr hj) (hei.trans hej.symm)
      exact hp _ hi hi' (he.symm ▸ hj')
    · exact hr.outside ht hu
    · exact hq.outside hu ht
    · exact hqr _ ht hu)
  have hl : 4 ≤ l + bowLen q + (k + bowLen r) := by
    have ha := h₁.1
    have hb := h₂.1
    have hq' := bowLen_bounds q
    have hr' := bowLen_bounds r
    omega
  have he := hh.bound hm hl (by
    have hq' := ho.bow_odd hm hn hq
    have hr' := ho.bow_odd hm hn hr
    omega)
  omega

theorem Orbit.disjoint_bows (ho : A.Orbit n z) (hm : A.MinOrbit n) (hn : 6 ≤ n)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hq : A.Bow n z a b q) (hr : A.Bow n z c d r)
    (hqr : ∀ u, q = some u → r = some u → False) :
    bowLen q = 2 ∧ bowLen r = 2 ∧ b-a = 2 ∧ d-c = 2 := by
  have hd := hr.right
  have hs := ho.splice hm hn (ho.wrap (a := a) (by omega) hd) (ho.way hbc hr.left)
    (by intro i hi h g; omega) hq hr hqr
  have h₁ := hq.apart
  have h₂ := hr.apart
  have h₃ := bowLen_bounds q
  have h₄ := bowLen_bounds r
  omega

theorem Orbit.nested_bows (ho : A.Orbit n z) (hm : A.MinOrbit n) (hn : 6 ≤ n)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hq : A.Bow n z a d q) (hr : A.Bow n z b c r)
    (hqr : ∀ u, q = some u → r = some u → False) :
    bowLen q = 2 ∧ bowLen r = 2 ∧ n-d+a = 2 ∧ c-b = 2 := by
  have hd := hq.right
  have hs := ho.splice hm hn (ho.way hab hr.left) (ho.way hcd hd)
    (by intro i hi h g; omega) hr hq.swap (fun u hu hv => hqr u hv hu)
  have h₁ := hq.apart
  have h₂ := hr.apart
  have h₃ := bowLen_bounds q
  have h₄ := bowLen_bounds r
  omega

end Chroma.Law.Net
end

/- LawTail -/
section
namespace Chroma.Law.Net
open Finset OS
variable {X J : Type} [DecidableEq X] [DecidableEq J] {A : Net X J} {n i k a b : ℕ}
    {v : ℕ → X} {r : ℕ → J} {j t : J} {q : Option (X ⊕ J)}

structure Tail (A : Net X J) (n : ℕ) (v : ℕ → X) (r : ℕ → J)
    (i : ℕ) (j : J) (a : ℕ) (q : Option (X ⊕ J)) : Prop where
  spur : A.Spare n v r i j
  bow : A.Bow (2*n) (alternate v r) (2*i) a q
  tip : (∃ l < n, a = 2*l+1 ∧ r l = j ∧ q = none) ∨
    (∃ l < n, a = 2*l ∧ A.Spare n v r l j ∧ q = some (.inr j))

namespace Tail

theorem right_j (h : A.Tail n v r i j a q) : ∀ z, q = some z → ∃ k, z = Sum.inr k := by
  intro z he
  rcases h.tip with ⟨_,_,_,_,e⟩|⟨_,_,_,_,e⟩
  · rw [he] at e; contradiction
  exact ⟨j,Option.some.inj (he.symm.trans e)⟩

theorem at_even (h : A.Tail n v r i j a q) (e : 2*k = a) : A.Spare n v r k j := by
  rcases h.tip with ⟨l,_,he,_⟩|⟨l,_,he,sp,_⟩
  · omega
  rwa [show k = l by omega]

theorem separate {q' : Option (X ⊕ J)} (h : A.Belt n v r)
    (u : A.Tail n v r i j a q) (w : A.Tail n v r k t b q') (hne : j ≠ t) :
    2*i ≠ 2*k ∧ 2*i ≠ b ∧ a ≠ 2*k ∧ a ≠ b := by
  refine ⟨?_,fun e => hne (h.spare_unique u.spur (w.at_even e)),
    fun e => hne (h.spare_unique (u.at_even e.symm) w.spur),?_⟩
  · intro e
    have he : i = k := by omega
    subst k
    exact hne (h.spare_unique u.spur w.spur)
  rintro rfl
  rcases u.tip with ⟨l,_,he,hj,_⟩|⟨l,_,he,sp,_⟩
  · rcases w.tip with ⟨m,_,he',ht,_⟩|⟨m,_,he',_⟩
    · exact hne (hj.symm.trans ((congrArg r (show l = m by omega)).trans ht))
    omega
  exact hne (h.spare_unique sp (w.at_even he.symm))

end Tail

namespace Belt
variable (h : A.Belt n v r)

theorem spare_ext (hj : j ∈ A.rows) (ho : j ∉ (range n).image r) (hi : i < n)
    (hx : v i ∈ A.line j) : A.Spare n v r i j :=
  ⟨hi,hj,hx,fun k hk he => (ho (mem_image.mpr ⟨k,mem_range.mpr hk,he⟩)).elim⟩

include h

omit h in
theorem row_tail (p : A.Spare n v r i j) (hk : k < n) (he : r k = j) :
    A.Tail n v r i j (2*k+1) none := by
  have hi := p.index
  obtain ⟨hu,hv⟩ := p.off k hk he
  unfold roll at hv
  refine ⟨p,⟨by omega,by omega,?_,?_⟩,.inl ⟨k,hk,rfl,he,rfl⟩⟩
  · split at hv <;> omega
  have hx : alternate v r (2*i) = .inl (v i) := by
    rw [alternate,ite_eq_left (by omega),show 2*i/2 = i by omega]
  have hy : alternate v r (2*k+1) = .inr (r k) := by
    rw [alternate,ite_eq_right (by omega),show (2*k+1)/2 = k by omega]
  change A.Step _ _
  rw [hx,hy,he]
  exact ⟨p.row,p.mem⟩

theorem has_tail (p : A.Spare n v r i j) (hf : A.Free ((range n).image v) (v i)) :
    ∃ a q, A.Tail n v r i j a q := by
  by_cases he : j ∈ (range n).image r
  · obtain ⟨k,hk,e⟩ := mem_image.mp he
    exact ⟨_,_,row_tail p (mem_range.mp hk) e⟩
  obtain ⟨k,hk,ne,hm⟩ := second_of_free p hf
  exact ⟨2*k,some (.inr j),p,h.pole_bow p.row he p.index hk ne.symm p.mem hm,
    .inr ⟨k,hk,rfl,spare_ext p.row he hk hm,rfl⟩⟩

end Belt
end Chroma.Law.Net
end

/- LawCross -/
section
namespace Chroma.Law.Net
open Finset OS
variable {X J : Type} [DecidableEq X] [DecidableEq J] {A : Net X J}
  {n a b c d : ℕ} {z : ℕ → X ⊕ J} {q r : Option (X ⊕ J)}

/-- The two alternating pairs of arcs, closed with the same two bows. -/
theorem Orbit.bow_cross (ho : A.Orbit n z) (hm : A.MinOrbit n)
    (hq : A.Bow n z a b q) (hr : A.Bow n z c d r)
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hne : q ≠ r ∨ q = none) :
    n ≤ 2 * (bowLen q + bowLen r) := by
  have hb := hq.right
  have hd := hr.right
  by_cases hn : 6 ≤ n
  · have hqr : ∀ u, q = some u → r = some u → False := by
      rintro u rfl rfl
      simp at hne
    have x := ho.splice hm hn (ho.way hac hr.left) (ho.way hbd hd).rev
      (by rintro i _ ⟨_,hi⟩ ⟨hj,_⟩; omega) hr hq.swap
      (fun u hr' hq' => hqr u hq' hr')
    have y := ho.splice hm hn (ho.way hcb hb) (ho.wrap (by omega : a < d) hd).rev
      (by rintro i _ ⟨hi,hj⟩ (hk|hk) <;> omega) hq.swap hr.swap hqr
    omega
  have h := hq.apart_plus ho (by omega)
  cases q <;> cases r <;> simp only [bowLen] at * <;> omega

end Chroma.Law.Net
end

/- LawApart -/
section
namespace Chroma.Law.Net
variable {X J : Type} [DecidableEq X] [DecidableEq J] {A : Net X J}
  {n a b c d : ℕ} {v : ℕ → X} {r : ℕ → J} {z : ℕ → X ⊕ J}
  {q t : Option (X ⊕ J)}

private theorem bowOrdered (h : A.Bow n z a b q) :
    ∃ i j, i < j ∧ A.Bow n z i j q ∧ (i = a ∧ j = b ∨ i = b ∧ j = a) := by
  rcases h.apart with e | e
  · exact ⟨a,b,by omega,h,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨b,a,by omega,h.swap,.inr ⟨rfl,rfl⟩⟩

/-- In a shortest belt two bows with distinct endpoints are both parallel. -/
theorem Belt.parallel
    (h : A.Belt n v r) (ge : 3 ≤ n) (hs : A.Shortest n) (hm : A.MinOrbit (2*n))
    (hb : A.NoBox) (b1 : A.Bow (2*n) (alternate v r) a b q)
    (b2 : A.Bow (2*n) (alternate v r) c d t)
    (k1 : ∀ j, q = some j → ∃ k, j = Sum.inr k)
    (k2 : ∀ j, t = some j → ∃ k, j = Sum.inr k)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hne : q ≠ t ∨ q = none) : bowLen q = 2 ∧ ShortGap (2*n) a b := by
  have ho := h.orbit
  have hn : 6 ≤ 2*n := by omega
  have first {i j k l : ℕ} {u w : Option (X ⊕ J)}
      (p : A.Bow (2*n) (alternate v r) i j u)
      (s : A.Bow (2*n) (alternate v r) k l w)
      (pu : ∀ y, u = some y → ∃ m, y = Sum.inr m)
      (pw : ∀ y, w = some y → ∃ m, y = Sum.inr m)
      (ij : i < j) (kl : k < l) (ik : i < k) (jk : j ≠ k) (jl : j ≠ l)
      (ne : u ≠ w ∨ u = none) :
      (bowLen u = 2 ∧ ShortGap (2*n) i j) ∧
      (bowLen w = 2 ∧ ShortGap (2*n) k l) := by
    have sep : ∀ y, u = some y → w = some y → False := by
      rintro y rfl rfl
      simp at ne
    rcases lt_or_gt_of_ne jk with lt | gt
    · obtain ⟨hu,hw,hij,hkl⟩ := ho.disjoint_bows hm hn ij lt kl p s sep
      exact ⟨⟨hu,.inl (by omega)⟩,hw,.inl (by omega)⟩
    rcases lt_or_gt_of_ne jl with lt | gt'
    · exact (h.no_cross_small ge hs hb p s pu pw ik gt lt ne
        (ho.bow_cross hm p s ik gt lt ne)).elim
    obtain ⟨hu,hw,hij,hkl⟩ := ho.nested_bows hm hn ik kl gt' p s sep
    have hj := p.right
    exact ⟨⟨hu,.inr (.inr (.inr (by omega)))⟩,hw,.inl (by omega)⟩
  obtain ⟨i,j,ij,p,e⟩ := bowOrdered b1
  obtain ⟨k,l,kl,s,f⟩ := bowOrdered b2
  have key : bowLen q = 2 ∧ ShortGap (2*n) i j := by
    rcases lt_or_gt_of_ne (show i ≠ k by omega) with lt | gt
    · exact (first p s k1 k2 ij kl lt (by omega) (by omega) hne).1
    have ne : t ≠ q ∨ t = none := by
      by_cases he : t = q
      · exact .inr (he.trans (hne.resolve_left (not_not.mpr he.symm)))
      exact .inl he
    exact (first s p k2 k1 kl ij gt (by omega) (by omega) ne).2
  refine ⟨key.1,?_⟩
  have hgap := key.2
  unfold ShortGap at hgap ⊢
  omega

end Chroma.Law.Net
end

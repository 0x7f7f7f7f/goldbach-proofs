import Conjectures.ArxivProblems.FourHomogeneous.Part56
import Conjectures.ArxivProblems.FourHomogeneous.Part60

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- BareThetaBlock -/
section
/-! When terminal 14 is triangular a nonterminal theta would require
both of its marks. The block holding them is too large to coexist with
a theta, and the two arms of a theta with at most thirteen holes would
both lie on eight-circuits. -/
namespace Chroma.Bare
open Finset

variable {V : Type} [DecidableEq V] {G H : Frame V} {S B T U : Finset V}
  {c y f : ℕ → V} {x z : V}

private theorem common_three (h : H.Linked 2) (n : H.verts.card = 3)
    (hx : x ∈ H.verts) (hz : z ∈ H.verts) : ∃ v, v ∈ H.nb x ∧ v ∈ H.nb z := by
  have := h.degree (by omega) hx
  have := h.degree (by omega) hz
  have := card_le_card (union_subset (H.nb_sub x) (H.nb_sub z))
  have := card_union_add_card_inter (H.nb x) (H.nb z)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (H.nb x ∩ H.nb z).card by omega)
  exact ⟨v,mem_inter.mp hv⟩

/-- If the pair is on an odd ring then this ring has length at least nine.
Every other possible nonsingleton block already costs at least twelve. -/
theorem Fault.paired_size (p : Fault G c y S f B) (ht : (G.restrict B).Block T)
    (hx : x ∈ T) (hz : z ∈ T) (e : z ∈ G.nb x)
    (ex : f 14 ∈ G.nb x) (ez : f 14 ∈ G.nb z) :
    9 ≤ (G.restrict B).boundary T := by
  have big := one_lt_card_iff.mpr ⟨x,z,hx,hz,G.ne e⟩
  by_cases hr : ((G.restrict B).restrict T).OddRing
  · let H := (G.restrict B).restrict T
    have inH (u : V) (h : u ∈ T) : u ∈ H.verts := mem_inter.mpr ⟨ht.2.1 h,h⟩
    have back {u v : V} (h : v ∈ H.nb u) : v ∈ G.nb u :=
      G.restrict_sub _ _ ((G.restrict B).restrict_sub _ _ h)
    obtain ⟨l,r,all,_⟩ := hr
    obtain ⟨s,q,_,eq⟩ := r.reroot (List.mem_toFinset.mp (all.symm ▸ inH _ hx))
    obtain ⟨u,cu,_,last⟩ := q.last_circuit
    rw [List.length_cons] at eq
    have size : (G.restrict B).boundary T = s.length+1 :=
      ((G.restrict B).holes_restrict ht.2.1).symm.trans ((r.holes_len all).trans eq.symm)
    have lo := cu.size
    by_contra! h
    by_cases tiny : s.length+1 = 3
    · have hn : H.verts.card = 3 := by
        rw [← all,List.toFinset_card_of_nodup r.nodup,← eq,tiny]
      obtain ⟨v,hv,hw⟩ := common_three ht.2.2.1 hn (inH _ hx) (inH _ hz)
      have ve := Frame.Moore.unique p.final.four_free (G.ne e).symm ex (back hv)
        (G.symm ez) (G.symm (back hw))
      have vb := (G.restrict_mem.mp ((G.restrict B).restrict_sub _ _ hv)).2.2
      exact (mem_sdiff.mp (p.off vb)).2 (ve ▸ p.model.on_shore (by decide : 14 < board.length))
    have cy : G.Circuit (s.length+1) u := ⟨cu.size,cu.inj,fun i hi => back (cu.edge i hi)⟩
    apply p.final.touch _ (by omega) (by omega) _ cy
    exact ⟨s.length,Nat.lt_succ_self _,by rw [last]; exact ⟨_,e,_,ex,ez⟩⟩
  have ne : ¬ (T.card = 1 ∨ ((G.restrict B).restrict T).OddRing) :=
    fun a => a.elim big.ne' hr
  exact le_trans (by decide) (p.final.theta_block p.strict p.linked p.bad ht ne).1

/-- Two distinct blocks use their own excesses, and every block uses
at least its basic three units before the bridges are joined. -/
theorem Fault.two_bound (p : Fault G c y S f B) (ht : (G.restrict B).Block T)
    (hu : (G.restrict B).Block U) (ne : T ≠ U) :
    (G.restrict B).boundary T + (G.restrict B).boundary U + (G.restrict B).blocks.card ≤
      (G.restrict B).holes + 4 := by
  have split : ¬ (G.restrict B).Linked 2 :=
    fun h => ne ((h.block_eq ht).trans (h.block_eq hu).symm)
  have h := p.shade.p3.block_excess p.linked split
  have sub : ({T,U} : Finset (Finset V)) ⊆ (G.restrict B).blocks :=
    insert_subset (Frame.mem_blocks.mpr ht) (singleton_subset_iff.mpr (Frame.mem_blocks.mpr hu))
  have le := sum_le_sum_of_subset (f := fun A => (G.restrict B).boundary A - 3) sub
  rw [sum_pair ne] at le
  omega

namespace ThetaArm

private theorem cost {a b : V} {l r : List V} (u : H.Arm a b l) (v : H.Arm a b r)
    (d : List.Disjoint l r) : l.length + r.length ≤ H.holes := by
  have arm {s : List V} (h : H.Arm a b s) :
      ∑ x ∈ s.toFinset, (3 - (H.nb x).card) = s.length := by
    trans ∑ _ ∈ s.toFinset, (1 : ℕ)
    · exact sum_congr rfl (fun z hz => by rw [h.degree (List.mem_toFinset.mp hz)])
    simp [List.toFinset_card_of_nodup h.nodup]
  have hd : Disjoint l.toFinset r.toFinset := disjoint_left.mpr fun _ hl hr =>
    d (List.mem_toFinset.mp hl) (List.mem_toFinset.mp hr)
  have sub : l.toFinset ∪ r.toFinset ⊆ H.verts :=
    union_subset (fun _ h => u.in_verts (List.mem_toFinset.mp h))
      (fun _ h => v.in_verts (List.mem_toFinset.mp h))
  have le := sum_le_sum_of_subset (f := fun z => 3 - (H.nb z).card) sub
  rwa [sum_union hd,arm u,arm v] at le

/-- This applies at every two-valent position, including the paired marks. -/
private theorem through (hl : H.Linked 2) {R : H.Routes} (ht : R.Theta)
    (h4 : ¬ H.HasCircuit 4) (h6 : ¬ H.HasCircuit 6) (small : H.holes ≤ 13)
    (hx : x ∈ H.verts) (dx : (H.nb x).card ≤ 2) :
    ∃ u, H.Circuit 8 u ∧ x ∈ (range 8).image u := by
  have no : x ∉ H.joints := fun h => by rw [Frame.mem_joints.mp h] at dx; contradiction
  obtain ⟨a,b,l,p,xl⟩ := (Frame.joint_or_arm hl (Oct.Theta.three ht)
    (card_pos.mp (by rw [ht.1]; decide)) hx).resolve_left no
  have hp := List.ne_nil_of_mem xl
  obtain ⟨r,s,hr⟩ := Oct.Theta.other ht hl p hp
  have hy := (R.theta_out ht (R.theta_pair ht p)).1
  have wide {t : List V} (u : H.Arm a b t) (hn : t ≠ []) : 6 ≤ t.length := by
    obtain ⟨v,c,_⟩ := rim u hy hn
    have : t.length+2 ≠ 4 := fun eq => h4 ⟨v,eq ▸ c⟩
    have : t.length+2 ≠ 6 := fun eq => h6 ⟨v,eq ▸ c⟩
    have := c.size
    have := R.theta_even ht u
    omega
  have len : l.length = 6 := by
    have := cost p s.second s.disj
    have := wide p hp
    have := wide s.second hr
    have := R.theta_even ht p
    omega
  obtain ⟨u,c,inside,_⟩ := rim p hy hp
  have sub : (range l.length).image u ⊆ l.toFinset := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact List.mem_toFinset.mpr (inside i (mem_range.mp hi))
  have inj := c.inj.mono (coe_subset.mpr (range_mono (show l.length ≤ l.length+2 by omega)))
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injOn inj,card_range,List.toFinset_card_of_nodup p.nodup])
  exact ⟨u,by rwa [len] at c,(image_mono u (range_mono (by omega : l.length ≤ 8)))
    (eq.symm ▸ List.mem_toFinset.mpr xl)⟩

end ThetaArm

theorem Fault.theta_size (p : Fault G c y S f B) (h : (G.restrict B).Block T)
    (R : ((G.restrict B).restrict T).Routes) (ht : R.Theta) :
    1 < T.card ∧ ¬ ((G.restrict B).restrict T).OddRing ∧ 12 ≤ (G.restrict B).boundary T := by
  obtain ⟨m,n,he,hc,hm,hle,_⟩ := Frame.Routes.theta_sides ht h.2.2.1
    (fun e => p.final.four_free e.lift_restrict.lift_restrict)
    (fun e => p.final.six_free e.lift_restrict.lift_restrict)
  rw [(G.restrict B).restrict_verts h.2.1] at hc
  rw [(G.restrict B).holes_restrict h.2.1] at he
  refine ⟨by rw [(G.restrict B).holes_restrict h.2.1] at hc; omega,?_,by omega⟩
  intro ring
  have := ht.1
  rw [ring.no_joints,card_empty] at this
  contradiction

theorem Fault.noThetaBlock (p : Fault G c y S f B) (tri : G.HasTri (f 14))
    (many : 3 ≤ (G.restrict B).blocks.card) (h : (G.restrict B).Block T)
    (R : ((G.restrict B).restrict T).Routes) (ht : R.Theta) : False := by
  obtain ⟨_,_,lo⟩ := p.theta_size h R ht
  have hi := p.shade.p3.block_boundary_le p.linked h
  have bound := p.holes_le
  obtain ⟨x,hx,ex⟩ : ∃ x ∈ B, f 14 ∈ G.nb x := by
    by_contra! miss
    have := p.holes_skip miss
    omega
  obtain ⟨z,U,hu,_,xu,zu,e,ez,_,dx,_⟩ := p.paired tri hx ex
  by_cases ne : T ≠ U
  · have := p.paired_size hu xu zu e ex ez
    have := p.two_bound h hu ne
    omega
  obtain rfl := not_not.mp ne
  have small : ((G.restrict B).restrict T).holes ≤ 13 := by
    rw [(G.restrict B).holes_restrict h.2.1]
    omega
  obtain ⟨u,circ,m⟩ := ThetaArm.through h.2.2.1 ht
    (fun a => p.final.four_free a.lift_restrict.lift_restrict)
    (fun a => p.final.six_free a.lift_restrict.lift_restrict) small
    (mem_inter.mpr ⟨h.2.1 xu,xu⟩)
    ((card_le_card ((G.restrict B).restrict_sub T x)).trans dx.le)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp m
  exact p.final.touch 8 (by decide) le_rfl u
    ⟨circ.size,circ.inj,fun i hi => G.restrict_sub _ _ ((G.restrict B).restrict_sub _ _ (circ.edge i hi))⟩
    ⟨i,mem_range.mp hi,_,e,_,ex,ez⟩

end Chroma.Bare
end

/- BareThetaRoot -/
section
/-! A bridge gives a distinguished initial vertex of its incident block.
The two contacts of the triangular terminal avoid every such vertex.
Their consecutive positions therefore do not wrap around the cycle. -/
namespace Chroma.Bare
open Finset OS

variable {V : Type} [DecidableEq V] {G H : Frame V} {S B T W : Finset V}
  {c y f u : ℕ → V} {x z a : V} {n : ℕ}

/-- In particular neither endpoint of any bridge can send a mark to b. -/
theorem Fault.no_b_bridge (p : Fault G c y S f B) (tri : G.HasTri (f 14))
    (br : (G.restrict B).Bridge W x z) : f 14 ∉ G.nb x := by
  intro e
  have hx := (mem_inter.mp (br.sub br.src)).2
  obtain ⟨_,U,h,big,xt,_,_,_,_,dx,_⟩ := p.paired tri hx e
  have lo := h.2.2.1.degree (by rwa [(G.restrict B).restrict_verts h.2.1])
    (mem_inter.mpr ⟨h.2.1 xt,xt⟩)
  have eq := eq_of_subset_of_card_le ((G.restrict B).restrict_sub U x) (dx.le.trans lo)
  have edge : z ∈ ((G.restrict B).restrict U).nb x := eq.symm ▸ br.edge
  exact (mem_sdiff.mp br.dst).2 (br.block_subset h xt br.src
    ((G.restrict B).restrict_mem.mp edge).2.2)

theorem Fault.no_b_singleton (p : Fault G c y S f B) (tri : G.HasTri (f 14))
    (h : (G.restrict B).Block {x}) : f 14 ∉ G.nb x := by
  intro e
  have hx := (mem_inter.mp (h.2.1 (mem_singleton_self x))).2
  obtain ⟨_,U,hu,big,xt,_⟩ := p.paired tri hx e
  rw [hu.eq_of_mem h xt (mem_singleton_self _),card_singleton] at big
  contradiction

/-- A split mark cannot use terminal b. -/
theorem Fault.b_direct (p : Fault G c y S f B) (tri : G.HasTri (f 14))
    (hz : z ∈ B) (hzx : (G.restrict B).Contact x z) {d : Label} (mark : Meets G f x z d)
    (hit : d.1 = 14 ∨ d.2 = 14) : x = z ∧ d = (14,14) := by
  have e : f 14 ∈ G.nb z := hit.elim (fun h => h ▸ mark.2.2.1) (fun h => h ▸ mark.2.2.2)
  obtain ⟨_,_,_,_,_,_,_,_,_,dx,_⟩ := p.paired tri hz e
  have eq : x = z := (hzx.resolve_right (fun h => by have := h.2.2; omega)).1
  have same := mark.2.1.mp eq
  exact ⟨eq,Prod.ext (by dsimp; omega) (by dsimp; omega)⟩

private theorem boundary_le_card (h : H.Block T) (big : 1 < T.card) :
    H.boundary T ≤ T.card := by
  rw [← H.holes_restrict h.2.1]
  have size := H.restrict_verts h.2.1
  have upper (x : V) (hx : x ∈ (H.restrict T).verts) :
      3 - ((H.restrict T).nb x).card ≤ 1 := by
    have := h.2.2.1.degree (by rwa [size]) hx
    omega
  exact (sum_le_sum upper).trans (by simp [size])

/-- Given one contact in this block, the two contacts exhaust *all*
incidences of b from B. Their edge and degree are in the original H. -/
theorem Fault.b_on_block (p : Fault G c y S f B) (tri : G.HasTri (f 14))
    (h : (G.restrict B).Block T) :
    (∀ a ∈ T, f 14 ∉ G.nb a) ∨ (9 ≤ T.card ∧
      ∃ a ∈ T, ∃ b ∈ T, b ∈ (G.restrict B).nb a ∧ ((G.restrict B).nb a).card = 2 ∧
        ∀ v ∈ B, f 14 ∈ G.nb v ↔ v = a ∨ v = b) := by
  by_cases no : ∀ a ∈ T, f 14 ∉ G.nb a
  · exact .inl no
  push Not at no
  obtain ⟨a,ha,e⟩ := no
  have sub : T ⊆ B := h.2.1.trans inter_subset_right
  obtain ⟨b,U,hu,big,au,bu,edge,eb,nb,da,_⟩ := p.paired tri (sub ha) e
  obtain rfl := h.eq_of_mem hu ha au
  refine .inr ⟨(p.paired_size h ha bu edge e eb).trans (boundary_le_card h big),
    a,ha,b,bu,G.restrict_mem.mpr ⟨sub ha,edge,sub bu⟩,da,?_⟩
  intro v hv
  have ne : v ≠ f 12 := fun eq => (mem_sdiff.mp (p.off hv)).2
    (eq.symm ▸ p.model.on_shore (by decide : 12 < board.length))
  constructor
  · intro ev
    have := G.symm ev
    rwa [nb,mem_insert,mem_insert,mem_singleton,or_iff_right ne] at this
  rintro (rfl|rfl)
  · exact e
  exact eb

private theorem rim_pair (circ : H.Circuit n u) (ha : a ∈ (range n).image u)
    (e : z ∈ H.nb a) (da : (H.nb a).card = 2) :
    ∃ i < n, ∀ t, (t = a ∨ t = z) ↔ (t = u i ∨ t = u (roll n i)) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  have h := mem_range.mp hi
  obtain ⟨j,hj,eq⟩ := roll_prev h
  have back := circ.edge j hj
  rw [eq] at back
  have adj := eq_of_subset_of_card_le
    (insert_subset (circ.edge i h) (singleton_subset_iff.mpr (H.symm back)))
    (by rw [da,card_pair (circ.no_reverse hj h (congrArg u eq))])
  rw [← adj,mem_insert,mem_singleton] at e
  rcases e with rfl|rfl
  · exact ⟨i,h,fun _ => Iff.rfl⟩
  exact ⟨j,hj,fun t => by rw [eq,or_comm]⟩

theorem Fault.b_on_ring (p : Fault G c y S f B) (tri : G.HasTri (f 14))
    (br : (G.restrict B).Bridge W x z) (h : (G.restrict B).Block T)
    (circ : (G.restrict B).Circuit n u) (cov : T = (range n).image u) (root : u 0 = x) :
    (∀ i < n, f 14 ∉ G.nb (u i)) ∨
      (9 ≤ n ∧ ∃ i, 0 < i ∧ i+1 < n ∧ ∀ j < n,
        (f 14 ∈ G.nb (u j) ↔ j = i ∨ j = i+1)) := by
  have mem (i : ℕ) (hi : i < n) : u i ∈ T := cov.symm ▸ mem_image_of_mem u (mem_range.mpr hi)
  rcases p.b_on_block tri h with no | ⟨big,a,ha,b,_,e,da,hit⟩
  · exact .inl (fun i hi => no _ (mem i hi))
  rw [cov,card_image_of_injOn circ.inj,card_range] at big
  obtain ⟨i,hi,atPos⟩ := rim_pair circ (cov ▸ ha) e da
  have positions (j : ℕ) (hj : j < n) :
      f 14 ∈ G.nb (u j) ↔ j = i ∨ j = roll n i := by
    rw [hit _ (mem_inter.mp (h.2.1 (mem j hj))).2,atPos]
    exact or_congr
      ⟨fun e => circ.inj (mem_range.mpr hj) (mem_range.mpr hi) e,congrArg u⟩
      ⟨fun e => circ.inj (mem_range.mpr hj) (mem_range.mpr (roll_lt circ.pos i)) e,congrArg u⟩
  have avoid : ¬ (0 = i ∨ 0 = roll n i) := by
    rw [← positions 0 circ.pos,root]
    exact p.no_b_bridge tri br
  have bound : i+1 < n := by
    by_contra hn
    exact avoid (.inr (by rw [roll,ite_eq_right hn]))
  rw [show roll n i = i+1 from ite_eq_left bound] at positions
  exact .inr ⟨big,i,Nat.pos_of_ne_zero (fun h => avoid (.inl h.symm)),bound,positions⟩

end Chroma.Bare
end

/- BareThetaCore -/
section
/-! Only two enumeration results enter the theta argument. In both of
them the underlying contacts are direct. -/
namespace Chroma.Bare
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S B T E : Finset V}
  {c y f : ℕ → V}

theorem Fault.theta_end (p : Fault G c y S f B)
    (eight : ∀ {u m}, ¬ Row G B f 8 0 u u m)
    (six : ∀ {u m}, Row G B f 6 8 u u m → (List.range 6).map m ∈ full)
    (d : (G.restrict B).EndBlock T E) (nr : ¬ ((G.restrict B).restrict T).OddRing)
    (R : ((G.restrict B).restrict T).Routes) (ht : R.Theta) : False := by
  have long (u : ℕ → V) (h : (G.restrict B).Pane 8 u u) : False := by
    obtain ⟨_,r⟩ := p.row (q := 0) h (.inl rfl)
    exact eight r
  obtain ⟨u,z,cu,h,e,ne,mark⟩ := ThetaArm.extract d p.shade p.linked p.bad nr R ht
    (fun a => p.final.four_free a.lift_restrict)
    (fun a => p.final.six_free a.lift_restrict) long
  obtain ⟨m,r⟩ := p.row (q := 8) h (.inr ⟨by decide,cu⟩)
  have hb := (G.restrict_mem.mp e).2.2
  obtain ⟨a,hit⟩ := p.meets hb mark
  obtain ⟨g,copy⟩ := p.draw_extra r hb ne (G.restrict_sub _ _ e) hit.1.1 hit.2.2.1
  exact ThetaArm.ban p.final (six r) hit.1.1 g copy

/-- Once theta leaves are ruled out, the capacity argument suffices for
every remaining block. -/
theorem Fault.plain_of_no_end (p : Fault G c y S f B) (tri : G.HasTri (f 14))
    (no : ∀ {T E}, (G.restrict B).EndBlock T E → ¬ ((G.restrict B).restrict T).OddRing →
      ∀ R : ((G.restrict B).restrict T).Routes, R.Theta → False)
    (h : (G.restrict B).Block T) :
    T.card = 1 ∨ ((G.restrict B).restrict T).OddRing := by
  rcases p.thin _ h with one|ring|⟨_,R,ht⟩
  · exact .inl (by rwa [(G.restrict B).restrict_verts h.2.1] at one)
  · exact .inr ring
  obtain ⟨big,nr,_⟩ := p.theta_size h R ht
  have many := p.three_blocks h big (fun _ d => no d nr R ht)
  exact (p.noThetaBlock tri many h R ht).elim

end Chroma.Bare
end

/- BareTheta -/
section
namespace Chroma.Bare
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S B T E : Finset V}
  {c y f : ℕ → V}

theorem Fault.noTheta (p : Fault G c y S f B) (d : (G.restrict B).EndBlock T E)
    (nr : ¬ ((G.restrict B).restrict T).OddRing)
    (R : ((G.restrict B).restrict T).Routes) (ht : R.Theta) : False :=
  p.theta_end (fun r => p.no_eight r) (fun r => p.six_oct r) d nr R ht

theorem Fault.plain_blocks (p : Fault G c y S f B) (tri : G.HasTri (f 14))
    (h : (G.restrict B).Block T) :
    T.card = 1 ∨ ((G.restrict B).restrict T).OddRing :=
  p.plain_of_no_end tri (fun d nr => p.noTheta d nr) h

theorem Fault.no_theta_at_b (p : Fault G c y S f B) (tri : G.HasTri (f 14))
    (h : (G.restrict B).Block T) (R : ((G.restrict B).restrict T).Routes)
    (ht : R.Theta) : False := by
  obtain ⟨big,nr,_⟩ := p.theta_size h R ht
  exact (p.plain_blocks tri h).elim big.ne' nr

end Chroma.Bare
end

/- BareEnds -/
section
namespace Chroma.Bare
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S B : Finset V} {c y f : ℕ → V}

/-- The only terminal rings are triangles, with one fully marked ring or
two disjoint partially marked rings. -/
theorem Fault.triEnds (p : Fault G c y S f B) : TriEnds G B f := by
  rcases p.ends with ⟨T,E,e,o,R,h⟩|⟨u,w,m,r⟩|⟨u,w,m,r⟩|⟨u,w,m,r⟩|t
  · exact (p.noTheta e o R h).elim
  · exact (p.no_eight r).elim
  · exact (p.no_five r).elim
  · exact (p.no_seven r).elim
  exact t

end Chroma.Bare
end

/- BareContacts -/
section
namespace Chroma.Bare
open Finset

namespace LeafRead

variable {V : Type} [DecidableEq V] {G : Frame V} {S B A D : Finset V}
  {c y f u w : ℕ → V} {m : ℕ → Label} {k i a b j l : ℕ}

/-- Keep the contact vertex to distinguish a pair used by one leaf from
the same pair used by another. -/
def PairIn (G : Frame V) (c y : ℕ → V) (A : Finset V) (j l : ℕ) : Prop :=
  ∃ x ∈ A, x ∉ (range 8).image c ∧ x ∈ G.nb (y j) ∧ x ∈ G.nb (y l)

def Hits (G : Frame V) (c y : ℕ → V) (A : Finset V) : Prop :=
  PairIn G c y A 1 2 ∨ PairIn G c y A 1 5 ∨ PairIn G c y A 4 5

def Five (G : Frame V) (y : ℕ → V) (A : Finset V) : Prop :=
  Hot G y 5 ∧ ∃ x ∈ A, x ∈ G.nb (y 5) ∧ G.HasTri x

def Readout (G : Frame V) (c y : ℕ → V) (A : Finset V) : Prop :=
  Hits G c y A ∨ Hot G y 1 ∨ Hot G y 2 ∨ Hot G y 4 ∨
    (y 3 ∈ A ∧ G.HasTri (y 3)) ∨ Five G y A

theorem PairIn.mate (h : PairIn G c y A j l) (ne : j ≠ l) : Mate G c y j l := by
  obtain ⟨x,_,hn,hx,hy⟩ := h
  exact ⟨ne,x,hn,hx,hy⟩

theorem PairIn.once (h : PairIn G c y A j l) (g : PairIn G c y D j l)
    (base : Base G c y) (fin : Final G) (apart : Disjoint A D)
    (hj : j < 8) (hl : l < 8) (ne : j ≠ l) : False := by
  obtain ⟨x,hx,_,xj,xl⟩ := h
  obtain ⟨z,hz,_,zj,zl⟩ := g
  have eq := base.mate_unique fin hj hl ne xj xl zj zl
  exact disjoint_left.mp apart hx (eq.symm ▸ hz)

theorem Hits.some (h : Hits G c y A) :
    Mate G c y 1 2 ∨ Mate G c y 1 5 ∨ Mate G c y 4 5 := by
  rcases h with h|h|h
  · exact .inl (h.mate (by decide))
  · exact .inr (.inl (h.mate (by decide)))
  exact .inr (.inr (h.mate (by decide)))

theorem Hits.both (h : Hits G c y A) (g : Hits G c y D)
    (base : Base G c y) (fin : Final G) (apart : Disjoint A D) :
    Mate G c y 1 2 ∧ Mate G c y 4 5 := by
  have a (e : Mate G c y 1 2) (f : Mate G c y 1 5) : False :=
    (by decide : (2 : ℕ) ≠ 5) (base.matching fin (by decide) (by decide) (by decide) e f)
  have b (e : Mate G c y 4 5) (f : Mate G c y 1 5) : False :=
    (by decide : (4 : ℕ) ≠ 1) (base.matching fin (by decide) (by decide) (by decide) e.symm f.symm)
  rcases h with h|h|h <;> rcases g with g|g|g
  · exact (h.once g base fin apart (by decide) (by decide) (by decide)).elim
  · exact (a (h.mate (by decide)) (g.mate (by decide))).elim
  · exact ⟨h.mate (by decide),g.mate (by decide)⟩
  · exact (a (g.mate (by decide)) (h.mate (by decide))).elim
  · exact (h.once g base fin apart (by decide) (by decide) (by decide)).elim
  · exact (b (g.mate (by decide)) (h.mate (by decide))).elim
  · exact ⟨g.mate (by decide),h.mate (by decide)⟩
  · exact (b (h.mate (by decide)) (g.mate (by decide))).elim
  exact (h.once g base fin apart (by decide) (by decide) (by decide)).elim

theorem off_cycle (p : Fault G c y S f B) {x : V} (hx : x ∈ B) :
    x ∉ (range 8).image c := by
  intro h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact p.fresh_board hx i ((mem_range.mp hi).trans_le (by decide)) (p.main i (mem_range.mp hi)).symm

theorem pair (p : Fault G c y S f B) (r : Row G B f k 3 u w m)
    (hi : i < k) (d : m i = (a,b)) (ea : f a = y j) (eb : f b = y l) :
    PairIn G c y ((range k).image w) j l := by
  have h := r.mark i hi
  rw [d] at h
  have hx := (mem_inter.mp (r.pane.w_mem hi)).2
  refine ⟨w i,mem_image_of_mem w (mem_range.mpr hi),off_cycle p hx,?_,?_⟩
  · rw [← ea]
    exact G.symm h.2.2.1
  rw [← eb]
  exact G.symm h.2.2.2

theorem single (r : Row G B f k 3 u w m) (hi : i < k) (d : m i = (a,a)) :
    f a ∈ G.nb (w i) ∧ (G.restrict B).HasTri (w i) := by
  have h := r.mark i hi
  rw [d] at h
  obtain ⟨le,ring⟩ := r.ring.resolve_left (by decide)
  refine ⟨h.2.2.1,?_⟩
  rw [← h.2.1.mpr rfl]
  exact ring.tri_at (hi.trans_le le)

theorem lift {x : V} (h : (G.restrict B).HasTri x) : G.HasTri x := by
  obtain ⟨z,hz,t,ht,zt⟩ := h
  exact ⟨_,G.restrict_sub B _ hz,_,G.restrict_sub B _ ht,G.restrict_sub B _ zt⟩

theorem single_hot (p : Fault G c y S f B) (r : Row G B f k 3 u w m)
    (hi : i < k) (d : m i = (a,a)) (ea : f a = y j) :
    Hot G y j ∧ ∃ x ∈ (range k).image w, x ∈ G.nb (y j) ∧ G.HasTri x := by
  obtain ⟨he,tri⟩ := single r hi d
  have adj : w i ∈ G.nb (y j) := ea ▸ G.symm he
  have h := lift tri
  refine ⟨⟨?_,w i,adj,h⟩,w i,mem_image_of_mem w (mem_range.mpr hi),adj,h⟩
  intro ht
  obtain ⟨x,hx,z,hz,xz⟩ := tri
  have ha := Draw.port_lt ((show Meets G f (u i) (w i) (a,a) from d ▸ r.mark i hi).1.1)
  have bad := Fan.triangle_neighbours p.final (G.restrict_sub B _ hx) (G.restrict_sub B _ hz)
    (G.restrict_sub B _ xz) he (ea.symm ▸ ht)
  rcases bad with e|e
  · exact p.fresh_board (G.restrict_mem.mp hx).2.2 a ha e.symm
  exact p.fresh_board (G.restrict_mem.mp hz).2.2 a ha e.symm

theorem single_three (p : Fault G c y S f B) (r : Row G B f k 3 u w m)
    (hi : i < k) (d : m i = (3,3)) :
    y 3 ∈ (range k).image w ∧ G.HasTri (y 3) := by
  obtain ⟨he,tri⟩ := single r hi d
  rw [p.main 3 (by decide)] at he
  have eq := p.naked.1.unique 3 (by decide) (w i) (G.symm he)
    (off_cycle p (mem_inter.mp (r.pane.w_mem hi)).2)
  rw [← eq]
  exact ⟨mem_image_of_mem w (mem_range.mpr hi),lift tri⟩

end LeafRead
end Chroma.Bare
end

/- BareOne -/
section
namespace Chroma.Bare
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S B A D : Finset V}
  {c y f u w : ℕ → V} {m : ℕ → Label}

namespace LeafRead

/-- Each of the 44 two-site possibilities contains one useful record.
In particular the second record at a 0 or 6 attachment already suffices. -/
theorem witness (h : (m 0,m 1) ∈ halves ∨ (m 1,m 0) ∈ halves) :
    ∃ i < 2, m i = (8,9) ∨ m i = (8,11) ∨ m i = (10,11) ∨ m i = (8,8) ∨
      m i = (9,9) ∨ m i = (10,10) ∨ m i = (3,3) ∨ m i = (11,11) := by
  have check : ∀ e ∈ halves, ∃ d ∈ [e.1,e.2], d = (8,9) ∨ d = (8,11) ∨ d = (10,11) ∨
      d = (8,8) ∨ d = (9,9) ∨ d = (10,10) ∨ d = (3,3) ∨ d = (11,11) := by decide +kernel
  rcases h with h|h
  · obtain ⟨d,hd,hit⟩ := check _ h
    change d ∈ [m 0,m 1] at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact ⟨0,by decide,hit⟩
    exact ⟨1,by decide,hit⟩
  obtain ⟨d,hd,hit⟩ := check _ h
  change d ∈ [m 1,m 0] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact ⟨1,by decide,hit⟩
  exact ⟨0,by decide,hit⟩

theorem half (p : Fault G c y S f B) (r : Row G B f 2 3 u w m)
    (h : (m 0,m 1) ∈ halves ∨ (m 1,m 0) ∈ halves) :
    Readout G c y ((range 2).image w) := by
  obtain ⟨i,hi,hit⟩ := witness h
  obtain ⟨e₁,e₂,e₄,e₅,_⟩ := p.root
  rcases hit with d|d|d|d|d|d|d|d
  · exact .inl (.inl (pair p r hi d e₁ e₂))
  · exact .inl (.inr (.inl (pair p r hi d e₁ e₅)))
  · exact .inl (.inr (.inr (pair p r hi d e₄ e₅)))
  · exact .inr (.inl (single_hot p r hi d e₁).1)
  · exact .inr (.inr (.inl (single_hot p r hi d e₂).1))
  · exact .inr (.inr (.inr (.inl (single_hot p r hi d e₄).1)))
  · exact .inr (.inr (.inr (.inr (.inl (single_three p r hi d)))))
  exact .inr (.inr (.inr (.inr (.inr (single_hot p r hi d e₅)))))

theorem whole (p : Fault G c y S f B) (r : Row G B f 3 3 u w m)
    (first : (8,9) ∈ [m 0,m 1,m 2]) (second : (10,11) ∈ [m 0,m 1,m 2]) :
    Mate G c y 1 2 ∧ Mate G c y 4 5 := by
  have find (d : Label) (h : d ∈ [m 0,m 1,m 2]) : ∃ i < 3, m i = d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h
    · exact ⟨0,by decide,h.symm⟩
    · exact ⟨1,by decide,h.symm⟩
    exact ⟨2,by decide,h.symm⟩
  obtain ⟨i,hi,di⟩ := find _ first
  obtain ⟨j,hj,dj⟩ := find _ second
  obtain ⟨e₁,e₂,e₄,e₅,_⟩ := p.root
  exact ⟨(pair p r hi di e₁ e₂).mate (by decide),(pair p r hj dj e₄ e₅).mate (by decide)⟩

theorem Readout.cold (h : Readout G c y A)
    (cold : ∀ i < 8, ¬ Hot G y i) : Hits G c y A ∨ y 3 ∈ A := by
  rcases h with h|h|h|h|h|h
  · exact .inl h
  · exact (cold 1 (by decide) h).elim
  · exact (cold 2 (by decide) h).elim
  · exact (cold 4 (by decide) h).elim
  · exact .inr h.1
  exact (cold 5 (by decide) h.1).elim

theorem Readout.opposite (h : Readout G c y A) (pl : Plain G y 3)
    (cold₁ : ¬ Hot G y 1) (cold₂ : ¬ Hot G y 2) (cold₄ : ¬ Hot G y 4) :
    Hits G c y A ∨ Five G y A := by
  rcases h with h|h|h|h|h|h
  · exact .inl h
  · exact (cold₁ h).elim
  · exact (cold₂ h).elim
  · exact (cold₄ h).elim
  · exact (pl h.2).elim
  exact .inr h

/-- Two disjoint leaves can neither both use the third spoke directly
nor both supply a triangular neighbour to the fifth spoke. -/
theorem rules (h : Readout G c y A) (g : Readout G c y D) (apart : Disjoint A D)
    (base : Base G c y) (fin : Final G)
    (max5 : Hot G y 5 → ∀ {a b : V}, a ∈ G.nb (y 5) → G.HasTri a →
      b ∈ G.nb (y 5) → G.HasTri b → a = b)
    (hot : Hot G y 7 → Mate G c y 1 2 ∧ Mate G c y 4 5) : Rules G c y := by
  refine ⟨?_,?_,?_,hot⟩
  · intro cold
    rcases h.cold cold with e|e
    · exact e.some
    rcases g.cold cold with f|f
    · exact f.some
    exact (disjoint_left.mp apart e f).elim
  · intro pl allowed
    have hit {Z : Finset V} (e : Readout G c y Z) : Hits G c y Z := by
      refine (e.opposite pl ?_ ?_ ?_).resolve_right ?_
      · exact fun t => (by decide : ¬ ((1 : ℕ) = 0 ∨ 1 = 3 ∨ 1 = 7)) (allowed 1 (by decide) t)
      · exact fun t => (by decide : ¬ ((2 : ℕ) = 0 ∨ 2 = 3 ∨ 2 = 7)) (allowed 2 (by decide) t)
      · exact fun t => (by decide : ¬ ((4 : ℕ) = 0 ∨ 4 = 3 ∨ 4 = 7)) (allowed 4 (by decide) t)
      exact fun t => (by decide : ¬ ((5 : ℕ) = 0 ∨ 5 = 3 ∨ 5 = 7)) (allowed 5 (by decide) t.1)
    exact (hit h).both (hit g) base fin apart
  intro pl allowed
  have n₁ : ¬ Hot G y 1 := fun t =>
    (by decide : ¬ ((1 : ℕ) = 0 ∨ 1 = 5 ∨ 1 = 7)) (allowed 1 (by decide) t)
  have n₂ : ¬ Hot G y 2 := fun t =>
    (by decide : ¬ ((2 : ℕ) = 0 ∨ 2 = 5 ∨ 2 = 7)) (allowed 2 (by decide) t)
  have n₄ : ¬ Hot G y 4 := fun t =>
    (by decide : ¬ ((4 : ℕ) = 0 ∨ 4 = 5 ∨ 4 = 7)) (allowed 4 (by decide) t)
  rcases h.opposite pl n₁ n₂ n₄ with e|⟨ht,x,hx,ex,tx⟩
  · exact e.some
  rcases g.opposite pl n₁ n₂ n₄ with e|⟨_,z,hz,ez,tz⟩
  · exact e.some
  exact (disjoint_left.mp apart hx ((max5 ht ex tx ez tz).symm ▸ hz)).elim

end LeafRead

theorem Fault.rules_of_tables (p : Fault G c y S f B) (e : TriEnds G B f)
    (half : ∀ {u w m}, Row G B f 2 3 u w m → (m 0,m 1) ∈ halves ∨ (m 1,m 0) ∈ halves)
    (whole : ∀ {u w m}, Row G B f 3 3 u w m →
      (8,9) ∈ [m 0,m 1,m 2] ∧ (10,11) ∈ [m 0,m 1,m 2])
    (max5 : Hot G y 5 → ∀ {a b : V}, a ∈ G.nb (y 5) → G.HasTri a →
      b ∈ G.nb (y 5) → G.HasTri b → a = b)
    (hot : Hot G y 7 → Mate G c y 1 2 ∧ Mate G c y 4 5) : Rules G c y := by
  rcases e with ⟨u,w,m,r⟩|⟨u,w,m,v,z,n,r,s,hd⟩
  · have both := LeafRead.whole p r (whole r).1 (whole r).2
    exact ⟨fun _ => .inl both.1,fun _ _ => both,fun _ _ => .inl both.1,fun _ => both⟩
  have sub : range 2 ⊆ range 3 := range_mono (by decide)
  have apart := r.pane.w_disjoint s.pane (hd.mono (image_mono (f := u) sub) (image_mono (f := v) sub))
  exact LeafRead.rules (LeafRead.half p r (half r)) (LeafRead.half p s (half s))
    apart p.naked.1 p.final max5 hot

end Chroma.Bare
end

/- BareDouble -/
section
namespace Chroma.Bare
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S B : Finset V}
  {c y f : ℕ → V} {x z : V}

/-- The two shared board contacts alone force both pairs. The rest of
the rooted configuration is unnecessary once these witnesses are known. -/
theorem Fault.double_mates (p : Fault G c y S f B)
    (hx : x ∈ B) (ex : f 8 ∈ G.nb x) (ex' : f 9 ∈ G.nb x)
    (hz : z ∈ B) (ez : f 10 ∈ G.nb z) (ez' : f 11 ∈ G.nb z) :
    Mate G c y 1 2 ∧ Mate G c y 4 5 := by
  obtain ⟨h₁,h₂,h₄,h₅,_⟩ := p.root
  rw [h₁] at ex
  rw [h₂] at ex'
  rw [h₄] at ez
  rw [h₅] at ez'
  exact ⟨⟨by decide,x,LeafRead.off_cycle p hx,G.symm ex,G.symm ex'⟩,
    ⟨by decide,z,LeafRead.off_cycle p hz,G.symm ez,G.symm ez'⟩⟩

end Chroma.Bare
end

/- BareReadTables -/
section
namespace Chroma.Bare
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S B : Finset V} {c y f : ℕ → V}

theorem Fault.rules_of_max_five (p : Fault G c y S f B) (e : TriEnds G B f)
    (max5 : Hot G y 5 → ∀ {a b : V}, a ∈ G.nb (y 5) → G.HasTri a →
      b ∈ G.nb (y 5) → G.HasTri b → a = b)
    (hot : Hot G y 7 → Mate G c y 1 2 ∧ Mate G c y 4 5) : Rules G c y :=
  p.rules_of_tables e (fun r => p.half_table r)
    (fun r => ⟨(p.whole_table r).1,(p.whole_table r).2.1⟩) max5 hot

end Chroma.Bare
end

/- BareHotCore -/
section
namespace Chroma.Bare
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {B S : Finset V}
  {f c y u w v z : ℕ → V} {m n : ℕ → Label} {k : ℕ}

theorem Stage.hot_ports (p : Stage G c y S f) (h : Hot G y 7) :
    G.HasTri (f 13) ∨ G.HasTri (f 14) := by
  have a := p.z_info (t := 13) (by decide) (by decide +kernel)
  have b := p.z_info (t := 14) (by decide) (by decide +kernel)
  have ne : f 13 ≠ f 14 := fun eq => (by decide : (13 : ℕ) ≠ 14)
    (p.layout.inj _ (by decide +kernel) _ (by decide +kernel) eq)
  obtain ⟨x,hx,t⟩ := h.2
  rw [Board.SmallCore.full a.1 b.1 (G.symm (p.naked.1.spoke 7 (by decide))) ne a.2 b.2,
    mem_insert,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact .inl t
  · exact .inr t
  exact (p.final.touch 8 (by decide) le_rfl c p.naked.1.toCircuit ⟨7,by decide,t⟩).elim

/-- The two Z labels may be exchanged without altering the octagon,
the bad component or its labelling on the other ports. -/
theorem Fault.swap_ports (p : Fault G c y S f B) :
    Fault G c y S (f ∘ changePort false true) B := by
  refine ⟨⟨p.final,p.naked,p.sub,(p.change false true).model,?_,p.root⟩,p.off,
    p.nonempty,p.linked,p.bad,p.exit⟩
  intro i hi
  have lt : i < 13 := by omega
  rw [Function.comp_apply,changePort,ite_eq_left lt]
  exact p.main i hi

theorem Fault.orient_hot (p : Fault G c y S f B) (h : Hot G y 7) :
    ∃ f', Fault G c y S f' B ∧ G.HasTri (f' 14) := by
  rcases p.hot_ports h with a|b
  · exact ⟨_,p.swap_ports,a⟩
  exact ⟨_,p,b⟩

/-- The triangular port cannot occur in a triangular row. -/
theorem Fault.mark_le (p : Fault G c y S f B) (tri : G.HasTri (f 14))
    (r : Row G B f k 3 u w m) (i : ℕ) (hi : i < k) : (m i).2 ≤ 13 := by
  have top : board.length = 15 := rfl
  have t := Draw.port_lt (r.mark i hi).1.2.1
  have ne : (m i).2 ≠ 14 := fun eq => p.cold r hi 14 (by decide) (.inr eq) tri
  omega

theorem Fault.active_either (p : Fault G c y S f B) (tri : G.HasTri (f 14))
    (r : Row G B f 2 3 u w m) (s : Row G B f 2 3 v z n)
    (un : (∀ i < 2, (m i).2 < 13) → (∀ i < 2, (n i).2 < 13) → False) :
    (∃ i < 2, (m i).2 = 13) ∨ ∃ i < 2, (n i).2 = 13 := by
  by_contra! h
  exact un (fun i hi => lt_of_le_of_ne (p.mark_le tri r i hi) (h.1 i hi))
    (fun i hi => lt_of_le_of_ne (p.mark_le tri s i hi) (h.2 i hi))

/-- Every bad component receives a mark at port 13 once the triangular
port has been oriented to label 14. -/
theorem Fault.active_of_ends (p : Fault G c y S f B) (tri : G.HasTri (f 14))
    (ends : TriEnds G B f)
    (whole : ∀ {u w m}, Row G B f 3 3 u w m →
      (13,13) ∈ [m 0,m 1,m 2] ∨ (14,14) ∈ [m 0,m 1,m 2])
    (half : ∀ {u w m}, Row G B f 2 3 u w m →
      (m 0,m 1) ∈ halves ∨ (m 1,m 0) ∈ halves) :
    (∃ x ∈ B, f 13 ∈ G.nb x) ∧ ¬ G.HasTri (f 13) := by
  have use_mark {u w m k i} (r : Row G B f k 3 u w m) (hi : i < k)
      (eq : (m i).2 = 13) : (∃ x ∈ B, f 13 ∈ G.nb x) ∧ ¬ G.HasTri (f 13) := by
    have e := (r.mark i hi).2.2.2
    rw [eq] at e
    exact ⟨⟨_,Draw.in_B r (Draw.reach_w hi),e⟩,p.cold r hi 13 (by decide) (.inr eq)⟩
  rcases ends with ⟨u,w,m,r⟩|⟨u,w,m,v,z,n,r,s,d⟩
  · have find {t : ℕ} (hit : (t,t) ∈ [m 0,m 1,m 2]) : ∃ i < 3, (m i).2 = t := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
      rcases hit with eq|eq|eq
      · exact ⟨0,by decide,congrArg Prod.snd eq.symm⟩
      · exact ⟨1,by decide,congrArg Prod.snd eq.symm⟩
      exact ⟨2,by decide,congrArg Prod.snd eq.symm⟩
    rcases whole r with hit|hit
    · obtain ⟨_,hi,eq⟩ := find hit
      exact use_mark r hi eq
    obtain ⟨_,hi,eq⟩ := find hit
    exact (p.cold r hi 14 (by decide) (.inr eq) tri).elim
  rcases p.active_either tri r s (fun a b =>
      p.no_neutral_duo_of_tables r s d a b (half r) (half s)) with ⟨_,hi,eq⟩|⟨_,hi,eq⟩
  · exact use_mark r hi eq
  exact use_mark s hi eq

/-- The region for a rotated octagon may have its own bad component. -/
theorem Base.hot_unique_of_cold (b : Base G c y) (H : Final G)
    (cold : ∀ {c' y' S' f' B'}, Fault G c' y' S' f' B' →
      ¬ G.HasTri (f' 13) ∨ ¬ G.HasTri (f' 14))
    {i : ℕ} (hi : i < 8) (pl : Plain G y i)
    {a b' : V} (ha : a ∈ G.nb (y i)) (ta : G.HasTri a)
    (hb : b' ∈ G.nb (y i)) (tb : G.HasTri b') : a = b' := by
  have center : add (i+1) 7 = i := by unfold add; omega
  have eq : Spin y i 7 = y i := congrArg y center
  have n : Naked G (Spin c i) (Spin y i) := ⟨b.spin i,by unfold Plain; rw [eq]; exact pl⟩
  obtain ⟨S',g,B',p⟩ := n.fault H
  have main : ¬ G.HasTri (Spin c i 7) :=
    fun t => H.touch 8 (by decide) le_rfl _ n.1.toCircuit ⟨7,by decide,t⟩
  have pick {t : ℕ} (lo : 13 ≤ t) (up : t < board.length)
      (nt : ¬ G.HasTri (g t)) : a = b' := by
    have h := p.z_info lo up
    rw [← eq] at ha hb
    exact two_plain h.1 nt (G.symm (n.1.spoke 7 (by decide))) main h.2 ha ta hb tb
  rcases cold p with h|h
  · exact pick (by decide) (by decide +kernel) h
  exact pick (by decide) (by decide +kernel) h

end Chroma.Bare
end

/- BareActive -/
section
namespace Chroma.Bare
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {B S : Finset V}
  {f c y u w v z : ℕ → V} {m n : ℕ → Label}

/-- Two disjoint open triangular rows cannot both avoid the Z ports. -/
theorem Fault.no_neutral_duo (p : Fault G c y S f B)
    (r : Row G B f 2 3 u w m) (s : Row G B f 2 3 v z n)
    (d : Disjoint ((range 3).image u) ((range 3).image v))
    (n₁ : ∀ i < 2, (m i).2 < 13) (n₂ : ∀ i < 2, (n i).2 < 13) : False :=
  p.no_neutral_duo_of_tables r s d n₁ n₂ (p.half_table r) (p.half_table s)

theorem Fault.active_dichotomy (p : Fault G c y S f B) (tri : G.HasTri (f 14))
    (r : Row G B f 2 3 u w m) (s : Row G B f 2 3 v z n)
    (d : Disjoint ((range 3).image u) ((range 3).image v)) :
    (∃ i < 2, (m i).2 = 13) ∨ ∃ i < 2, (n i).2 = 13 :=
  p.active_either tri r s (p.no_neutral_duo r s d)

/-- One of two disjoint triangular leaves uses a real neighbour of port 13. -/
theorem Fault.active_in_pair (p : Fault G c y S f B) (tri : G.HasTri (f 14))
    (r : Row G B f 2 3 u w m) (s : Row G B f 2 3 v z n)
    (d : Disjoint ((range 3).image u) ((range 3).image v)) :
    (∃ i < 2, f 13 ∈ G.nb (w i)) ∨ ∃ i < 2, f 13 ∈ G.nb (z i) := by
  rcases p.active_dichotomy tri r s d with ⟨i,hi,eq⟩|⟨i,hi,eq⟩
  · exact .inl ⟨i,hi,eq ▸ (r.mark i hi).2.2.2⟩
  exact .inr ⟨i,hi,eq ▸ (s.mark i hi).2.2.2⟩

variable {x a b : V}

/-- The parent contact and any distinct contact exhaust the positions
at port 13 other than its neighbour on the board. -/
theorem Fault.active_subset (p : Fault G c y S f B)
    (hx : x ∈ B) (ex : f 13 ∈ G.nb x) (ha : a ∈ B) (ea : f 13 ∈ G.nb a) (na : a ≠ x)
    (hb : b ∈ B) (eb : f 13 ∈ G.nb b) : b = x ∨ b = a := by
  have e : f 12 ∈ G.nb (f 13) := (p.layout.edge 13 (by decide +kernel)
    12 (by decide +kernel)).2
  have back := G.symm eb
  have lt : 12 < board.length := by decide +kernel
  rw [Board.SmallCore.full (G.symm ex) (G.symm ea) e na.symm
    (p.fresh_board hx _ lt) (p.fresh_board ha _ lt),mem_insert,mem_insert,mem_singleton] at back
  exact back.imp_right (fun h => h.resolve_right (p.fresh_board hb _ lt))

theorem Fault.other_active (p : Fault G c y S f B)
    (hx : x ∈ B) (ex : f 13 ∈ G.nb x) (ha : a ∈ B) (ea : f 13 ∈ G.nb a) (na : a ≠ x)
    (hb : b ∈ B) (eb : f 13 ∈ G.nb b) (nb : b ≠ x) : a = b :=
  ((p.active_subset hx ex ha ea na hb eb).resolve_left nb).symm

/-- A subtree avoiding the parent contact has at most one further
contact at port 13. This bound holds for an arbitrary subset. -/
theorem Fault.tail_active (p : Fault G c y S f B)
    (hx : x ∈ B) (ex : f 13 ∈ G.nb x) {D : Finset V} (sub : D ⊆ B) (off : x ∉ D) :
    (G.nb (f 13) ∩ D).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro a b ha hb
  obtain ⟨ea,da⟩ := mem_inter.mp ha
  obtain ⟨eb,db⟩ := mem_inter.mp hb
  exact p.other_active hx ex (sub da) (G.symm ea) (fun e => off (e ▸ da))
    (sub db) (G.symm eb) (fun e => off (e ▸ db))

end Chroma.Bare
end

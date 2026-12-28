import Conjectures.ArxivProblems.FourHomogeneous.Part04
import Conjectures.ArxivProblems.FourHomogeneous.Part06
import Conjectures.ArxivProblems.FourHomogeneous.Part09
import Conjectures.ArxivProblems.FourHomogeneous.Part10
import Conjectures.ArxivProblems.FourHomogeneous.Part15
import Conjectures.ArxivProblems.FourHomogeneous.Part17
import Conjectures.ArxivProblems.FourHomogeneous.Part19

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- LawDouble -/
section
namespace Chroma.Law.Net
open Finset OS
variable {X J : Type} [DecidableEq X] [DecidableEq J] {A : Net X J}
  {v : ℕ → X} {r : ℕ → J}

theorem Belt.pair_cases (h : A.Belt 2 v r)
    (he : ∀ x ∈ A.pts, ∃ j ∈ A.touch x, A.isM j = true ∨ (A.line j).card = 1) :
    A.Smooth 2 v r ∨ A.Break ((range 2).image v) := by
  have pts (i : ℕ) (hi : i < 2) : (range 2).image v = {v i,v (roll 2 i)} := by
    rw [show range 2 = {0,1} by decide,image_insert,image_singleton]
    interval_cases i
    · rfl
    exact Finset.insert_comm (v 0) (v 1) (∅ : Finset X)
  have pair (i : ℕ) (hi : i < 2) :
      A.PairAt ((range 2).image v) (r i) (v i) (v (roll 2 i)) := by
    refine ⟨h.mem _ hi,h.step_ne hi,?_⟩
    rw [pts i hi]
    exact inter_eq_right.mpr (insert_subset (h.left i hi)
      (singleton_subset_iff.mpr (h.right i hi)))
  by_cases all : ∀ i < 2, ∃ j, A.Alone ((range 2).image v) j (v i)
  · exact .inl ⟨pair,all⟩
  push Not at all
  obtain ⟨i,hi,hf⟩ := all
  have hx : v i ∈ (range 2).image v := mem_image_of_mem _ (mem_range.mpr hi)
  have hy : v (roll 2 i) ∈ (range 2).image v :=
    mem_image_of_mem _ (mem_range.mpr (h.after hi))
  obtain ⟨j,hj,hk⟩ := he _ (h.at_pt hi)
  obtain ⟨hr,hxj⟩ := mem_filter.mp hj
  have hyj : v (roll 2 i) ∈ A.line j := by
    by_contra hn
    apply hf j
    refine ⟨hr,Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxj,hx⟩))⟩
    intro x hx'
    obtain ⟨h1,h2⟩ := mem_inter.mp hx'
    rw [pts i hi,mem_insert,mem_singleton] at h2
    exact mem_singleton.mpr (h2.resolve_right (fun e => hn (e ▸ h1)))
  have sub : ({v i,v (roll 2 i)} : Finset X) ⊆ A.line j :=
    insert_subset hxj (singleton_subset_iff.mpr hyj)
  have hm : A.isM j = true := hk.resolve_right (by
    intro hc
    have le := card_le_card sub
    simp [h.step_ne hi,hc] at le)
  have ho : A.isM (r i) = false := by
    interval_cases i
    · exact h.two_I.1
    exact h.two_I.2
  refine .inr ⟨_,hx,_,hy,hf,r i,pair i hi,.inr ⟨j,⟨hr,h.step_ne hi,?_⟩,?_⟩⟩
  · rw [pts i hi]
    exact inter_eq_right.mpr sub
  simp [hm,ho]

end Chroma.Law.Net
end

/- LawSlack -/
section
namespace Chroma.Law.Net
open Finset OS
variable {X J : Type} [DecidableEq X] [DecidableEq J] {A : Net X J} {n i k a b : ℕ}
    {v : ℕ → X} {r : ℕ → J} {j t : J} {q : Option (X ⊕ J)}

def Separate (A : Net X J) (n : ℕ) (v : ℕ → X) (r : ℕ → J) : Prop :=
  ∀ {i j a q k t b w}, A.Tail n v r i j a q → A.Tail n v r k t b w → j ≠ t →
    bowLen q = 2 ∧ ShortGap (2*n) (2*i) a

namespace Belt
variable (h : A.Belt n v r)
include h

theorem side_spare (hi : i < n) (hk : k < n)
    (hl : i ≠ k) (hr : i ≠ roll n k) (hx : v i ∈ A.line (r k)) :
    A.Spare n v r i (r k) := by
  refine ⟨hi,h.mem k hk,hx,?_⟩
  intro l ht eq
  have e := h.rinj (mem_range.mpr ht) (mem_range.mpr hk) eq
  exact e.symm ▸ (show k ≠ i ∧ roll n k ≠ i from ⟨hl.symm,hr.symm⟩)

theorem side_unique (hk : k < n) (p : A.Spare n v r i (r k))
    (p' : A.Spare n v r a (r k)) : i = a := by
  have C : ({v k,v (roll n k),v i} : Finset X) = A.line (r k) := by
    apply eq_of_subset_of_card_le (insert_subset (h.left k hk)
      (insert_subset (h.right k hk) (singleton_subset_iff.mpr p.mem)))
    obtain ⟨hl,hr⟩ := p.off k hk rfl
    have h1 : v k ≠ v i :=
      fun e => hl (h.xinj (mem_range.mpr hk) (mem_range.mpr p.index) e)
    have h2 : v (roll n k) ≠ v i :=
      fun e => hr (h.xinj (mem_range.mpr (h.after hk)) (mem_range.mpr p.index) e)
    simpa [h1,h2,h.step_ne hk] using (A.small _ (h.mem k hk)).2
  have he := p'.mem
  rw [← C,mem_insert,mem_insert,mem_singleton] at he
  obtain ⟨hl,hr⟩ := p'.off k hk rfl
  rcases he with e|e|e
  · exact (hl (h.xinj (mem_range.mpr hk) (mem_range.mpr p'.index) e.symm)).elim
  · exact (hr (h.xinj (mem_range.mpr (h.after hk)) (mem_range.mpr p'.index) e.symm)).elim
  exact h.xinj (mem_range.mpr p.index) (mem_range.mpr p'.index) e.symm

theorem pair_from (hk : k < n)
    (hu : ∀ a < n, a ≠ k → a ≠ roll n k → ¬ A.Spare n v r a (r k)) :
    A.PairAt ((range n).image v) (r k) (v k) (v (roll n k)) := by
  refine ⟨h.mem k hk,h.step_ne hk,Subset.antisymm ?_ ?_⟩
  · intro y hy
    obtain ⟨he,ht⟩ := mem_inter.mp hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    by_cases hn : a = k
    · exact mem_insert.mpr (.inl (congrArg v hn))
    by_cases ho : a = roll n k
    · exact mem_insert.mpr (.inr (mem_singleton.mpr (congrArg v ho)))
    exact (hu a (mem_range.mp ha) hn ho (h.side_spare (mem_range.mp ha) hk hn ho he)).elim
  exact insert_subset (mem_inter.mpr ⟨h.left k hk,mem_image_of_mem _ (mem_range.mpr hk)⟩)
    (singleton_subset_iff.mpr (mem_inter.mpr
       ⟨h.right k hk,mem_image_of_mem _ (mem_range.mpr (h.after hk))⟩))

theorem free_adjacent (hi : i < n)
    (hf : A.Free ((range n).image v) (v i))
    (hp : A.PairAt ((range n).image v) (r i) (v i) (v (roll n i)))
    (hn : ¬ A.Break ((range n).image v)) : A.Free ((range n).image v) (v (roll n i)) := by
  intro j hj
  exact hn ⟨_,mem_image_of_mem _ (mem_range.mpr hi),
    _,mem_image_of_mem _ (mem_range.mpr (h.after hi)),hf,_,hp,.inl ⟨j,hj⟩⟩

theorem no_spike (hs : A.Separate n v r) (hn : ¬ A.Break ((range n).image v))
    (hk : k < n) (p : A.Spare n v r i (r k)) : False := by
  have hf := h.free_of_spare p hk (p.off k hk rfl).1 (h.left k hk)
  have only (a : ℕ) (ha : a < n) (free : A.Free ((range n).image v) (v a)) : i = a := by
    obtain ⟨t,ht⟩ := h.spare ha
    by_cases he : r k = t
    · subst t
      exact h.side_unique hk p ht
    obtain ⟨_,_,u⟩ := h.has_tail ht free
    have h2 := (hs (row_tail p hk rfl) u he).1
    simp [bowLen] at h2
  have hp := h.pair_from p.index fun a ha he _ s =>
    he (only a ha (h.free_of_spare s p.index he.symm (h.left _ p.index))).symm
  exact roll_diff h.size p.index
    (only _ (h.after p.index) (h.free_adjacent p.index hf hp hn))

theorem clean_belt (hs : A.Separate n v r) (hn : ¬ A.Break ((range n).image v))
    (hi : i < n) : A.PairAt ((range n).image v) (r i) (v i) (v (roll n i)) :=
  h.pair_from hi fun _ _ _ _ p => h.no_spike hs hn hi p

end Belt
end Chroma.Law.Net
end

/- ZoneSegments -/
section
/-! Recover the original arms in an arm of a restricted zone. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {T : Finset V} {x y a : V} {l r : List V}

/-- The intermediate joints in order are the entries of the last list.
Each gap, including the two end gaps, is an entire original arm. -/
def Segments (G : Frame V) (y : V) : V → List V → List V → Prop
  | x, l, [] => G.Arm x y l
  | x, l, a :: r => ∃ b c, l = b ++ a :: c ∧ G.Arm x a b ∧ Segments G y a c r

theorem Segments.length_le (p : G.Segments y x l r) (d : ℕ)
    (hb : ∀ ⦃u v : V⦄ ⦃m : List V⦄, G.Arm u v m → m.length ≤ d) :
    l.length ≤ (d+1)*r.length+d := by
  induction r generalizing x l with
  | nil =>
    rw [Segments] at p
    simpa using hb p
  | cons a r ih =>
    rw [Segments] at p
    obtain ⟨b,c,rfl,hb',hc⟩ := p
    have := hb hb'
    have := ih hc
    rw [List.length_append,List.length_cons,List.length_cons,Nat.mul_succ]
    omega

private theorem Segments.core_line (p : G.Segments y x l r)
    (hx : x ∈ T) (hy : y ∈ T) (hd : (x :: (r ++ [y])).Nodup)
    (hc : ∀ a ∈ r, a ∈ T ∧ ((R.core.restrict T).nb a).card = 2) :
    (R.core.restrict T).Line y x r := by
  induction r generalizing x l with
  | nil =>
    rw [Segments] at p
    rw [Line]
    exact R.core.restrict_mem.mpr ⟨hx,R.core_mem_iff_arm.mpr ⟨_,p⟩,hy⟩
  | cons a r ih =>
    rw [Segments] at p
    obtain ⟨b,c,_,hb,hc'⟩ := p
    obtain ⟨ha,he⟩ := hc _ (List.mem_cons_self ..)
    have hadj := R.core.restrict_mem.mpr ⟨hx,R.core_mem_iff_arm.mpr ⟨_,hb⟩,ha⟩
    have htail := ih hc' ha (List.nodup_cons.mp hd).2
      (fun z hz => hc z (List.mem_cons_of_mem _ hz))
    have hne : x ≠ r.headD y := by
      intro e
      apply (List.nodup_cons.mp hd).1
      cases r <;> simp [e]
    rw [Line]
    refine ⟨hadj,?_,hne,htail⟩
    symm
    exact eq_of_subset_of_card_le
      (insert_subset ((R.core.restrict T).symm hadj) (singleton_subset_iff.mpr htail.head_mem))
      (by rw [he,card_pair hne])

namespace Routes
variable (R)

theorem joint_in_zone (ht : T ⊆ G.joints) (hx : x ∈ (G.restrict (R.zone T)).joints) :
    x ∈ T := by
  have he := mem_joints.mp hx
  have hg : x ∈ G.joints := mem_joints.mpr (by rw [← G.restrict_full he]; exact he)
  exact (R.zone_joint ht hg).mp (mem_inter.mp (mem_filter.mp hx).1).2

private theorem unbroken (ht : T ⊆ G.joints)
    (p : (G.restrict (R.zone T)).Line y x l) (hx : x ∈ T) (hy : y ∈ T)
    (hd : (x :: (l ++ [y])).Nodup) (hf : ∀ v ∈ l, v ∉ T) : G.Arm x y l := by
  refine ⟨mem_joints.mp (ht hx),mem_joints.mp (ht hy),hd,p.copy_inside
    (G.restrict_sub _ _ p.head_mem) ?_⟩
  intro v hv
  have hz := (mem_inter.mp (p.in_verts hv)).2
  rw [G.restrict_nb hz,inter_eq_left.mpr (R.zone_inside ht hz (hf _ hv))]

private theorem first_port (l : List V) (T : Finset V) :
    (∀ v ∈ l, v ∉ T) ∨ ∃ b a c, l = b ++ a :: c ∧ a ∈ T ∧ ∀ v ∈ b, v ∉ T := by
  induction l with
  | nil => exact .inl (by simp)
  | cons z l ih =>
    by_cases hz : z ∈ T
    · exact .inr ⟨[],z,l,rfl,hz,by simp⟩
    rcases ih with h|⟨b,a,c,rfl,ha,hb⟩
    · exact .inl (by simpa [hz] using h)
    exact .inr ⟨z :: b,a,c,rfl,ha,by simpa [hz] using hb⟩

private theorem zone_segments_aux (ht : T ⊆ G.joints)
    (p : (G.restrict (R.zone T)).Line y x l) (hx : x ∈ T) (hy : y ∈ T)
    (hd : (x :: (l ++ [y])).Nodup) :
    G.Segments y x l (l.filter (· ∈ T)) := by
  have zero (m : List V) (hf : ∀ v ∈ m, v ∉ T) : m.filter (· ∈ T) = [] := by
    apply List.filter_eq_nil_iff.mpr
    simpa using hf
  induction n : l.length using Nat.strong_induction_on generalizing x l with
  | ind k ih =>
    rcases first_port l T with hf|⟨b,a,c,rfl,ha,hb⟩
    · rw [zero l hf,Segments]
      exact R.unbroken ht p hx hy hd hf
    have h₁ : (x :: (b ++ [a])).Nodup := by
      have e : ((x :: (b ++ [a])) ++ (c ++ [y])).Nodup := by
        simpa only [List.cons_append,List.append_assoc,List.nil_append] using hd
      exact (List.nodup_append.mp e).1
    have h₂ : (a :: (c ++ [y])).Nodup := by
      have h := (List.nodup_cons.mp hd).2
      rw [List.append_assoc,List.cons_append] at h
      exact (List.nodup_append.mp h).2.1
    have el : c.length < k := by rw [← n,List.length_append,List.length_cons]; omega
    obtain ⟨u,_,_,v⟩ := p.split_at
    rw [List.filter_append,zero b hb,List.nil_append,List.filter_cons_of_pos (by simp [ha])]
    rw [Segments]
    exact ⟨b,c,rfl,R.unbroken ht u hx ha h₁ hb,ih _ el v ha h₂ rfl⟩

theorem zone_segments (ht : T ⊆ G.joints) (p : (G.restrict (R.zone T)).Arm x y l) :
    G.Segments y x l (l.filter (· ∈ T)) :=
  R.zone_segments_aux ht p.line (R.joint_in_zone ht p.left_joint)
    (R.joint_in_zone ht p.right_joint) p.2.2.1

theorem project_arm (hR : R.Simple) (ht : T ⊆ G.joints)
    (p : (G.restrict (R.zone T)).Arm x y l) :
    (R.core.restrict T).Arm x y (l.filter (· ∈ T)) := by
  have hx := R.joint_in_zone ht p.left_joint
  have hy := R.joint_in_zone ht p.right_joint
  have hd : (x :: (l.filter (· ∈ T) ++ [y])).Nodup := by
    simpa [List.filter_append,hx,hy] using (p.2.2.1.filter (fun v => decide (v ∈ T)))
  refine ⟨(R.zone_degree hR ht hx).symm.trans p.1,(R.zone_degree hR ht hy).symm.trans p.2.1,
    hd,(R.zone_segments ht p).core_line hx hy hd ?_⟩
  intro v hv
  obtain ⟨hv,hv'⟩ := List.mem_filter.mp hv
  have hvt : v ∈ T := of_decide_eq_true hv'
  exact ⟨hvt,(R.zone_degree hR ht hvt).symm.trans (p.degree hv)⟩

end Routes
end Chroma.Frame
end

/- ZoneWidth -/
section
/-! An arm cannot contain all exits of a core block. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {D T : Finset V} {x y z : V} {l : List V}

/-- If all non-joints were on one arm, the boundary of the joints would
be at most two. Only the first and last edges of that arm could leave. -/
theorem Arm.omits_mark (p : G.Arm x y l) (hp : G.P3) (hm : ¬ G.verts ⊆ G.joints) :
    l.toFinset ⊂ G.verts \ G.joints := by
  refine ⟨?_,fun h => ?_⟩
  · intro v hv
    replace hv := List.mem_toFinset.mp hv
    exact mem_sdiff.mpr ⟨p.in_verts hv,fun e => by
      have he := p.degree hv
      rw [mem_joints.mp e] at he
      contradiction⟩
  have hb : 3 ≤ G.boundary G.joints := hp _ ⟨filter_subset _ _,hm⟩ ⟨x,p.left_joint⟩
  have inside {u v : V} (hv : v ∈ G.nb u \ G.joints) : v ∈ l := by
    obtain ⟨he,hn⟩ := mem_sdiff.mp hv
    exact List.mem_toFinset.mp (h (mem_sdiff.mpr ⟨G.sub he,hn⟩))
  have ends : ({x,y} : Finset V) ⊆ G.joints :=
    insert_subset p.left_joint (singleton_subset_iff.mpr p.right_joint)
  have stop (u : V) (hu : u ∈ G.joints) (hne : u ∉ ({x,y} : Finset V)) :
      (G.nb u \ G.joints).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have he := p.nb_subset (inside hv) (G.symm (mem_sdiff.mp hv).1)
    simp only [mem_insert,mem_singleton] at hne
    simp only [mem_insert,List.mem_toFinset] at he
    have hv' : u ∈ l := (he.resolve_left (fun e => hne (.inl e))).resolve_left
      (fun e => hne (.inr e))
    have hw := p.degree hv'
    rw [mem_joints.mp hu] at hw
    contradiction
  have h₁ : G.nb x \ G.joints ⊆ {l.headD y} :=
    fun _ hv => mem_singleton.mpr (p.head_eq (inside hv) (mem_sdiff.mp hv).1)
  have h₂ : G.nb y \ G.joints ⊆ {l.reverse.headD x} :=
    fun _ hv => mem_singleton.mpr (p.last_eq (inside hv) (mem_sdiff.mp hv).1)
  rw [G.boundary_eq,sum_eq_zero (fun u hu => by rw [mem_joints.mp hu]; decide),add_zero,
    cross,← sum_subset ends stop,sum_pair p.ne] at hb
  have h₃ := card_le_card h₁
  have h₄ := card_le_card h₂
  rw [card_singleton] at h₃ h₄
  omega

namespace Routes
variable (R)

/-- The old joints that become degree two in the expanded block. -/
def ports (T : Finset V) : Finset V := T \ (G.restrict (R.zone T)).joints

theorem ports_eq_cutTips (ht : T ⊆ G.joints) :
    R.ports T = G.cutTips (R.zone T) := by
  ext x
  rw [ports,mem_sdiff,G.mem_cutTips]
  constructor
  · rintro ⟨hx,he⟩
    refine ⟨R.zone_in hx,?_⟩
    by_contra h
    have hn := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h)
    apply he
    rw [mem_joints,G.restrict_nb (R.zone_in hx),inter_eq_left.mpr hn]
    exact mem_joints.mp (ht hx)
  · rintro ⟨hx,v,hv⟩
    obtain ⟨he,hn⟩ := mem_sdiff.mp hv
    exact ⟨by_contra fun e => hn (R.zone_inside ht hx e he),fun h =>
      hn (G.restrict_mem.mp ((G.restrict_full (mem_joints.mp h)).symm ▸ he :
        v ∈ (G.restrict (R.zone T)).nb x)).2.2⟩

theorem arm_ports (p : (G.restrict (R.zone T)).Arm x y l) :
    l.filter (· ∈ T) = l.filter (· ∈ R.ports T) := by
  apply List.filter_congr
  intro z hz
  have hn : z ∉ (G.restrict (R.zone T)).joints := by
    intro hj
    have he := p.degree hz
    rw [mem_joints.mp hj] at he
    contradiction
  simp [ports,hn]

namespace Region
variable {R}

theorem ports_card (hd : R.Region D) (h : LargeBad R)
    (ht : (R.skeleton D).Block T) (hn : 1 < T.card) :
    (R.ports T).card = R.crossing T := by
  have hs : (G.restrict (R.zone T)).joints ⊆ T :=
    fun _ hv => R.joint_in_zone (hd.shore h ht).1.1 hv
  rw [ports,card_sdiff_of_subset hs]
  have := hd.card_eq h ht hn
  omega

theorem mem_ports (hd : R.Region D) (h : LargeBad R)
    (ht : (R.skeleton D).Block T) (hn : 1 < T.card) :
    z ∈ R.ports T ↔ z ∈ T ∧ ((G.restrict (R.zone T)).nb z).card = 2 := by
  rw [ports,mem_sdiff,mem_joints]
  refine and_congr_right fun hz => ?_
  have hc := (hd.lift_block h ht).2.2.1
  rw [hd.restrict_lift ht] at hc
  have hv := G.restrict_verts (R.zone_sub (hd.shore h ht).1.1)
  have h2 := hc.degree (by rw [hv]; exact hn.trans_le (card_le_card R.zone_in))
    (x := z) (by rw [hv]; exact R.zone_in hz)
  have := (G.restrict (R.zone T)).bound z
  omega

theorem arm_ports_lt (hd : R.Region D) (h : LargeBad R)
    (ht : (R.skeleton D).Block T) (hn : 1 < T.card)
    (p : (G.restrict (R.zone T)).Arm x y l) :
    (l.filter (· ∈ T)).length < R.crossing T := by
  have hs := (hd.shore h ht).1.1
  have hp : (R.core.restrict T).P3 := h.triple.p3_of_three.restrict hs
  have hm : ¬ (R.core.restrict T).verts ⊆ (R.core.restrict T).joints := by
    rw [R.core.restrict_verts hs,← R.zone_joints h.simple hs]
    intro he
    have := hd.card_eq h ht hn
    have := (hd.shore h ht).2.1
    have := card_le_card he
    omega
  have q := R.project_arm h.simple hs p
  have hlt := card_lt_card (q.omits_mark hp hm)
  rw [List.toFinset_card_of_nodup q.nodup,R.core.restrict_verts hs,
    ← R.zone_joints h.simple hs] at hlt
  exact hlt.trans_eq (hd.ports_card h ht hn)

theorem cross_bound (hd : R.Region D) (h : LargeBad R)
    (ht : (R.skeleton D).Block T) : R.crossing T ≤ R.crossing D := by
  have := (hd.shore h ht).2.2
  have : 0 < (R.skeleton D).blocks.card := card_pos.mpr ⟨T,mem_blocks.mpr ht⟩
  omega

theorem arm_le_eleven (hd : R.Region D) (h : LargeBad R) (b : G.BelowLarge)
    (ht : (R.skeleton D).Block T) (hn : 1 < T.card)
    (p : (G.restrict (R.zone T)).Arm x y l) : l.length ≤ 11 := by
  have hs := R.zone_segments (hd.shore h ht).1.1 p
  have := hd.arm_ports_lt h ht hn p
  have := hd.cross_bound h ht
  rcases hd.shape with ⟨u,v,m,e,q,_,hr⟩|⟨ha,_⟩
  · have he : R.crossing D = 4 := by rw [e,R.crossing_arm hr q]
    have := hs.length_le 2 (fun _ _ _ t => h.short_arm b t)
    omega
  · have := hd.width
    have := hs.length_le 1 ha
    omega

end Region
end Routes
end Chroma.Frame
end

/- ZoneTables -/
section
/-! Classify a noncircular block without shortening its arms. -/
namespace Chroma.Frame.Routes.Region
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes} {D T : Finset V}

theorem zone_selected (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (ht : (R.skeleton D).Block T) (hn : 1 < T.card)
    (hr : ¬ (G.restrict (R.zone T)).OddRing) :
    ∃ t, (G.restrict (R.zone T)).Selected t ∧ ∀ i, t i ∈ R.ports T := by
  let e : Fin (R.crossing T) ≃ ↥(R.ports T) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (hd.ports_card h ht hn))).symm
  let j := Fin.castLEEmb (hd.shore h ht).2.1
  let t := fun i => (e (j i)).val
  have hm (i) : t i ∈ R.ports T := (e (j i)).property
  obtain ⟨hp,hl,hb⟩ := hd.data h kc
  have hu := hd.lift_block h ht
  have hz := hu.2.2.1
  have hg := (hp.restrict hu.2.1).p3
  rw [hd.restrict_lift ht] at hz hg
  have hj : (G.restrict (R.zone T)).joints.Nonempty := by
    have := (hd.zone_listed h kc ht hn).nonring_joints hr
    exact card_pos.mp (by omega)
  have hf : ¬ (G.restrict (R.zone T)).Filled := by
    rw [← hd.restrict_lift ht]
    exact fun hf => hb (hl.filled_of_block hp.live hu hf)
  exact ⟨t,⟨hz,hj,hg,hf,fun _ _ he => j.injective (e.injective (Subtype.ext he)),
    fun i => ((hd.mem_ports h ht hn).mp (hm i)).2⟩,hm⟩

theorem zone_special_tables (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (b : G.BelowLarge) (ht : (R.skeleton D).Block T) (hn : 1 < T.card)
    (hr : ¬ (G.restrict (R.zone T)).OddRing) :
    ∃ s ∈ specialTables, (G.restrict (R.zone T)).Has s := by
  obtain ⟨_,hs,_⟩ := hd.zone_selected h kc ht hn hr
  exact hs.special_tables_bound (fun _ _ _ => hd.arm_le_eleven h b ht hn)
    (hd.zone_listed h kc ht hn)

end Chroma.Frame.Routes.Region
end

/- ZoneGaps -/
section
/-! Label the ports in a literal table. A genuine mark is a vertex
of degree two that is not restored to a joint. -/
namespace Chroma
open Finset

def realMark (s : Table) (P : Finset ℕ) (i : ℕ) : Prop :=
  (typed s i).card = 2 ∧ i ∉ P

instance (s : Table) (P : Finset ℕ) (i : ℕ) : Decidable (realMark s P i) := by
  unfold realMark
  infer_instance

/-- Each mark together with its adjacent marks fits in one original arm. -/
def GapBound (s : Table) (P : Finset ℕ) (d : ℕ) : Prop :=
  ∀ i < s.length, realMark s P i → 1 + ((typed s i).filter (realMark s P)).card ≤ d

instance (s : Table) (P : Finset ℕ) (d : ℕ) : Decidable (GapBound s P d) := by
  unfold GapBound
  infer_instance

namespace Frame.Routes
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {D T : Finset V} {x y : V} {s : Table} {f : ℕ → V} {i : ℕ}

theorem local_gap (R : G.Routes) (ht : T ⊆ G.joints)
    (hx : x ∈ R.zone T) (hn : x ∉ T) (d : ℕ)
    (hb : ∀ ⦃u v : V⦄ ⦃m : List V⦄, G.Arm u v m → m.length ≤ d) :
    1 + (G.nb x \ T).card ≤ d := by
  obtain ⟨u,hu,a,ha,hv,hm⟩ := (R.zone_mem.mp hx).resolve_left hn
  have p := R.arm (ht hu) ha
  have hs : insert x (G.nb x \ T) ⊆ (R.path u a).toFinset := by
    refine insert_subset (List.mem_toFinset.mpr hm) ?_
    intro z hz
    obtain ⟨he,hn⟩ := mem_sdiff.mp hz
    have h := p.nb_subset hm he
    rw [mem_insert,mem_insert] at h
    exact (h.resolve_left (fun e => hn (e.symm ▸ hu))).resolve_left (fun e => hn (e.symm ▸ hv))
  have he := card_le_card hs
  rw [card_insert_of_notMem (fun e => G.loop _ (mem_sdiff.mp e).1),
    List.toFinset_card_of_nodup p.nodup,add_comm] at he
  exact he.trans (hb p)

/-- In a table for the expanded zone, take just the indices of cut tips. -/
def portIndices (R : G.Routes) (T : Finset V) (s : Table) (f : ℕ → V) : Finset ℕ :=
  (range s.length).filter fun i => f i ∈ R.ports T

theorem portIndices_image (R : G.Routes) (ht : T ⊆ G.joints)
    (m : (G.restrict (R.zone T)).Models s f) :
    (R.portIndices T s f).image f = R.ports T := by
  ext v
  rw [mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact (mem_filter.mp hi).2
  · intro hv
    have h : v ∈ (G.restrict (R.zone T)).verts := by
      rw [G.restrict_verts (R.zone_sub ht)]
      exact R.zone_in (mem_sdiff.mp hv).1
    rw [m.verts] at h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact ⟨i,mem_filter.mpr ⟨hi,hv⟩,rfl⟩

theorem index_inside (R : G.Routes) (m : (G.restrict (R.zone T)).Models s f)
    (hi : i < s.length) : f i ∈ R.zone T :=
  (mem_inter.mp (show f i ∈ (G.restrict (R.zone T)).verts by
    rw [m.verts]; exact mem_image_of_mem f (mem_range.mpr hi))).2

theorem realMark_iff (R : G.Routes) (ht : T ⊆ G.joints)
    (m : (G.restrict (R.zone T)).Models s f) (hs : WellFormed s) (hi : i < s.length) :
    realMark s (R.portIndices T s f) i ↔ f i ∉ T := by
  have hd : ((G.restrict (R.zone T)).nb (f i)).card = (typed s i).card := by
    rw [m.nb i hi,m.copy.card hi hs]
  rw [realMark,portIndices,mem_filter,mem_range,and_iff_right hi,ports,mem_sdiff,mem_joints,hd]
  constructor
  · rintro ⟨he,hn⟩ hm
    exact hn ⟨hm,by omega⟩
  intro hn
  have hz := R.index_inside m hi
  obtain ⟨u,hu,a,ha,_,hv⟩ := (R.zone_mem.mp hz).resolve_left hn
  refine ⟨?_,fun e => hn e.1⟩
  rw [← hd,G.restrict_nb hz,inter_eq_left.mpr (R.zone_inside ht hz hn)]
  exact (R.arm (ht hu) ha).degree hv

theorem table_gaps (R : G.Routes) (ht : T ⊆ G.joints)
    (m : (G.restrict (R.zone T)).Models s f) (hs : WellFormed s) (d : ℕ)
    (hb : ∀ ⦃u v : V⦄ ⦃l : List V⦄, G.Arm u v l → l.length ≤ d) :
    GapBound s (R.portIndices T s f) d := by
  intro i hi hr
  have hn := (R.realMark_iff ht m hs hi).mp hr
  apply le_trans _ (R.local_gap ht (R.index_inside m hi) hn d hb)
  apply Nat.add_le_add_left
  let A := (typed s i).filter (realMark s (R.portIndices T s f))
  have ha : A ⊆ range s.length := (filter_subset _ _).trans (hs i hi)
  have he : A.card = (A.image f).card := (card_image_of_injOn (m.inj.mono ha)).symm
  rw [he]
  apply card_le_card
  intro z hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  have hj' := mem_range.mp (ha hj)
  obtain ⟨he,hr⟩ := mem_filter.mp hj
  refine mem_sdiff.mpr ⟨G.restrict_sub (R.zone T) _ ?_,(R.realMark_iff ht m hs hj').mp hr⟩
  rw [m.nb _ hi]
  exact mem_image_of_mem f he

namespace Region

theorem portIndices_card (hd : R.Region D) (h : LargeBad R)
    (ht : (R.skeleton D).Block T) (hn : 1 < T.card)
    (m : (G.restrict (R.zone T)).Models s f) :
    (R.portIndices T s f).card = R.crossing T := by
  have hs : R.portIndices T s f ⊆ range s.length := filter_subset _ _
  rw [← card_image_of_injOn (m.inj.mono hs),R.portIndices_image (hd.shore h ht).1.1 m,
    hd.ports_card h ht hn]

theorem portIndices_degree (hd : R.Region D) (h : LargeBad R)
    (ht : (R.skeleton D).Block T) (hn : 1 < T.card)
    (m : (G.restrict (R.zone T)).Models s f) (hs : WellFormed s)
    (hi : i ∈ R.portIndices T s f) : (typed s i).card = 2 := by
  obtain ⟨hi,hp⟩ := mem_filter.mp hi
  have he := ((hd.mem_ports h ht hn).mp hp).2
  rw [m.nb i (mem_range.mp hi),m.copy.card (mem_range.mp hi) hs] at he
  exact he

theorem port_outer (hd : R.Region D) (h : LargeBad R)
    (ht : (R.skeleton D).Block T) (hn : 1 < T.card)
    (hx : x ∈ R.ports T) : ∃! y, y ∈ G.nb x ∧ y ∉ R.zone T := by
  obtain ⟨hx,he⟩ := (hd.mem_ports h ht hn).mp hx
  rw [G.restrict_nb (R.zone_in hx)] at he
  have hc := card_sdiff_add_card_inter (G.nb x) (R.zone T)
  rw [mem_joints.mp ((hd.shore h ht).1.1 hx)] at hc
  obtain ⟨y,hy⟩ := card_eq_one.mp (show (G.nb x \ R.zone T).card = 1 by omega)
  refine ⟨y,mem_sdiff.mp (by rw [hy]; simp),fun z hz => ?_⟩
  exact mem_singleton.mp (hy ▸ mem_sdiff.mpr hz)

theorem outer_joint (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (ht : (R.skeleton D).Block T) (hr : ¬ (G.restrict (R.zone T)).OddRing)
    (hx : x ∈ R.ports T) (he : y ∈ G.nb x) (hy : y ∉ R.zone T) :
    y ∈ G.joints \ T := by
  have hs := (hd.shore h ht).1.1
  have hxt := (mem_sdiff.mp hx).1
  have hn := mt (R.zone_touch hs hxt he).mpr hy
  have p := R.arm (hs hxt) he
  have e := R.head (hs hxt) he
  rw [hd.direct_of_nonring h kc ht hr p hxt hn,List.headD_nil] at e
  exact e ▸ mem_sdiff.mpr ⟨p.right_joint,hn⟩

end Region
end Frame.Routes
end Chroma
end

/- ZoneEscape -/
section
/-! Forced routes on partially specified tables. A set of genuine marks
can force parallel routes or isolate a shore with at most two exits. -/
namespace Chroma
open Finset

/-- Starting at the first neighbour a, a path to j with at most two
internal vertices from W. -/
def Leads (s : Table) (W : Finset ℕ) (a j : ℕ) : Prop :=
  a = j ∨ a ∈ W ∧ (j ∈ typed s a ∨ ∃ b ∈ typed s a, b ∈ W ∧ j ∈ typed s b)

instance (s : Table) (W : Finset ℕ) (a j : ℕ) : Decidable (Leads s W a j) := by
  unfold Leads
  infer_instance

/-- Count the exits from U not already known to lead back into U. -/
def exitBound (s : Table) (W U : Finset ℕ) : ℕ :=
  ∑ i ∈ U, ((typed s i).filter fun a => ∀ j ∈ U, i ≠ j → ¬ Leads s W a j).card

namespace Frame.Routes
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {T : Finset V} {x y a b : V} {s : Table} {f : ℕ → V} {W U : Finset ℕ}
  {i j k n : ℕ}

private theorem two_nb (he : a ∈ G.nb x) (hf : y ∈ G.nb a)
    (ha : (G.nb a).card = 2) (hne : x ≠ y) : G.nb a = {x,y} :=
  (eq_of_subset_of_card_le (insert_subset (G.symm he) (singleton_subset_iff.mpr hf))
    (by rw [ha,card_pair hne])).symm

private theorem single_mark (R : G.Routes) (hx : x ∈ G.joints) (hy : y ∈ G.joints)
    (hne : x ≠ y) (he : a ∈ G.nb x) (hf : y ∈ G.nb a) (ha : (G.nb a).card = 2) :
    R.dst x a = y := by
  have p : G.Arm x y [a] := by
    refine ⟨mem_joints.mp hx,mem_joints.mp hy,by simp [G.ne he,G.ne hf,hne],?_⟩
    rw [Line,Line]
    exact ⟨he,two_nb he hf ha hne,hne,hf⟩
  exact (R.of_arm p).1

private theorem double_mark (R : G.Routes) (hx : x ∈ G.joints) (hy : y ∈ G.joints)
    (hne : x ≠ y) (he : a ∈ G.nb x) (hf : b ∈ G.nb a) (hg : y ∈ G.nb b)
    (ha : (G.nb a).card = 2) (hb : (G.nb b).card = 2) : R.dst x a = y := by
  have hxb : x ≠ b := by
    rintro rfl
    rw [mem_joints.mp hx] at hb
    contradiction
  have hay : a ≠ y := by
    rintro rfl
    rw [mem_joints.mp hy] at ha
    contradiction
  have p : G.Arm x y [a,b] := by
    refine ⟨mem_joints.mp hx,mem_joints.mp hy,
      by simp [G.ne he,G.ne hf,G.ne hg,hne,hxb,hay],?_⟩
    rw [Line,Line,Line]
    exact ⟨he,two_nb he hf ha hxb,hxb,hf,two_nb hf hg hb hay,hay,hg⟩
  exact (R.of_arm p).1

variable (R)
variable (m : (G.restrict (R.zone T)).Models s f) (hs : WellFormed s)
include m

theorem table_edge (hi : i < s.length) (he : j ∈ typed s i) : f j ∈ G.nb (f i) := by
  apply G.restrict_sub (R.zone T)
  rw [m.nb i hi]
  exact mem_image_of_mem f he

include hs

theorem table_mark_degree (ht : T ⊆ G.joints) (hi : i < s.length)
    (hr : realMark s (R.portIndices T s f) i) : (G.nb (f i)).card = 2 := by
  have hz := R.index_inside m hi
  have hn := (R.realMark_iff ht m hs hi).mp hr
  have he := m.nb i hi
  rw [G.restrict_nb hz,inter_eq_left.mpr (R.zone_inside ht hz hn)] at he
  rw [he,m.copy.card hi hs]
  exact hr.1

theorem table_old_joint (ht : T ⊆ G.joints) (hi : i < s.length)
    (hr : ¬ realMark s (R.portIndices T s f) i) : f i ∈ T :=
  by_contra fun hn => hr ((R.realMark_iff ht m hs hi).mpr hn)

theorem table_leads (ht : T ⊆ G.joints)
    (hw : ∀ a ∈ W, realMark s (R.portIndices T s f) a)
    (hi : i < s.length) (hj : j < s.length) (hne : i ≠ j)
    (h₁ : ¬ realMark s (R.portIndices T s f) i)
    (h₂ : ¬ realMark s (R.portIndices T s f) j)
    (hk : k ∈ typed s i) (hl : Leads s W k j) :
    R.dst (f i) (f k) = f j := by
  have hx := ht (R.table_old_joint m hs ht hi h₁)
  have hy := ht (R.table_old_joint m hs ht hj h₂)
  have hxy : f i ≠ f j := fun e => hne (m.inj (mem_range.mpr hi) (mem_range.mpr hj) e)
  have he := R.table_edge m hi hk
  have hk' := mem_range.mp (hs _ hi hk)
  rcases hl with rfl|⟨hwk,hf|⟨b,hf,hb,hg⟩⟩
  · exact (R.of_arm (direct_arm hx hy he)).1
  · exact R.single_mark hx hy hxy he (R.table_edge m hk' hf)
      (R.table_mark_degree m hs ht hk' (hw _ hwk))
  · have hb' := mem_range.mp (hs _ hk' hf)
    exact R.double_mark hx hy hxy he (R.table_edge m hk' hf) (R.table_edge m hb' hg)
      (R.table_mark_degree m hs ht hk' (hw _ hwk)) (R.table_mark_degree m hs ht hb' (hw _ hb))

theorem table_no_parallel (hR : R.Simple) (ht : T ⊆ G.joints)
    (hw : ∀ a ∈ W, realMark s (R.portIndices T s f) a)
    (hi : i < s.length) (hj : j < s.length) (hne : i ≠ j)
    (h₁ : ¬ realMark s (R.portIndices T s f) i)
    (h₂ : ¬ realMark s (R.portIndices T s f) j)
    (hk : k ∈ typed s i) (hn : n ∈ typed s i)
    (hk' : Leads s W k j) (hn' : Leads s W n j) : k = n := by
  have hl (a : ℕ) := R.table_leads (k := a) m hs ht hw hi hj hne h₁ h₂
  apply m.inj (hs _ hi hk) (hs _ hi hn)
  exact hR _ (ht (R.table_old_joint m hs ht hi h₁)) (R.table_edge m hi hk)
    (R.table_edge m hi hn) ((hl k hk hk').trans (hl n hn hn').symm)

theorem table_exits (st : R.Stable 3) (ht : T ⊂ G.joints)
    (hw : ∀ a ∈ W, realMark s (R.portIndices T s f) a)
    (hu : U.Nonempty) (hU : ∀ i ∈ U, i < s.length ∧ (typed s i).card = 3) :
    3 ≤ exitBound s W U := by
  have hi : U ⊆ range s.length := fun _ h => mem_range.mpr (hU _ h).1
  have hn (i) (h : i ∈ U) : ¬ realMark s (R.portIndices T s f) i := fun e => by
    have := e.1
    have := (hU i h).2
    omega
  have hz : U.image f ⊆ T := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact R.table_old_joint m hs ht.1 (hU _ hi).1 (hn _ hi)
  have hc := st (U.image f) ⟨hz.trans ht.1,fun e => ht.2 (e.trans hz)⟩ (hu.image f)
  rw [crossing,sum_image (m.inj.mono hi)] at hc
  apply hc.trans
  apply sum_le_sum
  intro i h
  obtain ⟨hil,hd⟩ := hU i h
  have he : G.nb (f i) = (typed s i).image f := by
    have hg : ((G.restrict (R.zone T)).nb (f i)).card = 3 := by
      rw [m.nb i hil,m.copy.card hil hs,hd]
    rw [← G.restrict_full hg,m.nb _ hil]
  apply le_trans _ (card_image_le (f := f))
  apply card_le_card
  intro z hz
  obtain ⟨he',hn'⟩ := mem_filter.mp hz
  rw [he] at he'
  obtain ⟨k,hk,rfl⟩ := mem_image.mp he'
  refine mem_image_of_mem f (mem_filter.mpr ⟨hk,fun j hj hne hl => hn' ?_⟩)
  rw [R.table_leads m hs ht.1 hw hil (hU _ hj).1 hne (hn _ h) (hn _ hj) hk hl]
  exact mem_image_of_mem f hj

end Frame.Routes
end Chroma
end

/- AtlasPortCheck -/
section
/-! Small local checks for the interval thresholds. -/
namespace Chroma.PortAtlas
open Finset

/-- Candidate shore to use when missing the interval creates a small cut. -/
def Atlas.shore (a : Atlas) (i : ℕ) : Finset ℕ :=
  if a.slots.headD 0 = 2 then {0,1} else if i = 6 then range 6 else {0,2,3,5}

/-- A missed interval would give a run of too many marks, too few
available slots, or a nonempty shore of original joints with a small cut. -/
def Atlas.forced (a : Atlas) (d i : ℕ) : Prop :=
  a.threshold d i = 0 ∨
    let W := Icc (a.threshold d i) i
    let U := a.shore i
    (∀ z ∈ W, z < a.s.length ∧ (typed a.s z).card = 2) ∧
    ((i-1 ∈ W ∧ d < 1 + ((typed a.s (i-1)).filter (· ∈ W)).card) ∨
      (a.slots.toFinset \ W).card < 4 ∨
      (U.Nonempty ∧ (∀ z ∈ U, z < a.s.length ∧ (typed a.s z).card = 3) ∧
        exitBound a.s W U < 3))

instance (a : Atlas) (d i : ℕ) : Decidable (a.forced d i) := by
  unfold Atlas.forced
  infer_instance

def Atlas.checked (a : Atlas) : Prop :=
  WellFormed a.s ∧ a.slots.Pairwise (· < ·) ∧
    (∀ i < a.s.length, i ∈ a.slots ↔ (typed a.s i).card = 2) ∧
    (∀ d ∈ [1,2], ∀ i ∈ a.slots, a.forced d i)

instance (a : Atlas) : Decidable a.checked := by
  unfold Atlas.checked WellFormed
  infer_instance

theorem checked_diagrams : ∀ a ∈ diagrams, a.checked := by decide +kernel

end Chroma.PortAtlas
end

/- AtlasDraw -/
section
/-! Recover a colouring of the actual expanded block. Only restored
ports read real outer colours. Every other vertex of degree two
reads a virtual top colour. -/
namespace Chroma.PortAtlas

theorem activeMask_index {p a : List ℕ} (hp : p.Nodup)
    (ha : ∀ j ∈ a, j < p.length) (j : ℕ) (hj : j < p.length) :
    (activeMask p a).testBit p[j] = true ↔ j ∈ a := by
  rw [activeMask_iff ha]
  constructor
  · rintro ⟨k,hk,he⟩
    rw [List.getElem?_eq_getElem (ha k hk),Option.getD_some] at he
    have e : k = j := congrArg Fin.val
      (List.nodup_iff_injective_get.mp hp (a₁ := ⟨k,ha k hk⟩) (a₂ := ⟨j,hj⟩) he)
    exact e ▸ hk
  · exact fun hm => ⟨j,hm,by rw [List.getElem?_eq_getElem hj,Option.getD_some]⟩

end Chroma.PortAtlas

namespace Chroma.Frame.Routes.Region
open Finset PortAtlas
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {D T : Finset V} {s : Table} {f : ℕ → V} {p : List ℕ} {mask z : ℕ} {ws : List Ink}

/-- Permit arbitrary outer colours at restored ports, including a
choice which changes two different exterior vertices. -/
theorem draw_of_rows (hd : R.Region D) (h : LargeBad R)
    (ht : (R.skeleton D).Block T) (hn : 1 < T.card)
    (m : (G.restrict (R.zone T)).Models s f) (hs : WellFormed s)
    (hp : p.toFinset = R.portIndices T s f) {v t : ℕ → Hue}
    (htop : ∀ i < s.length, i ∉ p → t i = topHue)
    (hr : ∀ i < s.length, v i ∉ (typed s i).image v ∧
      if (typed s i).card = 3 then ((typed s i).image v).card = 2
      else v i ≠ t i ∧ (insert (t i) ((typed s i).image v)).card = 2) :
    ∃ c : V → Hue, (∀ i < s.length, c (f i) = v i) ∧
      ∀ q : V → Hue, (∀ i ∈ p, ∀ y ∈ G.nb (f i) \ R.zone T, q y = t i) →
        G.OnPiece (R.zone T) c q := by
  classical
  have hj := (hd.shore h ht).1.1
  let c := v ∘ Function.invFunOn f (↑(range s.length) : Set ℕ)
  have hc (i : ℕ) (hi : i < s.length) : c (f i) = v i :=
    congrArg v (m.inj.leftInvOn_invFunOn (mem_range.mpr hi))
  refine ⟨c,hc,?_⟩
  intro q hq
  let C : V → Hue := fun x => if x ∈ R.zone T then c x else q x
  have he (i : ℕ) (hi : i < s.length) : C (f i) = v i :=
    (ite_eq_left (R.index_inside m hi)).trans (hc i hi)
  intro x hx
  have hx' : x ∈ (G.restrict (R.zone T)).verts := by
    rw [G.restrict_verts (R.zone_sub hj)]
    exact hx
  rw [m.verts] at hx'
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx'
  replace hi := mem_range.mp hi
  have seen : ((G.restrict (R.zone T)).nb (f i)).image C = (typed s i).image v := by
    rw [m.nb i hi,image_image]
    exact image_congr fun j h' => he j (mem_range.mp (hs i hi h'))
  suffices C (f i) ∉ (G.nb (f i)).image C ∧ G.Local C (f i) from
    ⟨fun y hy e => this.1 (mem_image.mpr ⟨y,hy,e.symm⟩),this.2⟩
  obtain ⟨hproper,hlocal⟩ := hr i hi
  rw [Local,he i hi]
  by_cases hpi : i ∈ p
  · have hi' : i ∈ R.portIndices T s f := hp ▸ List.mem_toFinset.mpr hpi
    have hd2 := hd.portIndices_degree h ht hn m hs hi'
    have hport := (mem_filter.mp hi').2
    have hd3 := mem_joints.mp (hj (mem_sdiff.mp hport).1)
    obtain ⟨y,⟨hy,hny⟩,hu⟩ := hd.port_outer h ht hn hport
    have eq : G.nb (f i) = insert y ((G.restrict (R.zone T)).nb (f i)) := by
      apply Subset.antisymm
      · intro a ha
        by_cases ha' : a ∈ R.zone T
        · exact mem_insert_of_mem (G.restrict_mem.mpr ⟨hx,ha,ha'⟩)
        · exact mem_insert.mpr (.inl (hu a ⟨ha,ha'⟩))
      · exact insert_subset hy (G.restrict_sub _ _)
    have hcy : C y = t i := (ite_eq_right hny).trans (hq i hpi y (mem_sdiff.mpr ⟨hy,hny⟩))
    rw [ite_eq_right (show (typed s i).card ≠ 3 by omega)] at hlocal
    rw [ite_eq_left hd3,eq,image_insert,hcy,seen]
    exact ⟨fun he' => (mem_insert.mp he').elim hlocal.1 hproper,hlocal.2⟩
  have hsub : G.nb (f i) ⊆ R.zone T := by
    intro y hy
    by_contra hny
    have hport : f i ∈ R.ports T := by
      rw [R.ports_eq_cutTips hj,G.mem_cutTips]
      exact ⟨hx,y,mem_sdiff.mpr ⟨hy,hny⟩⟩
    apply hpi
    rw [← List.mem_toFinset,hp]
    exact mem_filter.mpr ⟨mem_range.mpr hi,hport⟩
  have eq : (G.restrict (R.zone T)).nb (f i) = G.nb (f i) := by
    rw [G.restrict_nb hx,inter_eq_left.mpr hsub]
  have hd' : ((G.restrict (R.zone T)).nb (f i)).card = (typed s i).card := by
    rw [m.nb i hi,m.copy.card hi hs]
  rw [htop i hi hpi] at hlocal
  rw [← eq,seen,hd']
  exact ⟨hproper,hlocal⟩

theorem draw_palette (hd : R.Region D) (h : LargeBad R)
    (ht : (R.skeleton D).Block T) (hn : 1 < T.card)
    (m : (G.restrict (R.zone T)).Models s f) (hs : WellFormed s)
    (hp : p.toFinset = R.portIndices T s f)
    (hmask : ∀ i < s.length, mask.testBit i = true → i ∈ p)
    (hw : ws.all (Ink.check s) = true)
    (hb : (palette p mask ws).testBit z = true) :
    ∃ c : V → Hue,
      (∀ j, ∀ hj : j < p.length, (c (f p[j])).val % 3 = z / 3^j % 3 ∧
        c (f p[j]) ≠ incoming mask p[j]) ∧
      ∀ q : V → Hue, (∀ i ∈ p, ∀ y ∈ G.nb (f i) \ R.zone T, q y = incoming mask i) →
        G.OnPiece (R.zone T) c q := by
  obtain ⟨v,hr,hz⟩ := palette_reads hw hb
  have htop (i : ℕ) (hi : i < s.length) (hn : i ∉ p) : incoming mask i = topHue :=
    ite_eq_right (fun he => hn (hmask i hi he))
  obtain ⟨c,hc,hq⟩ := hd.draw_of_rows h ht hn m hs hp htop hr
  refine ⟨c,fun j hj => ?_,hq⟩
  have hpi : p[j] ∈ R.portIndices T s f := hp ▸ List.mem_toFinset.mpr (List.getElem_mem hj)
  have hi := mem_range.mp (mem_filter.mp hpi).1
  have hd2 := hd.portIndices_degree h ht hn m hs hpi
  have hc' := (hr _ hi).2
  rw [ite_eq_right (show (typed s p[j]).card ≠ 3 by omega)] at hc'
  rw [hc _ hi]
  exact ⟨hz j hj,hc'.1⟩

end Chroma.Frame.Routes.Region
end

/- AtlasPlanDraw -/
section
/-! Apply the checked palette selected by a numbered plan. -/
namespace Chroma.PortAtlas

theorem chart_of_diagram {a : Atlas} (ha : a ∈ diagrams) :
    ∃ ws, (a,ws) ∈ charts ∧ ws.all (Ink.check a.s) = true := by
  rw [← charts_fst] at ha
  obtain ⟨⟨a,ws⟩,hc,rfl⟩ := List.mem_map.mp ha
  exact ⟨ws,hc,charts_checked _ hc⟩

end Chroma.PortAtlas

namespace Chroma.Frame.Routes.Region
open Finset PortAtlas
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes} {D T : Finset V}
  {s : Table} {f : ℕ → V} {p : List ℕ} {z k : ℕ} {ws : List Ink} {l : Plan}

theorem draw_plan (hd : R.Region D) (h : LargeBad R)
    (ht : (R.skeleton D).Block T) (hn : 1 < T.card)
    (m : (G.restrict (R.zone T)).Models s f) (hs : WellFormed s)
    (hp : p.toFinset = R.portIndices T s f) (nd : p.Nodup) (hl : p.length = l.r)
    (hw : ws.all (Ink.check s) = true)
    (hb : (palette p (activeMask p (l.active k)) ws).testBit z = true) :
    ∃ c : V → Hue,
      (∀ j, ∀ hj : j < p.length, (c (f p[j])).val % 3 = digit3 z j ∧
        c (f p[j]) ≠ (if j ∈ l.active k then 0 else topHue)) ∧
      ∀ q : V → Hue, (∀ j, ∀ hj : j < p.length, ∀ y ∈ G.nb (f p[j]) \ R.zone T,
        q y = if j ∈ l.active k then 0 else topHue) → G.OnPiece (R.zone T) c q := by
  have ha (j : ℕ) (hj : j ∈ l.active k) : j < p.length := by
    rw [hl]
    exact of_decide_eq_true (List.mem_filter.mp hj).2
  have he (j : ℕ) (hj : j < p.length) :
      incoming (activeMask p (l.active k)) p[j] = if j ∈ l.active k then 0 else topHue := by
    simp only [incoming,activeMask_index nd ha j hj]
  obtain ⟨c,hc,hq⟩ := hd.draw_palette h ht hn m hs hp
    (fun _ _ => activeMask_mem ha) hw hb
  refine ⟨c,fun j hj => ?_,fun q hq' => hq q ?_⟩
  · rw [← he j hj]
    exact hc j hj
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hi
    rw [he j hj]
    exact hq' j hj

end Chroma.Frame.Routes.Region
end

/- OSPairGeometry -/
section
namespace Chroma.Frame.Routes
open Finset OS
variable {V : Type} [DecidableEq V] {H G : Frame V} {R : G.Routes}
  {D : Finset V} {x y z i j k I J K : V}

private theorem pair_rows (hy : y ∈ H.nb x) :
    (H.restrict {x,y}).Models (disk 4) (fun n => [x,y].getD n x) := by
  have hv := H.restrict_verts
    (insert_subset (H.src hy) (singleton_subset_iff.mpr (H.sub hy)))
  have he : (H.restrict {x,y}).verts = (range 2).image (fun n => [x,y].getD n x) := by
    rw [hv, show range 2 = {0,1} by decide,image_insert,image_singleton]
    rfl
  refine ⟨he,card_image_iff.mp (by
    change ((range 2).image _).card = (range 2).card
    rw [← he,hv,card_pair (H.ne hy),card_range]),?_⟩
  intro n hn
  change n < 2 at hn
  interval_cases n
  · rw [show typed (disk 4) 0 = {1} by decide,image_singleton]
    change (H.restrict {x,y}).nb x = {y}
    ext u
    rw [H.restrict_mem,mem_singleton]
    refine ⟨fun h => mem_singleton.mp ((mem_insert.mp h.2.2).resolve_left (H.ne h.2.1).symm),?_⟩
    rintro rfl
    exact ⟨by simp,hy,by simp⟩
  · rw [show typed (disk 4) 1 = {0} by decide,image_singleton]
    change (H.restrict {x,y}).nb y = {x}
    ext u
    rw [H.restrict_mem,mem_singleton]
    refine ⟨fun h => (mem_insert.mp h.2.2).resolve_right
      (fun e => (H.ne h.2.1).symm (mem_singleton.mp e)),?_⟩
    rintro rfl
    exact ⟨by simp,H.symm hy,by simp⟩

private theorem star_rows {a : V} (ha : a ∈ H.verts) (hc : H.Cubic)
    (hs : ∀ x ∈ H.nb a, ∀ y ∈ H.nb a, y ∉ H.nb x) (hn : H.nb a = {x,y,z}) :
    (H.restrict (insert a (H.nb a))).Models (disk 6) (fun n => [x,y,z,a].getD n a) := by
  have hv := H.restrict_verts (insert_subset ha (H.nb_sub a))
  have he : (H.restrict (insert a (H.nb a))).verts =
      (range 4).image (fun n => [x,y,z,a].getD n a) := by
    rw [hv,hn,show range 4 = {0,1,2,3} by decide,image_insert,image_insert,image_insert,
      image_singleton]
    change insert a {x,y,z} = ({x,y,z,a} : Finset V)
    rw [insert_comm a x,insert_comm a y,pair_comm a z]
  have tip (u) (hu : u ∈ H.nb a) :
      (H.restrict (insert a (H.nb a))).nb u = {a} := by
    ext w
    rw [H.restrict_mem,mem_singleton]
    refine ⟨fun h => (mem_insert.mp h.2.2).resolve_right
      (fun e => hs u hu w e h.2.1),?_⟩
    rintro rfl
    exact ⟨mem_insert_of_mem hu,H.symm hu,mem_insert_self _ _⟩
  refine ⟨he,card_image_iff.mp (by
    change ((range 4).image _).card = (range 4).card
    rw [← he,hv,card_insert_of_notMem (H.loop a),hc a ha,card_range]),?_⟩
  intro n h
  change n < 4 at h
  interval_cases n
  · rw [show typed (disk 6) 0 = {3} by decide,image_singleton]
    exact tip x (by rw [hn]; simp)
  · rw [show typed (disk 6) 1 = {3} by decide,image_singleton]
    exact tip y (by rw [hn]; simp)
  · rw [show typed (disk 6) 2 = {3} by decide,image_singleton]
    exact tip z (by rw [hn]; simp)
  · rw [show typed (disk 6) 3 = {0,1,2} by decide,image_insert,image_insert,image_singleton]
    change (H.restrict (insert a (H.nb a))).nb a = {x,y,z}
    rw [H.restrict_nb (mem_insert_self _ _),inter_eq_left.mpr (subset_insert _ _),hn]

private theorem tip_row (hx : x ∈ D) (hy : y ∈ D) (hyx : y ∈ H.nb x)
    (hf : ∀ z ∈ H.nb x, z ≠ y → z ∉ D) : (H.restrict D).nb x = {y} := by
  ext z
  rw [H.restrict_mem,mem_singleton]
  exact ⟨fun h => by_contra fun e => hf z h.2.1 e h.2.2,by rintro rfl; exact ⟨hx,hyx,hy⟩⟩

private theorem triangle_rows (h : H.Legs i j k I J K) (hn : J ∉ H.nb I) :
    (H.restrict {i,j,k,I,J}).Models (disk 5) (fun n => [I,J,k,i,j].getD n k) := by
  let D : Finset V := {i,j,k,I,J}
  have g := TriangleRows.shape h.hc h.hd h.hij h.hik h.hjk h.hiI h.hjJ h.hkI h.hkJ hn
  have he : (H.restrict D).verts = (range 5).image (fun n => [I,J,k,i,j].getD n k) := by
    rw [H.restrict_verts h.sub,show range 5 = {0,1,2,3,4} by decide,image_insert,
      image_insert,image_insert,image_insert,image_singleton]
    change D = {I,J,k,i,j}
    ext
    simp only [D,mem_insert,mem_singleton,or_comm,or_left_comm]
  refine ⟨he,card_image_iff.mp (by
    change ((range 5).image _).card = (range 5).card
    rw [← he,H.restrict_verts h.sub,h.hd,card_range]),?_⟩
  intro n hh
  change n < 5 at hh
  interval_cases n
  · rw [show typed (disk 5) 0 = {3} by decide,image_singleton]
    exact tip_row (by simp) (by simp) (H.symm h.hiI) g.only_i
  · rw [show typed (disk 5) 1 = {4} by decide,image_singleton]
    exact tip_row (by simp) (by simp) (H.symm h.hjJ) g.only_j
  · rw [show typed (disk 5) 2 = {3,4} by decide,image_insert,image_singleton]
    change (H.restrict D).nb k = {i,j}
    obtain ⟨u,_,ho,hu⟩ := g.row_k
    rw [H.restrict_nb (show k ∈ D by simp [D]),hu]
    ext t
    simp only [mem_inter,mem_insert,mem_singleton]
    constructor
    · exact fun e => e.1.imp_right fun q => q.resolve_right (fun eu => ho (eu ▸ e.2))
    · rintro (rfl|rfl) <;> simp [D]
  · rw [show typed (disk 5) 3 = {0,2,4} by decide,image_insert,image_insert,image_singleton]
    change (H.restrict D).nb i = {I,k,j}
    rw [H.restrict_nb (by simp [D]),g.row_i,inter_eq_left.mpr (by
      intro t ht; simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl <;> simp [D])]
    ext
    simp only [mem_insert,mem_singleton,or_comm,or_left_comm]
  · rw [show typed (disk 5) 4 = {1,2,3} by decide,image_insert,image_insert,image_singleton]
    change (H.restrict D).nb j = {J,k,i}
    rw [H.restrict_nb (by simp [D]),g.row_j,inter_eq_left.mpr (by
      intro t ht; simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl <;> simp [D])]
    ext
    simp only [mem_insert,mem_singleton,or_comm,or_left_comm]

private theorem two_orders {p : ℕ → V} (hxy : x ≠ y)
    (h : (range 2).image p = {x,y}) :
    (p 0 = x ∧ p 1 = y) ∨ (p 0 = y ∧ p 1 = x) := by
  rw [show range 2 = {0,1} by decide,image_insert,image_singleton] at h
  have hx : x ∈ ({p 0,p 1} : Finset V) := by rw [h]; simp
  have hy : y ∈ ({p 0,p 1} : Finset V) := by rw [h]; simp
  rw [mem_insert,mem_singleton] at hx hy
  rcases hx with hx|hx
  · exact .inl ⟨hx.symm,(hy.resolve_left (fun e => hxy (hx.trans e.symm))).symm⟩
  · exact .inr ⟨(hy.resolve_right (fun e => hxy (hx.trans e.symm))).symm,hx.symm⟩

/-- The first ⌊b/2⌋ vertices have two outer edges each. Their order can
be chosen freely. The fifth edge, when present alone, remains at vertex 2. -/
structure OSDisk (H : Frame V) (D : Finset V) (b : ℕ) (d : ℕ → V) : Prop where
  model : (H.restrict D).Models (disk b) d
  arrange : ∀ p : ℕ → V, (range (b/2)).image p = (range (b/2)).image d →
    ∃ u, (H.restrict D).Models (disk b) u ∧
      (∀ j < b/2, u j = p j) ∧ (b = 5 → u 2 = d 2)

private theorem pair_order (hy : y ∈ H.nb x) : ∃ d, OSDisk H {x,y} 4 d := by
  refine ⟨_,pair_rows hy,?_⟩
  intro p hp
  have he : (range 2).image (fun n => [x,y].getD n x) = ({x,y} : Finset V) := by
    rw [show range 2 = {0,1} by decide,image_insert,image_singleton]
    rfl
  rcases two_orders (H.ne hy) (hp.trans he) with ⟨e,f⟩|⟨e,f⟩
  · refine ⟨_,pair_rows hy,?_,by simp⟩
    intro n hn
    change n < 2 at hn
    interval_cases n
    · exact e.symm
    · exact f.symm
  · refine ⟨fun n => [y,x].getD n y,?_,?_,by simp⟩
    · rw [pair_comm x y]
      exact pair_rows (H.symm hy)
    intro n hn
    change n < 2 at hn
    interval_cases n
    · exact e.symm
    · exact f.symm

private theorem star_order {a : V} (ha : a ∈ H.verts) (hc : H.Cubic)
    (hs : ∀ x ∈ H.nb a, ∀ y ∈ H.nb a, y ∉ H.nb x) :
    ∃ d, OSDisk H (insert a (H.nb a)) 6 d := by
  obtain ⟨x,y,z,_,_,_,hn⟩ := card_eq_three.mp (hc a ha)
  refine ⟨_,star_rows ha hc hs hn,?_⟩
  intro p hp
  change (range 3).image p = (range 3).image _ at hp
  rw [show range 3 = {0,1,2} by decide,image_insert,image_insert,image_singleton,
    image_insert,image_insert,image_singleton] at hp
  have he : H.nb a = {p 0,p 1,p 2} := hn.trans hp.symm
  refine ⟨_,star_rows ha hc hs he,?_,by simp⟩
  intro n h
  change n < 3 at h
  interval_cases n <;> rfl

private theorem triangle_order (h : H.Legs i j k I J K) (hn : J ∉ H.nb I) :
    ∃ d, OSDisk H {i,j,k,I,J} 5 d := by
  refine ⟨_,triangle_rows h hn,?_⟩
  intro p hp
  have he : (range 2).image (fun n => [I,J,k,i,j].getD n k) = ({I,J} : Finset V) := by
    rw [show range 2 = {0,1} by decide,image_insert,image_singleton]
    rfl
  rcases two_orders h.neIJ (hp.trans he) with ⟨e,f⟩|⟨e,f⟩
  · refine ⟨_,triangle_rows h hn,?_,fun _ => rfl⟩
    intro n hu
    change n < 2 at hu
    interval_cases n
    · exact e.symm
    · exact f.symm
  · refine ⟨fun n => [J,I,k,j,i].getD n k,?_,?_,fun _ => rfl⟩
    · rw [insert_comm i j,pair_comm I J]
      exact triangle_rows h.flip (fun e => hn (H.symm e))
    intro n hu
    change n < 2 at hu
    interval_cases n
    · exact e.symm
    · exact f.symm

theorem Region.os_width (hd : R.Region D) :
    R.crossing D = 4 ∨ R.crossing D = 5 ∨ R.crossing D = 6 := by
  have := hd.width
  omega

theorem Region.os_order (hd : R.Region D) (h : LargeBad R) :
    ∃ d, OSDisk R.core D (R.crossing D) d := by
  rcases hd.shape with ⟨x,y,l,rfl,p,_⟩|⟨_,hs|ht⟩
  · rw [R.crossing_arm h.simple p]
    exact pair_order (R.core_mem_iff_arm.mpr ⟨l,p⟩)
  · rw [hs.cross]
    obtain ⟨a,ha,rfl,hn,_⟩ := hs.center
    exact star_order ha h.cubic hn
  · rw [ht.cross]
    obtain ⟨i,j,k,I,J,K,g,rfl,hn,_⟩ := ht.center
    exact triangle_order g hn

theorem Region.os_disk (hd : R.Region D) (h : LargeBad R) :
    ∃ d, (R.core.restrict D).Models (disk (R.crossing D)) d := by
  obtain ⟨d,m⟩ := hd.os_order h
  exact ⟨d,m.model⟩

end Chroma.Frame.Routes
end

/- OSPair -/
section
namespace Chroma.Frame.Routes
open Finset OS
variable {V : Type} [DecidableEq V] {G H : Frame V} {R : G.Routes} {D : Finset V}
  {s : Table} {d v : ℕ → V} {b : ℕ}

theorem disk_rows (hb : b = 4 ∨ b = 5 ∨ b = 6) :
    WellFormed (disk b) ∧ b/2 ≤ (disk b).length ∧ (b = 5 → 2 < (disk b).length) ∧
    ∀ i < (disk b).length, 3 - (typed (disk b) i).card =
      if i < b/2 then 2 else if b = 5 ∧ i = 2 then 1 else 0 := by
  rcases hb with rfl|rfl|rfl <;> unfold WellFormed <;> decide

/-- Retain only vertices meeting the cut. The first group consists of
double ports. A triangular disk has one more port of multiplicity one. -/
theorem OSDisk.supply (m : OSDisk H D b d) (hc : H.Cubic) (hd : D ⊆ H.verts)
    (hb : b = 4 ∨ b = 5 ∨ b = 6) (hv : (H.restrict (H.verts \ D)).Models s v)
    (hw : WellFormed s) :
    let X := (range (b/2)).image d
    X.card = b/2 ∧ (∀ x ∈ X, (H.nb x \ D).card = 2) ∧
      (b = 5 → d 2 ∉ X ∧ (H.nb (d 2) \ D).card = 1) ∧
      Supply H s v (if b = 5 then insert (d 2) X else X) (slots s) := by
  obtain ⟨wf,le,lt,ht⟩ := disk_rows hb
  have mem (i) (hi : i < b/2) := mem_range.mpr (hi.trans_le le)
  have inj : Set.InjOn d (↑(range (b/2)) : Set ℕ) :=
    fun i hi j hj => m.model.inj (mem i (mem_range.mp hi)) (mem j (mem_range.mp hj))
  let X := (range (b/2)).image d
  let U := if b = 5 then insert (d 2) X else X
  have hot (i) (hi : i < (disk b).length) :
      (H.nb (d i) \ D).card = if i < b/2 then 2 else if b = 5 ∧ i = 2 then 1 else 0 :=
    (outside_card hc m.model wf hi).trans (ht i hi)
  refine ⟨(card_image_of_injOn inj).trans (card_range _),?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hi := mem_range.mp hi
    rw [hot i (hi.trans_le le),ite_eq_left hi]
  · intro e
    refine ⟨?_,?_⟩
    · intro h
      obtain ⟨i,hi,eq⟩ := mem_image.mp h
      have := m.model.inj (mem i (mem_range.mp hi)) (mem_range.mpr (lt e)) eq
      have := mem_range.mp hi
      omega
    · rw [hot 2 (lt e),e]
      decide
  have hu (x) : x ∈ U ↔ x ∈ X ∨ (b = 5 ∧ x = d 2) := by
    by_cases e : b = 5 <;> simp [U,e,or_comm]
  have hsub : U ⊆ D := by
    intro x hx
    rw [← H.restrict_verts hd,m.model.verts]
    rcases (hu x).mp hx with h|⟨e,rfl⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_image_of_mem _ (mem i (mem_range.mp hi))
    · exact mem_image_of_mem _ (mem_range.mpr (lt e))
  have init := Supply.initial hc hv hw
  refine ⟨init.small,?_⟩
  intro j hj
  have ho := (mem_sdiff.mp (mem_inter.mp
    (hv.copy.verts (mem_image_of_mem v (mem_range.mpr hj)))).2).2
  have he : H.nb (v j) ∩ D = H.nb (v j) ∩ U := by
    refine Subset.antisymm ?_ (fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,hsub (mem_inter.mp h).2⟩)
    intro x hx
    obtain ⟨ha,hx⟩ := mem_inter.mp hx
    rw [← H.restrict_verts hd,m.model.verts] at hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hn := card_pos.mpr (show (H.nb (d i) \ D).Nonempty from
      ⟨v j,mem_sdiff.mpr ⟨H.symm ha,ho⟩⟩)
    rw [hot i (mem_range.mp hi)] at hn
    refine mem_inter.mpr ⟨ha,(hu _).mpr ?_⟩
    split at hn
    · exact .inl (mem_image_of_mem _ (mem_range.mpr (by assumption)))
    split at hn
    · rename_i h
      exact .inr ⟨h.1,congrArg d h.2⟩
    omega
  exact (init.count j hj).trans (congrArg card he)

theorem OSDisk.paired (m : OSDisk H D b d) (hc : H.Cubic) (hd : D ⊆ H.verts)
    (hb : b = 4 ∨ b = 5 ∨ b = 6) (hv : (H.restrict (H.verts \ D)).Models s v)
    (hw : WellFormed s) :
    ∃ w ∈ pairs b (slots s), ∃ u, (H.restrict D).Models (disk b) u ∧
      (∀ j < b, w.getD j 0 < s.length ∧ v (w.getD j 0) ∈ H.nb (u (j/2))) ∧
      (∀ j, 2*j+1 < b → w.getD (2*j) 0 ≠ w.getD (2*j+1) 0) := by
  obtain ⟨size,dbl,solo,sup⟩ := m.supply hc hd hb hv hw
  by_cases e : b = 5
  · subst b
    rw [ite_eq_left rfl] at sup
    obtain ⟨ha,hc⟩ := solo rfl
    obtain ⟨a,hm,hadj,rest⟩ := sup.single hv (mem_insert_self _ _) hc
    rw [erase_insert ha] at rest
    obtain ⟨w,hw,p,hp,hl,he,hn⟩ := rest.order hv size dbl
    obtain ⟨u,hu,hu₁,hu₂⟩ := m.arrange p hp
    refine ⟨w ++ [a],?_,u,hu,?_,?_⟩
    · rw [pairs,ite_eq_left rfl]
      exact List.mem_flatMap.mpr ⟨a,hm,List.mem_map.mpr ⟨w,hw,rfl⟩⟩
    · intro j hj
      by_cases h : j < 4
      · rw [List.getD_append _ _ _ _ (by omega),hu₁ _ (by omega)]
        exact he j h
      have : j = 4 := by omega
      subst j
      rw [List.getD_append_right _ _ _ _ (by omega),hl,show 4/2 = 2 by decide,hu₂ rfl]
      exact ⟨sup.small a hm,hadj⟩
    · intro j hj
      rw [List.getD_append _ _ _ _ (by omega),List.getD_append _ _ _ _ (by omega)]
      exact hn j (by omega)
  rw [ite_eq_right e] at sup
  obtain ⟨w,hw,p,hp,_,he,hn⟩ := sup.order hv size dbl
  obtain ⟨u,hu,hu₁,_⟩ := m.arrange p hp
  refine ⟨w,by rw [pairs,ite_eq_right e]; exact hw,u,hu,?_,?_⟩
  · intro j hj
    rw [hu₁ _ (by omega)]
    exact he j (by omega)
  · exact fun j hj => hn j (by omega)

theorem Region.os_pair (hd : R.Region D) (h : LargeBad R)
    (hv : (R.skeleton D).Models s v) (hw : WellFormed s) :
    ∃ w ∈ pairs (R.crossing D) (slots s), ∃ d, (R.core.restrict D).Models (disk (R.crossing D)) d ∧
      (∀ j < R.crossing D, w.getD j 0 < s.length ∧ v (w.getD j 0) ∈ R.core.nb (d (j/2))) ∧
      (∀ j, 2*j+1 < R.crossing D → w.getD (2*j) 0 ≠ w.getD (2*j+1) 0) := by
  obtain ⟨d,m⟩ := hd.os_order h
  exact m.paired h.cubic hd.sub hd.os_width hv hw

end Chroma.Frame.Routes
end

/- FlexibleRegion -/
section
/-! Branches incident with a block whose expansion is not an odd ring. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {D S T : Finset V} {r a : V}

/-- Normalize the actual colour and the replacement colour at one contact. -/
theorem Flexible.retarget {c alt : V → Hue} {f p q : Hue} {z : V}
    (h : G.Flexible S r a c alt f) (hz : z ∈ G.cutTips S) (hn : z ≠ r)
    (hp : p ≠ topHue) (hq : q ≠ topHue) (hne : p ≠ q) :
    ∃ d b t, G.Flexible S r a d b t ∧ d z = p ∧ b z = q := by
  obtain ⟨hc,ha,hd⟩ := h.tips z hz hn
  obtain ⟨e,he,ep,eq⟩ := move_finite_pair hc ha hp hq hd hne
  exact ⟨_,_,_,h.permute e he,ep,eq⟩

/-- Alternatively, prescribe the one forbidden finite hue at the root. -/
theorem Flexible.reban {c alt : V → Hue} {f b : Hue} (h : G.Flexible S r a c alt f)
    (hb : b ≠ topHue) : ∃ d u, G.Flexible S r a d u b := by
  have he : Equiv.swap f b topHue = topHue := Equiv.swap_apply_of_ne_of_ne h.ban.symm hb.symm
  have hh := h.permute _ he
  rw [Equiv.swap_apply_left] at hh
  exact ⟨_,_,hh⟩

/-- A finite root colour would allow two soft shores to be joined. -/
theorem Bridge.topRoot_of_soft_block (hb : G.Bridge S r a) (hl : G.Linked 1)
    (hp : G.BlocksLive) (hn : ¬ G.Filled) (ht : G.Block T) (ha : a ∈ T)
    (hs : (G.restrict T).SoftAll) : (G.restrict S).TopRoot r := by
  have hsub := hb.swap.block_subset ht ha hb.dst
  have hd : ((G.restrict T).nb a).card ≤ 2 := by
    rw [← G.restrict_restrict hsub]
    exact (card_le_card ((G.restrict (G.verts \ S)).restrict_sub T a)).trans hb.swap.port
  have hsoft := hb.swap.soft_of_block hl hp ht ha
    (hs a (mem_inter.mpr ⟨ht.2.1 ha,ha⟩) hd)
  obtain ⟨c,t,hf,hr⟩ := hb.live_of_blocks hl hp
  exact ⟨c,t,hf,by
    by_contra hc
    exact hn (hb.soft_soft ⟨c,t,hf,hc,hr⟩ hsoft),hr⟩

namespace Routes.Region

theorem branch_topRoot (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (ht : (R.skeleton D).Block T) (hr : ¬ (G.restrict (R.zone T)).OddRing)
    (hb : (R.remainder D).Bridge S r a) (ha : a ∈ R.zone T) :
    (G.restrict S).TopRoot r := by
  obtain ⟨hp,hl,hn⟩ := hd.data h kc
  have hz := hd.lift_block h ht
  rw [← hd.restrict_lift ht] at hr
  have hs : S ⊆ G.verts \ R.zone D := hb.sub.trans inter_subset_right
  rw [← G.restrict_restrict hs]
  exact hb.topRoot_of_soft_block hl hp.live hn hz ha (hp.nonring hl hn hz hr)

theorem flexible (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (ht : (R.skeleton D).Block T) (hr : ¬ (G.restrict (R.zone T)).OddRing)
    (hb : (R.remainder D).Bridge S r a) (ha : a ∈ R.zone T) :
    ∃ c alt f, G.Flexible S r a c alt f :=
  (hd.branch_topRoot h kc ht hr hb ha).flexible (hb.sub.trans inter_subset_left)
    (mem_sdiff.mpr ⟨G.restrict_sub _ _ hb.edge,(mem_sdiff.mp hb.dst).2⟩)

theorem flexible_branches (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (ht : (R.skeleton D).Block T) (hr : ¬ (G.restrict (R.zone T)).OddRing)
    (B : (R.remainder D).Branches (R.zone T)) :
    ∃ (c alt : V → V → Hue) (f : V → Hue), ∀ u ∈ (R.remainder D).cutTips (R.zone T),
      G.Flexible (B.part u) (B.root u) u (c u) (alt u) (f u) := by
  have each (u : V) (hu : u ∈ (R.remainder D).cutTips (R.zone T)) :=
    hd.flexible h kc ht hr (B.bridge u hu) ((R.remainder D).mem_cutTips.mp hu).1
  choose! c alt f hf using each
  exact ⟨c,alt,f,hf⟩

end Routes.Region
end Chroma.Frame
end

/- OSPairSortDef -/
section
namespace Chroma.Frame.Routes
open Finset OS
variable {V : Type} [DecidableEq V] {G : Frame V}

/-- Number the actual edges leaving the expanded disk. The label of an
edge is read at the exterior endpoint and may occur more than once. -/
structure SortedDisk (R : G.Routes) (D : Finset V)
    (label : V → ℕ) (d y : ℕ → V) : Prop where
  model : (R.core.restrict D).Models (disk (R.crossing D)) d
  edge : ∀ i < R.crossing D, d (i/2) ∈ D ∧ y i ∈ G.nb (d (i/2)) \ R.zone D
  diff : ∀ j < R.crossing D / 2, y (2*j) ≠ y (2*j+1)
  cover : ∀ x ∈ R.zone D, ∀ z ∈ G.nb x \ R.zone D,
    ∃ i < R.crossing D, d (i/2) = x ∧ y i = z
  uniq : ∀ i < R.crossing D, ∀ j < R.crossing D,
    d (i/2) = d (j/2) → y i = y j → i = j
  inner : ∀ j < R.crossing D / 2, label (y (2*j)) ≤ label (y (2*j+1))
  lex : ∀ i j, i < j → j < R.crossing D / 2 →
    label (y (2*i)) < label (y (2*j)) ∨
    (label (y (2*i)) = label (y (2*j)) ∧ label (y (2*i+1)) ≤ label (y (2*j+1)))

end Chroma.Frame.Routes
end

/- BranchContact -/
section
/-! Interface between the deleted region, the selected block and its branches. -/
namespace Chroma.Frame.Routes.Region
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {D T : Finset V} {u x y : V}

theorem branches (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (ht : (R.skeleton D).Block T) (hn : 1 < T.card) :
    Nonempty ((R.remainder D).Branches (R.zone T)) :=
  (hd.data h kc).2.1.branches (hd.lift_block h ht) (hn.trans_le (card_le_card R.zone_in))

theorem branch_sub (B : (R.remainder D).Branches (R.zone T))
    (hu : u ∈ (R.remainder D).cutTips (R.zone T)) :
    B.part u ⊆ G.verts \ R.zone D :=
  (B.bridge u hu).sub.trans inter_subset_right

theorem branch_avoids (B : (R.remainder D).Branches (R.zone T))
    (hu : u ∈ (R.remainder D).cutTips (R.zone T)) (hx : x ∈ D) : x ∉ B.part u :=
  fun hm => (mem_sdiff.mp (branch_sub B hu hm)).2 (R.zone_in hx)

theorem tip_avoids (hu : u ∈ (R.remainder D).cutTips (R.zone T)) : u ∉ D :=
  by
    obtain ⟨y,hy⟩ := ((R.remainder D).mem_cutTips.mp hu).2
    exact fun hm => (mem_sdiff.mp (G.restrict_mem.mp (mem_sdiff.mp hy).1).1).2 (R.zone_in hm)

/-- An edge leaving a branch goes back to the block along its bridge,
or is incident to an actual vertex of D. -/
theorem branch_exit (hd : R.Region D) (B : (R.remainder D).Branches (R.zone T))
    (hu : u ∈ (R.remainder D).cutTips (R.zone T)) (hx : x ∈ B.part u)
    (hy : y ∉ B.part u) (he : y ∈ G.nb x) : (x = B.root u ∧ y = u) ∨ y ∈ D := by
  by_cases hm : y ∈ R.zone D
  · exact .inr (by_contra fun e => (mem_sdiff.mp (branch_sub B hu hx)).2
      (R.zone_inside hd.sub hm e (G.symm he)))
  exact .inl ((B.bridge u hu).only hx hy (G.restrict_mem.mpr
    ⟨branch_sub B hu hx,he,mem_sdiff.mpr ⟨G.sub he,hm⟩⟩))

theorem branch_root_exit (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (ht : (R.skeleton D).Block T) (hr : ¬ (G.restrict (R.zone T)).OddRing)
    (B : (R.remainder D).Branches (R.zone T))
    (hu : u ∈ (R.remainder D).cutTips (R.zone T)) :
    G.nb (B.root u) \ B.part u = {u} := by
  have hb := B.bridge u hu
  have hv := (hd.branch_topRoot h kc ht hr hb ((R.remainder D).mem_cutTips.mp hu).1).degree
  rw [G.restrict_nb hb.src] at hv
  have := card_sdiff_add_card_inter (G.nb (B.root u)) (B.part u)
  have := G.bound (B.root u)
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_sdiff.mpr
    ⟨G.restrict_sub _ _ hb.edge,(mem_sdiff.mp hb.dst).2⟩)) (by rw [card_singleton]; omega)).symm

theorem branch_port (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (ht : (R.skeleton D).Block T) (hr : ¬ (G.restrict (R.zone T)).OddRing)
    (B : (R.remainder D).Branches (R.zone T))
    (hu : u ∈ (R.remainder D).cutTips (R.zone T)) (hx : x ∈ B.part u)
    (hy : y ∉ B.part u) (he : y ∈ G.nb x) :
    (x = B.root u ∧ y = u) ∨ (x ≠ B.root u ∧ y ∈ D) := by
  by_cases hx' : x = B.root u
  · subst x
    have hm := mem_sdiff.mpr ⟨he,hy⟩
    rw [hd.branch_root_exit h kc ht hr B hu,mem_singleton] at hm
    exact .inl ⟨rfl,hm⟩
  exact .inr ⟨hx',(hd.branch_exit B hu hx hy he).resolve_left fun h' => hx' h'.1⟩

theorem exit_joints (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (ht : (R.skeleton D).Block T) (hr : ¬ (G.restrict (R.zone T)).OddRing)
    (hx : x ∈ R.zone T) (hy : y ∉ R.zone T) (he : y ∈ G.nb x) :
    x ∈ T ∧ y ∈ G.joints := by
  have hs := (hd.shore h ht).1.1
  have hm : x ∈ T := by_contra fun hn => hy (R.zone_inside hs hx hn he)
  have hout : R.dst x y ∉ T := mt (R.zone_touch hs hm he).mpr hy
  have ha := hd.direct_of_nonring h kc ht hr (R.arm (hs hm) he) hm hout
  have hb := R.head (hs hm) he
  rw [ha,List.headD_nil] at hb
  exact ⟨hm,hb ▸ R.dst_joint (hs hm) he⟩

theorem branch_joints (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (ht : (R.skeleton D).Block T) (hr : ¬ (G.restrict (R.zone T)).OddRing)
    (B : (R.remainder D).Branches (R.zone T))
    (hu : u ∈ (R.remainder D).cutTips (R.zone T)) :
    u ∈ T ∧ B.root u ∈ G.joints :=
  hd.exit_joints h kc ht hr ((R.remainder D).mem_cutTips.mp hu).1 (B.root_out hu)
    (G.symm (G.restrict_sub _ _ (B.bridge u hu).edge))

theorem zone_exit_le (hd : R.Region D) (h : LargeBad R)
    (ht : (R.skeleton D).Block T) (hn : 1 < T.card) (hx : x ∈ R.zone T) :
    (G.nb x \ R.zone T).card ≤ 1 := by
  have hl := (hd.lift_block h ht).2.2.1
  rw [hd.restrict_lift ht] at hl
  have hv := G.restrict_verts (R.zone_sub (hd.shore h ht).1.1)
  have h2 := hl.degree (x := x) (by rw [hv]; exact hn.trans_le (card_le_card R.zone_in))
    (by rwa [hv])
  rw [G.restrict_nb hx] at h2
  have := G.bound x
  have := card_sdiff_add_card_inter (G.nb x) (R.zone T)
  omega

theorem zone_exit (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (ht : (R.skeleton D).Block T) (hn : 1 < T.card) (hr : ¬ (G.restrict (R.zone T)).OddRing)
    (B : (R.remainder D).Branches (R.zone T))
    (hx : x ∈ R.zone T) (hy : y ∉ R.zone T) (he : y ∈ G.nb x) :
    x ∈ T ∧ ((x ∈ (R.remainder D).cutTips (R.zone T) ∧ y = B.root x) ∨
      (x ∉ (R.remainder D).cutTips (R.zone T) ∧ y ∈ D)) := by
  obtain ⟨hx',hj⟩ := hd.exit_joints h kc ht hr hx hy he
  refine ⟨hx',?_⟩
  by_cases hu : x ∈ (R.remainder D).cutTips (R.zone T)
  · exact .inl ⟨hu,card_le_one_iff.mp (hd.zone_exit_le h ht hn hx)
      (mem_sdiff.mpr ⟨he,hy⟩)
      (mem_sdiff.mpr ⟨G.symm (G.restrict_sub _ _ (B.bridge x hu).edge),B.root_out hu⟩)⟩
  refine .inr ⟨hu,?_⟩
  by_contra hd'
  have hx'' := (mem_inter.mp ((hd.lift_block h ht).2.1 hx)).2
  exact hu ((R.remainder D).mem_cutTips.mpr ⟨hx,⟨y,mem_sdiff.mpr
    ⟨G.restrict_mem.mpr ⟨hx'',he,R.residue_joint hd.sub (mem_sdiff.mpr ⟨hj,hd'⟩)⟩,hy⟩⟩⟩)

/-- Classify each edge leaving D. Each genuine branch has a unique index,
and the branch contacts avoid the branch root. -/
theorem region_exit (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (ht : (R.skeleton D).Block T) (hn : 1 < T.card) (hr : ¬ (G.restrict (R.zone T)).OddRing)
    (B : (R.remainder D).Branches (R.zone T))
    (hx : x ∈ R.zone D) (hy : y ∉ R.zone D) (he : y ∈ G.nb x) :
    x ∈ D ∧ ((y ∈ T ∧ y ∉ (R.remainder D).cutTips (R.zone T)) ∨
      ∃! u, u ∈ (R.remainder D).cutTips (R.zone T) ∧ y ∈ B.part u ∧ y ≠ B.root u) := by
  have hx' : x ∈ D := by_contra fun e => hy (R.zone_inside hd.sub hx e he)
  have hy' : y ∈ (R.remainder D).verts := mem_inter.mpr
    ⟨G.sub he,mem_sdiff.mpr ⟨G.sub he,hy⟩⟩
  rw [B.cover,mem_union] at hy'
  refine ⟨hx',?_⟩
  rcases hy' with hy' | hy'
  · have hx'' : x ∉ R.zone T := fun e =>
      (mem_sdiff.mp (mem_inter.mp ((hd.lift_block h ht).2.1 e)).2).2 hx
    obtain ⟨hty,ha⟩ := hd.zone_exit h kc ht hn hr B hy' hx'' (G.symm he)
    exact .inl ⟨hty,(ha.resolve_left fun e => branch_avoids B e.1 hx'
      (e.2.symm ▸ (B.bridge y e.1).src)).1⟩
  obtain ⟨u,hu,hyu⟩ := mem_biUnion.mp hy'
  have ha := hd.branch_port h kc ht hr B hu hyu (branch_avoids B hu hx') (G.symm he)
  refine .inr ⟨u,⟨hu,hyu,(ha.resolve_left fun e => tip_avoids hu (e.2 ▸ hx')).1⟩,?_⟩
  intro v hv
  by_contra hvu
  exact disjoint_left.mp (B.separate v hv.1 u hu hvu) hv.2.1 hyu

end Chroma.Frame.Routes.Region
end

/- BranchCount -/
section
/-! Counting the actual contacts with D, including multiple edges to the
same vertex of D whenever the cut conditions allow them. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G H : Frame V} {R : G.Routes}
  {D T U Z : Finset V} {u x y : V}

/-- The disjoint covering property suffices to identify all exits of Z. -/
theorem Branches.out_edge (B : H.Branches Z) (hx : x ∈ Z) (hy : y ∉ Z)
    (he : y ∈ H.nb x) : x ∈ H.cutTips Z ∧ y = B.root x := by
  have hv := H.sub he
  rw [B.cover,mem_union] at hv
  obtain ⟨u,hu,hyu⟩ := mem_biUnion.mp (hv.resolve_left hy)
  obtain ⟨he',rfl⟩ := (B.bridge u hu).only hyu (disjoint_left.mp (B.away u hu) hx) (H.symm he)
  exact ⟨hu,he'⟩

theorem Branches.center_cross (B : H.Branches Z) :
    H.cross Z = (H.cutTips Z).card := by
  refine (H.cutTips_card fun x hx => ?_).symm
  apply card_le_one_iff.mpr
  intro a b ha hb
  exact (B.out_edge hx (mem_sdiff.mp ha).2 (mem_sdiff.mp ha).1).2.trans
    (B.out_edge hx (mem_sdiff.mp hb).2 (mem_sdiff.mp hb).1).2.symm

/-- Partitioning the cut of U charges one edge twice for each bridge. -/
theorem Branches.cross_total (B : (G.restrict U).Branches Z) (hs : U ⊆ G.verts)
    (hm : ∀ u ∈ (G.restrict U).cutTips Z, 2 ≤ G.cross (B.part u)) :
    G.cross Z + ∑ u ∈ (G.restrict U).cutTips Z, (G.cross (B.part u) - 2) = G.cross U := by
  let f := fun x => (G.nb x \ U).card
  have hz : Z ⊆ U := by
    rw [← G.restrict_verts hs,B.cover]
    exact subset_union_left
  have he (u : V) (hu : u ∈ (G.restrict U).cutTips Z) :
      ∑ x ∈ B.part u, f x = (G.cross (B.part u) - 2) + 1 := by
    have hb := B.bridge u hu
    have hc := G.cross_restrict_add_out (hb.sub.trans inter_subset_right)
    rw [hb.cross_eq_one] at hc
    have := hm u hu
    unfold f
    omega
  have hc := B.sum_verts f
  rw [G.restrict_verts hs,sum_congr rfl he,sum_add_distrib,sum_const,smul_eq_mul,
    mul_one] at hc
  rw [G.cross_restrict_add_out hz,B.center_cross]
  unfold f at hc
  unfold cross at hc ⊢
  omega

namespace Routes.Region

theorem branch_count (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (ht : (R.skeleton D).Block T) (hr : ¬ (G.restrict (R.zone T)).OddRing)
    (B : (R.remainder D).Branches (R.zone T))
    (hu : u ∈ (R.remainder D).cutTips (R.zone T)) :
    G.cross (B.part u) = (∑ x ∈ D, (G.nb x ∩ B.part u).card) + 1 := by
  have hb := B.bridge u hu
  have hn := tip_avoids hu
  have hs : B.part u ⊆ G.verts := hb.sub.trans inter_subset_left
  have he : insert u D ⊆ G.verts \ B.part u := by
    refine insert_subset (mem_sdiff.mpr ⟨G.sub (G.restrict_sub _ _ hb.edge),
      (mem_sdiff.mp hb.dst).2⟩) ?_
    exact fun _ hx => mem_sdiff.mpr ⟨(mem_filter.mp (hd.sub hx)).1,branch_avoids B hu hx⟩
  have ha : G.nb u ∩ B.part u = {B.root u} := by
    ext y
    rw [mem_inter,mem_singleton]
    constructor
    · rintro ⟨hy,hy'⟩
      have ho := hd.branch_exit B hu hy' (mem_sdiff.mp hb.dst).2 (G.symm hy)
      exact (ho.resolve_right hn).1
    · rintro rfl
      exact ⟨G.symm (G.restrict_sub _ _ hb.edge),hb.src⟩
  rw [G.cross_at_receivers hs he,sum_insert hn,ha,card_singleton,add_comm]
  intro a b ha hb hb'
  exact mem_insert.mpr ((hd.branch_port h kc ht hr B hu ha hb' hb).imp And.right And.right)

theorem branch_three (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (ht : (R.skeleton D).Block T) (hr : ¬ (G.restrict (R.zone T)).OddRing)
    (B : (R.remainder D).Branches (R.zone T))
    (hu : u ∈ (R.remainder D).cutTips (R.zone T)) : 3 ≤ G.cross (B.part u) := by
  have hb := B.bridge u hu
  obtain ⟨htu,hj⟩ := hd.branch_joints h kc ht hr B hu
  exact h.stable.cross_of_joints (hb.sub.trans inter_subset_left) hj hb.src
    ((hd.shore h ht).1.1 htu) (mem_sdiff.mp hb.dst).2

theorem branch_total (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (ht : (R.skeleton D).Block T) (hr : ¬ (G.restrict (R.zone T)).OddRing)
    (B : (R.remainder D).Branches (R.zone T)) :
    R.crossing T + ∑ u ∈ (R.remainder D).cutTips (R.zone T), (G.cross (B.part u) - 2) =
      R.crossing D := by
  rw [← R.zone_cross (hd.shore h ht).1.1,← R.zone_cross hd.sub,
    ← G.cross_compl (R.zone_sub hd.sub)]
  exact B.cross_total sdiff_subset fun _ hu => le_trans (by decide : 2 ≤ 3)
    (hd.branch_three h kc ht hr B hu)

/-- Two contacts from a single three-edge shore cannot meet the same
deleted vertex. Otherwise adding that vertex would give a cut of size two. -/
theorem branch_distinct (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (ht : (R.skeleton D).Block T) (hr : ¬ (G.restrict (R.zone T)).OddRing)
    (B : (R.remainder D).Branches (R.zone T))
    (hu : u ∈ (R.remainder D).cutTips (R.zone T)) (hq : G.cross (B.part u) = 3)
    (hx : x ∈ D) : (G.nb x ∩ B.part u).card ≤ 1 := by
  have hb := B.bridge u hu
  have hs : B.part u ⊆ G.verts := hb.sub.trans inter_subset_left
  have hux : u ∉ insert x (B.part u) := fun h' => (mem_insert.mp h').elim
    (fun e => tip_avoids hu (e.symm ▸ hx)) (mem_sdiff.mp hb.dst).2
  have hj := (hd.shore h ht).1.1 (hd.branch_joints h kc ht hr B hu).1
  have hx' := (mem_filter.mp (hd.sub hx)).1
  have := h.stable.cross_of_joints (insert_subset hx' hs) (hd.sub hx)
    (mem_insert_self ..) hj hux
  have := G.cross_insert_balance hs hx' (branch_avoids B hu hx)
  have := G.bound x
  omega

end Routes.Region
end Chroma.Frame
end

/- BranchBounds -/
section
/-! Bounds on the number of branches and actual contacts for a
non-ring block with at least four exits. -/
namespace Chroma.Frame.Routes.Region
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {D T : Finset V} {u : V}
  (hd : R.Region D) (h : LargeBad R) (kc : G.Below) (ht : (R.skeleton D).Block T)
  (hr : ¬ (G.restrict (R.zone T)).OddRing) (hw : 4 ≤ R.crossing T)
  (B : (R.remainder D).Branches (R.zone T))

include hd h kc ht hr B

theorem contact_total :
    R.crossing T + ∑ u ∈ (R.remainder D).cutTips (R.zone T),
      ((∑ x ∈ D, (G.nb x ∩ B.part u).card) - 1) = R.crossing D := by
  refine Eq.trans ?_ (hd.branch_total h kc ht hr B)
  congr 1
  refine sum_congr rfl fun u hu => ?_
  rw [hd.branch_count h kc ht hr B hu]
  omega

theorem branch_excess :
    R.crossing T + ((R.remainder D).cutTips (R.zone T)).card +
      ∑ u ∈ (R.remainder D).cutTips (R.zone T), (G.cross (B.part u) - 3) =
      R.crossing D := by
  have he (u : V) (hu : u ∈ (R.remainder D).cutTips (R.zone T)) :
      G.cross (B.part u) - 2 = 1 + (G.cross (B.part u) - 3) := by
    have := hd.branch_three h kc ht hr B hu
    omega
  have hc := hd.branch_total h kc ht hr B
  rw [sum_congr rfl he,sum_add_distrib,sum_const,smul_eq_mul,mul_one,← add_assoc] at hc
  exact hc

include hw

theorem branch_card_le : ((R.remainder D).cutTips (R.zone T)).card ≤ 2 := by
  have := hd.branch_excess h kc ht hr B
  have := hd.width
  omega

private theorem branch_member_bound (hu : u ∈ (R.remainder D).cutTips (R.zone T)) :
    G.cross (B.part u) + ((R.remainder D).cutTips (R.zone T)).card ≤ 5 := by
  have hi : G.cross (B.part u) - 3 ≤
      ∑ v ∈ (R.remainder D).cutTips (R.zone T), (G.cross (B.part v) - 3) :=
    single_le_sum (f := fun v => G.cross (B.part v) - 3) (fun _ _ => Nat.zero_le _) hu
  have := hd.branch_excess h kc ht hr B
  have := hd.width
  omega

theorem branch_cross (hu : u ∈ (R.remainder D).cutTips (R.zone T)) :
    G.cross (B.part u) = 3 ∨ G.cross (B.part u) = 4 := by
  have := hd.branch_member_bound h kc ht hr hw B hu
  have := card_pos.mpr (show ((R.remainder D).cutTips (R.zone T)).Nonempty from ⟨u,hu⟩)
  have := hd.branch_three h kc ht hr B hu
  omega

theorem contact_count (hu : u ∈ (R.remainder D).cutTips (R.zone T)) :
    (∑ x ∈ D, (G.nb x ∩ B.part u).card) = 2 ∨ (∑ x ∈ D, (G.nb x ∩ B.part u).card) = 3 := by
  have := hd.branch_cross h kc ht hr hw B hu
  have := hd.branch_count h kc ht hr B hu
  omega

theorem branch_pair (hI : ((R.remainder D).cutTips (R.zone T)).card = 2)
    (hu : u ∈ (R.remainder D).cutTips (R.zone T)) :
    G.cross (B.part u) = 3 ∧ ∀ x ∈ D, (G.nb x ∩ B.part u).card ≤ 1 := by
  have := hd.branch_member_bound h kc ht hr hw B hu
  have := hd.branch_three h kc ht hr B hu
  have he : G.cross (B.part u) = 3 := by omega
  exact ⟨he,fun _ => hd.branch_distinct h kc ht hr B hu he⟩

theorem contact_pair (hI : ((R.remainder D).cutTips (R.zone T)).card = 2)
    (hu : u ∈ (R.remainder D).cutTips (R.zone T)) :
    ∃ x ∈ D, ∃ y ∈ D, x ≠ y ∧ ∀ z ∈ D,
      (G.nb z ∩ B.part u).card = if z = x ∨ z = y then 1 else 0 := by
  obtain ⟨he,hc⟩ := hd.branch_pair h kc ht hr hw B hI hu
  rw [hd.branch_count h kc ht hr B hu] at he
  let A := D.filter fun z => (G.nb z ∩ B.part u).card = 1
  have ha : A.card = 2 := by
    calc
      _ = ∑ _ ∈ A, 1 := by simp
      _ = ∑ z ∈ D, (G.nb z ∩ B.part u).card := by
        unfold A
        rw [sum_filter]
        refine sum_congr rfl fun z hz => ?_
        have := hc z hz
        split <;> omega
      _ = 2 := by omega
  obtain ⟨x,y,hxy,heq⟩ := card_eq_two.mp ha
  have hsub : ({x,y} : Finset V) ⊆ D := heq ▸ (show A ⊆ D from filter_subset _ _)
  refine ⟨x,hsub (mem_insert_self ..),y,hsub (by simp),hxy,fun z hz => ?_⟩
  have hi : (G.nb z ∩ B.part u).card = 1 ↔ z = x ∨ z = y := by
    have hm : z ∈ A ↔ (G.nb z ∩ B.part u).card = 1 := by
      unfold A
      rw [mem_filter,and_iff_right hz]
    rw [← hm,heq,mem_insert,mem_singleton]
  by_cases hxy' : z = x ∨ z = y
  · exact (hi.mpr hxy').trans (ite_eq_left hxy').symm
  rw [ite_eq_right hxy']
  have := hc z hz
  have := mt hi.mp hxy'
  omega

end Chroma.Frame.Routes.Region
end

/- BranchProfile -/
section
/-! The local incidence profile of a chosen block and its hanging branches. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G H : Frame V} {R : G.Routes}
  {D T Z : Finset V} {u x : V}

theorem Branches.inter_card (B : H.Branches Z) (N : Finset V) :
    (N ∩ H.verts).card = (N ∩ Z).card + ∑ u ∈ H.cutTips Z, (N ∩ B.part u).card := by
  have hi (S : Finset V) : (N ∩ S).card = ∑ x ∈ S, if x ∈ N then 1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    congr 1
    ext x
    rw [mem_filter,mem_inter,and_comm]
  simp_rw [hi]
  exact B.sum_verts _

namespace Routes.Region

theorem branch_tip_subset :
    (R.remainder D).cutTips (R.zone T) ⊆ G.cutTips (R.zone T) := by
  intro u hu
  obtain ⟨hu,y,hy⟩ := (R.remainder D).mem_cutTips.mp hu
  obtain ⟨he,hy⟩ := mem_sdiff.mp hy
  exact G.mem_cutTips.mpr ⟨hu,⟨y,mem_sdiff.mpr ⟨G.restrict_sub _ _ he,hy⟩⟩⟩

variable (hd : R.Region D) (h : LargeBad R) (kc : G.Below) (ht : (R.skeleton D).Block T)
  (hn : 1 < T.card) (hr : ¬ (G.restrict (R.zone T)).OddRing) (hw : 4 ≤ R.crossing T)
  (B : (R.remainder D).Branches (R.zone T))

include hd h ht hn

theorem direct_card :
    (G.cutTips (R.zone T) \ (R.remainder D).cutTips (R.zone T)).card =
      R.crossing T - ((R.remainder D).cutTips (R.zone T)).card := by
  rw [card_sdiff_of_subset branch_tip_subset,G.cutTips_card (fun _ => hd.zone_exit_le h ht hn),
    R.zone_cross (hd.shore h ht).1.1]

include kc hr B

theorem direct_unique
    (hu : u ∈ G.cutTips (R.zone T) \ (R.remainder D).cutTips (R.zone T)) :
    ∃! x, x ∈ D ∧ x ∈ G.nb u := by
  obtain ⟨htip,hm⟩ := mem_sdiff.mp hu
  obtain ⟨hz,x,hx⟩ := G.mem_cutTips.mp htip
  obtain ⟨he,hx'⟩ := mem_sdiff.mp hx
  have ha := (hd.zone_exit h kc ht hn hr B hz hx' he).2
  refine ⟨x,⟨(ha.resolve_left fun e => hm e.1).2,he⟩,?_⟩
  intro y hy
  have hy' : y ∉ R.zone T := fun e =>
    (mem_sdiff.mp (mem_inter.mp ((hd.lift_block h ht).2.1 e)).2).2 (R.zone_in hy.1)
  exact card_le_one_iff.mp (hd.zone_exit_le h ht hn hz) (mem_sdiff.mpr ⟨hy.2,hy'⟩) hx

/-- Splitting the actual slots at one deleted joint. -/
theorem branch_slots (hx : x ∈ D) :
    (G.nb x \ R.zone D).card =
      (G.nb x ∩ (G.cutTips (R.zone T) \ (R.remainder D).cutTips (R.zone T))).card +
        ∑ u ∈ (R.remainder D).cutTips (R.zone T), (G.nb x ∩ B.part u).card := by
  have hv : G.nb x ∩ (R.remainder D).verts = G.nb x \ R.zone D := by
    rw [remainder,G.restrict_verts sdiff_subset]
    ext y
    rw [mem_inter,mem_sdiff,mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,G.sub h.1,h.2⟩⟩
  have hz : G.nb x ∩ R.zone T =
      G.nb x ∩ (G.cutTips (R.zone T) \ (R.remainder D).cutTips (R.zone T)) := by
    ext y
    rw [mem_inter,mem_inter,mem_sdiff]
    refine and_congr_right fun he => ⟨fun hy => ?_,fun h => (G.mem_cutTips.mp h.1).1⟩
    have hout : x ∉ R.zone T := fun hm =>
      (mem_sdiff.mp (mem_inter.mp ((hd.lift_block h ht).2.1 hm)).2).2 (R.zone_in hx)
    have ha := (hd.zone_exit h kc ht hn hr B hy hout (G.symm he)).2
    refine ⟨G.mem_cutTips.mpr ⟨hy,⟨x,mem_sdiff.mpr ⟨G.symm he,hout⟩⟩⟩,?_⟩
    exact (ha.resolve_left fun e => branch_avoids B e.1 hx
      (e.2.symm ▸ (B.bridge y e.1).src)).1
  rw [← hv,B.inter_card,hz]

omit hn in
/-- These three cases give the seven possible triples of exit count,
block width and branch count when the width is at least four. -/
theorem branch_cases (hw : 4 ≤ R.crossing T) :
    let I := (R.remainder D).cutTips (R.zone T)
    let q := fun u => ∑ x ∈ D, (G.nb x ∩ B.part u).card
    (I = ∅ ∧ R.crossing T = R.crossing D) ∨
    (∃ u, I = {u} ∧
      ((q u = 2 ∧ R.crossing T + 1 = R.crossing D) ∨
        (q u = 3 ∧ R.crossing T = 4 ∧ R.crossing D = 6))) ∨
    (I.card = 2 ∧ R.crossing T = 4 ∧ R.crossing D = 6 ∧
      ∀ u ∈ I, q u = 2 ∧ ∀ x ∈ D, (G.nb x ∩ B.part u).card ≤ 1) := by
  intro I q
  have he := hd.contact_total h kc ht hr B
  have hle : I.card ≤ 2 := hd.branch_card_le h kc ht hr hw B
  have hb := hd.width
  rcases I.eq_empty_or_nonempty with hem | hp
  · change R.crossing T + ∑ u ∈ I, (q u - 1) = R.crossing D at he
    rw [hem,sum_empty,add_zero] at he
    exact .inl ⟨hem,he⟩
  right
  by_cases hi : I.card = 1
  · obtain ⟨u,hu⟩ := card_eq_one.mp hi
    have hm : u ∈ I := hu.symm ▸ mem_singleton_self u
    have hc : q u = 2 ∨ q u = 3 := hd.contact_count h kc ht hr hw B hm
    change R.crossing T + ∑ u ∈ I, (q u - 1) = R.crossing D at he
    rw [hu,sum_singleton] at he
    exact .inl ⟨u,hu,by omega⟩
  have hi2 : I.card = 2 := by have := card_pos.mpr hp; omega
  have hl := hd.branch_excess h kc ht hr B
  rw [show ((R.remainder D).cutTips (R.zone T)).card = 2 from hi2] at hl
  refine .inr ⟨hi2,by omega,by omega,fun u hu => ?_⟩
  obtain ⟨hw3,hc⟩ := hd.branch_pair h kc ht hr hw B hi2 hu
  rw [hd.branch_count h kc ht hr B hu] at hw3
  exact ⟨by unfold q; omega,hc⟩

end Routes.Region
end Chroma.Frame
end

/- OSPairSort -/
section
namespace Chroma.Frame.Routes
open Finset OS
variable {V : Type} [DecidableEq V] {G H : Frame V} {R : G.Routes} {D : Finset V}
  {d y : ℕ → V} {b : ℕ}

private theorem ordered_doubles (m : OSDisk H D b d) (N : V → Finset V)
    (label : V → ℕ) (hn : ∀ j < b/2, (N (d j)).card = 2) :
    ∃ u a c : ℕ → V, (H.restrict D).Models (disk b) u ∧ (b = 5 → u 2 = d 2) ∧
      (∀ j < b/2, N (u j) = {a j,c j} ∧ a j ≠ c j ∧ label (a j) ≤ label (c j)) ∧
      (∀ i j, i < j → j < b/2 → label (a i) < label (a j) ∨
        (label (a i) = label (a j) ∧ label (c i) ≤ label (c j))) := by
  have row (j : ℕ) : ∃ x z, j < b/2 →
      N (d j) = {x,z} ∧ x ≠ z ∧ label x ≤ label z := by
    by_cases hj : j < b/2
    · obtain ⟨x,z,hd,he⟩ := card_eq_two.mp (hn j hj)
      rcases le_total (label x) (label z) with h|h
      · exact ⟨x,z,fun _ => ⟨he,hd,h⟩⟩
      · exact ⟨z,x,fun _ => ⟨he.trans (pair_comm _ _),hd.symm,h⟩⟩
    exact ⟨d 0,d 0,fun hh => (hj hh).elim⟩
  choose a c hr using row
  let key (j : Fin (b/2)) := toLex (label (a j),label (c j))
  let σ := Tuple.sort key
  let ρ (j : ℕ) := if hj : j < b/2 then (σ ⟨j,hj⟩).val else j
  have eq (j) (hj : j < b/2) : ρ j = (σ ⟨j,hj⟩).val := dite_eq_left hj
  have bound (j) (hj : j < b/2) : ρ j < b/2 := by rw [eq j hj]; exact Fin.isLt _
  have onto : (range (b/2)).image ρ = range (b/2) := by
    ext j
    rw [mem_image,mem_range]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact bound i (mem_range.mp hi)
    · intro hj
      obtain ⟨i,hi⟩ := σ.surjective ⟨j,hj⟩
      exact ⟨i,mem_range.mpr i.isLt,(eq _ i.isLt).trans (congrArg Fin.val hi)⟩
  obtain ⟨u,hu,hu₁,hu₂⟩ := m.arrange (d ∘ ρ) (by rw [← image_image,onto])
  refine ⟨u,a ∘ ρ,c ∘ ρ,hu,hu₂,?_,?_⟩
  · intro j hj
    rw [hu₁ _ hj]
    exact hr _ (bound j hj)
  · intro i j hij hj
    have hi := hij.trans hj
    have ht := Tuple.monotone_sort key (show (⟨i,hi⟩ : Fin (b/2)) ≤ ⟨j,hj⟩ from hij.le)
    simp only [Function.comp_apply,eq i hi,eq j hj]
    exact Prod.Lex.toLex_le_toLex.mp ht

private theorem disk_exit_count (hd : R.Region D) (h : LargeBad R)
    (m : (R.core.restrict D).Models (disk (R.crossing D)) d) (i : ℕ)
    (hi : i < (disk (R.crossing D)).length) :
    (G.nb (d i) \ R.zone D).card =
      if i < R.crossing D/2 then 2 else if R.crossing D = 5 ∧ i = 2 then 1 else 0 := by
  obtain ⟨hw,_,_,he⟩ := disk_rows hd.os_width
  have hx := (mem_inter.mp (m.copy.verts (mem_image_of_mem d (mem_range.mpr hi)))).2
  rw [R.zone_outer_count h.simple hd.sub hx,outside_card h.cubic m hw hi,he i hi]

private theorem disk_half (hd : R.Region D) {i : ℕ} (hi : i < R.crossing D) :
    i/2 < (disk (R.crossing D)).length := by
  obtain ⟨_,hle,hlt,_⟩ := disk_rows hd.os_width
  have := hd.os_width
  omega

private theorem disk_edges (hd : R.Region D) (h : LargeBad R) (label : V → ℕ)
    (m : (R.core.restrict D).Models (disk (R.crossing D)) d)
    (hp : ∀ j < R.crossing D/2, G.nb (d j) \ R.zone D = {y (2*j),y (2*j+1)} ∧
      y (2*j) ≠ y (2*j+1) ∧ label (y (2*j)) ≤ label (y (2*j+1)))
    (hs : R.crossing D = 5 → G.nb (d 2) \ R.zone D = {y 4})
    (hl : ∀ i j, i < j → j < R.crossing D/2 →
      label (y (2*i)) < label (y (2*j)) ∨
      (label (y (2*i)) = label (y (2*j)) ∧ label (y (2*i+1)) ≤ label (y (2*j+1)))) :
    R.SortedDisk D label d y := by
  have bw := hd.os_width
  refine ⟨m,?_,fun j hj => (hp j hj).2.1,?_,?_,fun j hj => (hp j hj).2.2,hl⟩
  · intro i hi
    have hidx := disk_half hd hi
    refine ⟨(mem_inter.mp (m.copy.verts (mem_image_of_mem d (mem_range.mpr hidx)))).2,?_⟩
    by_cases e : i/2 < R.crossing D/2
    · rw [(hp _ e).1,mem_insert,mem_singleton]
      rcases Nat.mod_two_eq_zero_or_one i with u|u
      · exact .inl (congrArg y (by omega))
      · exact .inr (congrArg y (by omega))
    have eq : i = 4 := by omega
    subst i
    rw [show 4/2 = 2 by decide,hs (by omega)]
    exact mem_singleton_self _
  · intro x hx z hz
    have hx' : x ∈ D := by_contra fun e =>
      (mem_sdiff.mp hz).2 (R.zone_inside hd.sub hx e (mem_sdiff.mp hz).1)
    rw [← R.core.restrict_verts hd.sub,m.verts] at hx'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx'
    by_cases e : i < R.crossing D/2
    · rw [(hp i e).1,mem_insert,mem_singleton] at hz
      rcases hz with hz|hz
      · exact ⟨2*i,by omega,congrArg d (by omega),hz.symm⟩
      · exact ⟨2*i+1,by omega,congrArg d (by omega),hz.symm⟩
    by_cases q : R.crossing D = 5 ∧ i = 2
    · rw [q.2,hs q.1,mem_singleton] at hz
      exact ⟨4,by omega,congrArg d (by omega),hz.symm⟩
    have hn := disk_exit_count hd h m i (mem_range.mp hi)
    rw [ite_eq_right e,ite_eq_right q] at hn
    exact (not_lt_of_ge hn.le (card_pos.mpr ⟨z,hz⟩)).elim
  · intro i hi j hj he hy
    have eq := m.inj (mem_range.mpr (disk_half hd hi)) (mem_range.mpr (disk_half hd hj)) he
    rcases lt_trichotomy i j with hij|hij|hij
    · apply False.elim
      apply (hp (i/2) (by omega)).2.1
      rwa [show 2*(i/2)+1 = j by omega,show 2*(i/2) = i by omega]
    · exact hij
    · apply False.elim
      apply (hp (j/2) (by omega)).2.1
      rw [show 2*(j/2)+1 = i by omega,show 2*(j/2) = j by omega]
      exact hy.symm

/-- Sort pairs internally, then sort the resulting ordered pairs. A single
contact, if present, is retained at the end. Labels need not be injective. -/
theorem Region.sorted_disk (hd : R.Region D) (h : LargeBad R) (label : V → ℕ) :
    ∃ d y, R.SortedDisk D label d y := by
  obtain ⟨d,m⟩ := hd.os_order h
  obtain ⟨_,hle,hlt,_⟩ := disk_rows hd.os_width
  let N (x) := G.nb x \ R.zone D
  have hdbl (j) (hj : j < R.crossing D/2) : (N (d j)).card = 2 := by
    unfold N
    rw [disk_exit_count hd h m.model j (hj.trans_le hle),
      ite_eq_left hj]
  obtain ⟨u,a,c,hu,hs,hp,hl⟩ := ordered_doubles m N label hdbl
  have solo : ∃ z, R.crossing D = 5 → N (u 2) = {z} := by
    by_cases e : R.crossing D = 5
    · have hc : (N (d 2)).card = 1 := by
        unfold N
        rw [disk_exit_count hd h m.model 2 (hlt e),e]
        decide
      obtain ⟨z,hz⟩ := card_eq_one.mp hc
      exact ⟨z,fun _ => by rw [hs e,hz]⟩
    exact ⟨u 0,fun he => (e he).elim⟩
  obtain ⟨z,hz⟩ := solo
  let y (i : ℕ) := if i < 2 * (R.crossing D/2) then
      if i % 2 = 0 then a (i/2) else c (i/2)
    else z
  have even (i) (hi : i < R.crossing D/2) : y (2*i) = a i := by
    unfold y
    rw [ite_eq_left (by omega),ite_eq_left (by omega),show 2*i/2 = i by omega]
  have odd (i) (hi : i < R.crossing D/2) : y (2*i+1) = c i := by
    unfold y
    rw [ite_eq_left (by omega),ite_eq_right (by omega),show (2*i+1)/2 = i by omega]
  refine ⟨u,y,disk_edges hd h label hu ?_ ?_ ?_⟩
  · intro j hj
    rw [even j hj,odd j hj]
    exact hp j hj
  · intro e
    rw [show y 4 = z by unfold y; rw [ite_eq_right (by omega)]]
    exact hz e
  · intro i j hij hj
    rw [even i (hij.trans hj),odd i (hij.trans hj),even j hj,odd j hj]
    exact hl i j hij hj

end Chroma.Frame.Routes
end

/- SeatDef -/
section
namespace Chroma.Frame.Routes
open PortAtlas Finset
variable {V : Type} [DecidableEq V] {G : Frame V}

/-- Ordered labels of all contacts of the special block. -/
def Numbers (A : Finset V) (n : ℕ) (u : ℕ → V) : Prop :=
  (range n).image u = A ∧ Set.InjOn u (↑(range n) : Set ℕ)

structure Seat (R : G.Routes) (D T : Finset V)
    (B : (R.remainder D).Branches (R.zone T)) (l : Plan) (u d y : ℕ → V) : Prop where
  card : l.r = R.crossing T
  size : l.b = R.crossing D
  order : ∃ label, R.SortedDisk D label d y
  tips : Numbers (G.cutTips (R.zone T)) l.r u
  roots : Numbers ((R.remainder D).cutTips (R.zone T)) l.roots.length (u ∘ l.atRoot)
  root_lt : ∀ j < l.roots.length, l.atRoot j < l.r
  bound : ∀ i < l.b, l.atSlot i < l.r + l.roots.length
  direct : ∀ i < l.b, l.atSlot i < l.r → y i = u (l.atSlot i)
  via : ∀ i < l.b, l.r ≤ l.atSlot i →
    let a := u (l.atRoot (l.atSlot i - l.r))
    y i ∈ B.part a ∧ y i ≠ B.root a
  hits : ∀ j < l.r, ∀ v ∈ G.nb (u j) \ R.zone T,
    (∃ h < l.roots.length, j = l.atRoot h ∧ v = B.root (u j)) ∨
    (∃ i < l.b, j = l.atSlot i ∧ v = d (i/2))

/-- Colours on the three sorts of pieces with identical readings along their contacts. -/
structure Concert (R : G.Routes) (D T : Finset V)
    (B : (R.remainder D).Branches (R.zone T)) (l : Plan) (u d y : ℕ → V)
    (C A : ℕ → V → Hue) (f : ℕ → Hue)
    (c g : V → Hue) (e : ℕ → Equiv.Perm Hue) : Prop where
  fix : ∀ j < l.roots.length, e j topHue = topHue
  rear : ∀ j < l.roots.length,
    c (u (l.atRoot j)) ≠ topHue ∧ c (u (l.atRoot j)) ≠ e j (f j)
  arm : ∀ i < l.b, l.r ≤ l.atSlot i → g (d (i/2)) ≠ topHue →
    g (d (i/2)) = e (l.atSlot i - l.r) (A (l.atSlot i - l.r) (y i)) ∧
    ∀ i' < l.b, l.r ≤ l.atSlot i' → y i' = y i → i' ≠ i → g (d (i'/2)) = topHue
  special : ∀ q : V → Hue,
    (∀ j < l.roots.length, q (B.root (u (l.atRoot j))) = topHue) →
    (∀ i < l.b, l.atSlot i < l.r → q (d (i/2)) = g (d (i/2))) →
    G.OnPiece (R.zone T) c q
  region : ∀ q : V → Hue,
    (∀ i < l.b, q (y i) = if l.atSlot i < l.r then c (u (l.atSlot i))
      else e (l.atSlot i - l.r) (C (l.atSlot i - l.r) (y i))) →
    G.OnPiece (R.zone D) g q

variable {R : G.Routes} {D T : Finset V}

def Tuning (B : (R.remainder D).Branches (R.zone T)) (l : Plan) (u : ℕ → V)
    (C A : ℕ → V → Hue) (f : ℕ → Hue) : Prop :=
  ∀ j < l.roots.length, G.Flexible (B.part (u (l.atRoot j))) (B.root (u (l.atRoot j)))
    (u (l.atRoot j)) (C j) (A j) (f j)

end Chroma.Frame.Routes
end

/- SeatLabels -/
section
namespace Chroma.Frame.Routes.Seating
open Finset
variable {V : Type} [DecidableEq V] {G H : Frame V} {Z A : Finset V}
  {r : ℕ} {u : ℕ → V} {z : List ℕ} {label : V → ℕ}

theorem mem_of_number (num : Numbers A r u) {j : ℕ} (hj : j < r) : u j ∈ A :=
  num.1 ▸ mem_image_of_mem u (mem_range.mpr hj)

theorem number_of_mem (num : Numbers A r u) {x : V} (hx : x ∈ A) :
    ∃ j < r, u j = x := by
  rw [← num.1] at hx
  obtain ⟨j,hj,e⟩ := mem_image.mp hx
  exact ⟨j,mem_range.mp hj,e⟩

theorem length_eq (num : Numbers A r u) : A.card = r := by
  rw [← num.1,card_image_of_injOn num.2,card_range]

/-- First label the block tips in the given order, then label each branch
by its rank in the subsequence of attached tips. -/
structure Labels (G : Frame V) (B : H.Branches Z) (r : ℕ)
    (u : ℕ → V) (z : List ℕ) (label : V → ℕ) : Prop where
  tips : Numbers (G.cutTips Z) r u
  ordered : z.Pairwise (· < ·)
  mem : ∀ j, j ∈ z ↔ j < r ∧ u j ∈ H.cutTips Z
  roots : Numbers (H.cutTips Z) z.length (fun j => u (z.getD j 0))
  tip : ∀ j < r, label (u j) = j
  part : ∀ j < z.length, ∀ x ∈ B.part (u (z.getD j 0)), label x = r+j

private theorem root_numbers (num : Numbers (G.cutTips Z) r u)
    (sub : H.cutTips Z ⊆ G.cutTips Z) (hs : z.Pairwise (· < ·))
    (hm : ∀ j, j ∈ z ↔ j < r ∧ u j ∈ H.cutTips Z) :
    Numbers (H.cutTips Z) z.length (fun j => u (z.getD j 0)) := by
  have hp (j) (hj : j < z.length) : z.getD j 0 < r ∧ u (z.getD j 0) ∈ H.cutTips Z := by
    rw [List.getD_eq_getElem _ _ hj]
    exact (hm _).mp (List.getElem_mem _)
  constructor
  · ext x
    rw [mem_image]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact (hp j (mem_range.mp hj)).2
    intro hx
    obtain ⟨k,hk,rfl⟩ := number_of_mem num (sub hx)
    obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp ((hm k).mpr ⟨hk,hx⟩)
    exact ⟨j,mem_range.mpr hj,congrArg u ((List.getD_eq_getElem _ _ hj).trans e)⟩
  intro i hi j hj he
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have e := num.2 (mem_range.mpr (hp i hi').1) (mem_range.mpr (hp j hj').1) he
  rw [List.getD_eq_getElem _ _ hi',List.getD_eq_getElem _ _ hj'] at e
  exact hs.nodup.getElem_inj_iff.mp e

theorem labels (B : H.Branches Z) (num : Numbers (G.cutTips Z) r u)
    (sub : H.cutTips Z ⊆ G.cutTips Z) :
    ∃ z label, Labels G B r u z label := by
  let z := (List.range r).filter fun j => decide (u j ∈ H.cutTips Z)
  have hs : z.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hm (j) : j ∈ z ↔ j < r ∧ u j ∈ H.cutTips Z := by simp [z]
  have roots := root_numbers num sub hs hm
  have hu (i) (hi : i < z.length) : u (z.getD i 0) ∈ H.cutTips Z :=
    mem_of_number roots hi
  have pick (x : V) : ∃ n : ℕ, (∀ j < r, x = u j → n = j) ∧
      ∀ j < z.length, x ∈ B.part (u (z.getD j 0)) → n = r+j := by
    by_cases hx : x ∈ G.cutTips Z
    · obtain ⟨i,hi,rfl⟩ := number_of_mem num hx
      refine ⟨i,fun j hj e => num.2 (mem_range.mpr hi) (mem_range.mpr hj) e,?_⟩
      exact fun j hj h => (disjoint_left.mp (B.away _ (hu j hj))
        (G.mem_cutTips.mp hx).1 h).elim
    have no (j) (hj : j < r) (e : x = u j) : False := hx (e ▸ mem_of_number num hj)
    by_cases hb : ∃ i < z.length, x ∈ B.part (u (z.getD i 0))
    · obtain ⟨i,hi,hix⟩ := hb
      refine ⟨r+i,fun j hj e => (no j hj e).elim,fun j hj hjx => congrArg (r+·) ?_⟩
      apply roots.2 (mem_range.mpr hi) (mem_range.mpr hj)
      by_contra ne
      exact disjoint_left.mp (B.separate _ (hu i hi) _ (hu j hj) ne) hix hjx
    exact ⟨0,fun j hj e => (no j hj e).elim,fun j hj h => (hb ⟨j,hj,h⟩).elim⟩
  choose f hf using pick
  exact ⟨z,f,num,hs,hm,roots,fun j hj => (hf _).1 j hj rfl,fun j hj x => (hf x).2 j hj⟩

end Chroma.Frame.Routes.Seating
end

/- OSPairCount -/
section
namespace Chroma.Frame.Routes
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes} {D : Finset V}
  {label : V → ℕ} {d y : ℕ → V}

private theorem count_range_map (n v : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).count v = ((range n).filter (fun i => f i = v)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.count_append,ih,range_add_one,filter_insert]
    by_cases h : f n = v
    · rw [ite_eq_left h,card_insert_of_notMem (fun e => notMem_range_self (mem_filter.mp e).1)]
      simp [h]
    · rw [ite_eq_right h]
      simp [h]

/-- Count all real contacts with a labelled exterior set, preserving
multiplicities when a vertex of that set is adjacent to several joints. -/
theorem SortedDisk.label_count (hs : R.SortedDisk D label d y) (v : ℕ) (S : Finset V)
    (hsub : ∀ z ∈ S, z ∉ R.zone D)
    (he : ∀ i < R.crossing D, label (y i) = v ↔ y i ∈ S) :
    ((List.range (R.crossing D)).map (fun i => label (y i))).count v =
      ∑ x ∈ D, (G.nb x ∩ S).card := by
  rw [count_range_map,← card_sigma]
  refine card_bij (fun i _ => ⟨d (i/2),y i⟩) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    have hlt := mem_range.mp hi
    obtain ⟨hx,hy⟩ := hs.edge i hlt
    exact mem_sigma.mpr ⟨hx,mem_inter.mpr ⟨(mem_sdiff.mp hy).1,(he i hlt).mp h⟩⟩
  · intro i hi j hj h
    exact hs.uniq i (mem_range.mp (mem_filter.mp hi).1) j
      (mem_range.mp (mem_filter.mp hj).1) (congrArg Sigma.fst h)
      (congrArg (fun p : Σ _ : V, V => p.2) h)
  · rintro ⟨x,z⟩ h
    obtain ⟨hx,hz⟩ := mem_sigma.mp h
    obtain ⟨ha,hz⟩ := mem_inter.mp hz
    obtain ⟨i,hi,hx,hy⟩ := hs.cover x (R.zone_in hx) z (mem_sdiff.mpr ⟨ha,hsub z hz⟩)
    refine ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,(he i hi).mpr (hy.symm ▸ hz)⟩,?_⟩
    rw [hx,hy]

end Chroma.Frame.Routes
end

/- SeatLayout -/
section
namespace Chroma.Frame.Routes.Seating
open Finset PortAtlas

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes} {D T : Finset V}
  {B : (R.remainder D).Branches (R.zone T)} {u d y : ℕ → V}
  {z : List ℕ} {label : V → ℕ} {r b : ℕ}

def layout (r b : ℕ) (z : List ℕ) (label : V → ℕ) (y : ℕ → V) : Plan :=
  ⟨r,z,(List.range b).map fun i => label (y i)⟩

omit [DecidableEq V] in
theorem size : (layout r b z label y).b = b := by
  simp [layout,Plan.b]

omit [DecidableEq V] in
theorem slot {i : ℕ} (hi : i < b) :
    (layout r b z label y).atSlot i = label (y i) := by
  change ((List.range b).map fun i => label (y i)).getD i 0 = _
  rw [List.getD_eq_getElem _ _ (by simpa using hi),List.getElem_map,List.getElem_range]

/-- Every contact is a direct tip or a contact with a hanging branch. -/
structure Contacts (R : G.Routes) (D T : Finset V)
    (B : (R.remainder D).Branches (R.zone T)) (u : ℕ → V)
    (z : List ℕ) (label : V → ℕ) (d y : ℕ → V) : Prop where
  lab : Labels G B (R.crossing T) u z label
  disk : R.SortedDisk D label d y
  apart : ∀ x ∈ R.zone T, x ∉ R.zone D
  edge : ∀ i < R.crossing D,
    (label (y i) < R.crossing T ∧ label (y i) ∉ z ∧ y i = u (label (y i))) ∨
    (R.crossing T ≤ label (y i) ∧ label (y i) - R.crossing T < z.length ∧
      let a := u (z.getD (label (y i) - R.crossing T) 0)
      y i ∈ B.part a ∧ y i ≠ B.root a)

theorem contacts (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (ht : (R.skeleton D).Block T) (hn : 1 < T.card)
    (hr : ¬ (G.restrict (R.zone T)).OddRing)
    (l : Labels G B (R.crossing T) u z label) (s : R.SortedDisk D label d y) :
    Contacts R D T B u z label d y := by
  have apart (x) (hx : x ∈ R.zone T) : x ∉ R.zone D :=
    (mem_sdiff.mp (mem_inter.mp ((hd.lift_block h ht).2.1 hx)).2).2
  refine ⟨l,s,apart,?_⟩
  intro i hi
  obtain ⟨hx,he⟩ := s.edge i hi
  obtain ⟨ha,hy⟩ := mem_sdiff.mp he
  have hx' := R.zone_in hx
  rcases (hd.region_exit h kc ht hn hr B hx' hy ha).2 with ⟨hty,hny⟩|hb
  · have ht' := R.zone_in hty
    have hv := G.mem_cutTips.mpr ⟨ht',⟨_,mem_sdiff.mpr
      ⟨G.symm ha,fun h => apart _ h hx'⟩⟩⟩
    obtain ⟨j,hj,ej⟩ := number_of_mem l.tips hv
    have el : label (y i) = j := (congrArg label ej.symm).trans (l.tip j hj)
    rw [el]
    exact .inl ⟨hj,fun e => hny (ej ▸ ((l.mem _).mp e).2),ej.symm⟩
  obtain ⟨x,⟨hx,hpart,hnr⟩,_⟩ := hb
  obtain ⟨j,hj,rfl⟩ := number_of_mem l.roots hx
  rw [l.part j hj _ hpart,Nat.add_sub_cancel_left]
  exact .inr ⟨Nat.le_add_right _ _,hj,hpart,hnr⟩

namespace Contacts

variable (c : Contacts R D T B u z label d y)
include c

theorem bound (i) (hi : i < R.crossing D) : label (y i) < R.crossing T + z.length := by
  rcases c.edge i hi with ⟨h,_,_⟩|⟨_,h,_⟩ <;> omega

theorem direct (i) (hi : i < R.crossing D) (hl : label (y i) < R.crossing T) :
    label (y i) ∉ z ∧ y i = u (label (y i)) :=
  ((c.edge i hi).resolve_right fun e => hl.not_ge e.1).2

theorem via (i) (hi : i < R.crossing D) (hl : R.crossing T ≤ label (y i)) :
    let a := u (z.getD (label (y i) - R.crossing T) 0)
    y i ∈ B.part a ∧ y i ≠ B.root a :=
  ((c.edge i hi).resolve_left fun e => hl.not_gt e.1).2.2

theorem seat (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (ht : (R.skeleton D).Block T) (hn : 1 < T.card)
    (hr : ¬ (G.restrict (R.zone T)).OddRing) :
    R.Seat D T B (layout (R.crossing T) (R.crossing D) z label y) u d y := by
  refine ⟨rfl,size,⟨label,c.disk⟩,c.lab.tips,c.lab.roots,?_,?_,?_,?_,?_⟩
  · intro j hj
    change j < z.length at hj
    change z.getD j 0 < R.crossing T
    rw [List.getD_eq_getElem _ _ hj]
    exact ((c.lab.mem _).mp (List.getElem_mem _)).1
  · rw [size]
    intro i hi
    rw [slot hi]
    exact c.bound i hi
  · rw [size]
    intro i hi
    rw [slot hi]
    exact fun hl => (c.direct i hi hl).2
  · rw [size]
    intro i hi
    rw [slot hi]
    exact c.via i hi
  intro j hj v hv
  have hz := (G.mem_cutTips.mp (mem_of_number c.lab.tips hj)).1
  obtain ⟨he,hv⟩ := mem_sdiff.mp hv
  rcases (hd.zone_exit h kc ht hn hr B hz hv he).2 with ⟨hm,hh⟩|⟨_,hh⟩
  · obtain ⟨k,hk,ek⟩ := List.mem_iff_getElem.mp ((c.lab.mem j).mpr ⟨hj,hm⟩)
    exact .inl ⟨k,hk,((List.getD_eq_getElem _ _ hk).trans ek).symm,hh⟩
  obtain ⟨i,hi,ei,ey⟩ := c.disk.cover _ (R.zone_in hh) _ (mem_sdiff.mpr ⟨G.symm he,c.apart _ hz⟩)
  right
  rw [size]
  exact ⟨i,hi,by rw [slot hi,ey,c.lab.tip j hj],ei.symm⟩

end Contacts
end Chroma.Frame.Routes.Seating
end

/- ConcertFill -/
section
/-! Glue the disk, selected block and permuted branches along their actual edges. -/
namespace Chroma.Frame.Routes.Concert
open PortAtlas Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes} {D T : Finset V}
  {B : (R.remainder D).Branches (R.zone T)} {l : Plan} {u d y : ℕ → V}
  {C A : ℕ → V → Hue} {f : ℕ → Hue} {c g q : V → Hue} {e : ℕ → Equiv.Perm Hue}

private theorem at_tip (hs : R.Seat D T B l u d y) {i : ℕ} (hi : i < l.r) :
    u i ∈ R.zone T := by
  apply (G.mem_cutTips.mp _).1
  rw [← hs.tips.1]
  exact mem_image_of_mem u (mem_range.mpr hi)

private theorem at_root (hs : R.Seat D T B l u d y) {j : ℕ} (hj : j < l.roots.length) :
    u (l.atRoot j) ∈ (R.remainder D).cutTips (R.zone T) := by
  rw [← hs.roots.1]
  exact mem_image_of_mem (u ∘ l.atRoot) (mem_range.mpr hj)

private theorem slot_lt (hs : R.Seat D T B l u d y) {i : ℕ}
    (hi : i < l.b) (ha : l.r ≤ l.atSlot i) : l.atSlot i - l.r < l.roots.length := by
  have := hs.bound i hi
  omega

private theorem same_branch (hs : R.Seat D T B l u d y) {j k : ℕ} {z : V}
    (hj : j < l.roots.length) (hk : k < l.roots.length)
    (hz : z ∈ B.part (u (l.atRoot j))) (hz' : z ∈ B.part (u (l.atRoot k))) : j = k := by
  apply hs.roots.2 (mem_range.mpr hj) (mem_range.mpr hk)
  by_contra hne
  exact disjoint_left.mp (B.separate _ (at_root hs hj) _ (at_root hs hk) hne) hz hz'

/-- At a non-root contact, every outside neighbour is a disk slot.
Different slots can have the same branch endpoint. -/
private theorem branch_slot (hs : R.Seat D T B l u d y) {j : ℕ} {z w : V}
    (hj : j < l.roots.length) (hz : z ∈ B.part (u (l.atRoot j)))
    (hn : z ≠ B.root (u (l.atRoot j))) (hw : w ∈ G.nb z \ B.part (u (l.atRoot j))) :
    ∃ i < l.b, l.r ≤ l.atSlot i ∧ l.atSlot i - l.r = j ∧ d (i/2) = w ∧ y i = z := by
  have hu := at_root hs hj
  have hz' := Region.branch_sub B hu hz
  obtain ⟨he,hw'⟩ := mem_sdiff.mp hw
  have hd : w ∈ R.zone D := by
    by_contra h
    exact hn ((B.bridge _ hu).only hz hw' (G.restrict_mem.mpr
      ⟨hz',he,mem_sdiff.mpr ⟨G.sub he,h⟩⟩)).1
  obtain ⟨_,ho⟩ := hs.order
  obtain ⟨i,hi,hiw,hiz⟩ := ho.cover w hd z (mem_sdiff.mpr ⟨G.symm he,(mem_sdiff.mp hz').2⟩)
  rw [← hs.size] at hi
  have ha : l.r ≤ l.atSlot i := by
    by_contra! h
    apply disjoint_right.mp (B.away _ hu) hz
    rw [← hiz,hs.direct i hi h]
    exact at_tip hs h
  refine ⟨i,hi,ha,same_branch hs (slot_lt hs hi ha) hj ?_ hz,hiw,hiz⟩
  rw [← hiz]
  exact (hs.via i hi ha).1

private theorem mix (hs : R.Seat D T B l u d y) (g c : V → Hue) (p : ℕ → V → Hue) :
    ∃ q : V → Hue, (∀ z ∈ R.zone D, q z = g z) ∧ (∀ z ∈ R.zone T, q z = c z) ∧
      ∀ j < l.roots.length, ∀ z ∈ B.part (u (l.atRoot j)), q z = p j z := by
  have hex : ∀ z : V, ∃ t : Hue, (z ∈ R.zone D → t = g z) ∧ (z ∈ R.zone T → t = c z) ∧
      ∀ j < l.roots.length, z ∈ B.part (u (l.atRoot j)) → t = p j z := by
    intro z
    by_cases hb : ∃ j < l.roots.length, z ∈ B.part (u (l.atRoot j))
    · obtain ⟨j,hj,hz⟩ := hb
      have hu := at_root hs hj
      exact ⟨p j z,fun h => ((mem_sdiff.mp (Region.branch_sub B hu hz)).2 h).elim,
        fun h => (disjoint_left.mp (B.away _ hu) h hz).elim,
        fun k hk hz' => congrArg (fun a => p a z) (same_branch hs hj hk hz hz')⟩
    refine ⟨if z ∈ R.zone D then g z else c z,fun h => ite_eq_left h,?_,
      fun j hj hz => (hb ⟨j,hj,hz⟩).elim⟩
    intro hz
    have h : z ∈ (R.remainder D).verts := by rw [B.cover]; exact mem_union_left _ hz
    exact ite_eq_right (mem_sdiff.mp (mem_inter.mp h).2).2
  choose q hD hT hB using hex
  exact ⟨q,hD,hT,fun j hj z hz => hB z j hj hz⟩

private theorem branch_piece (hc : R.Concert D T B l u d y C A f c g e)
    (hs : R.Seat D T B l u d y) (hw : Tuning B l u C A f)
    (hd : ∀ i < l.b, q (d (i/2)) = g (d (i/2))) (ht : ∀ z ∈ R.zone T, q z = c z)
    {j : ℕ} (hj : j < l.roots.length) :
    G.OnPiece (B.part (u (l.atRoot j))) (e j ∘ C j) q := by
  have rear := hc.rear j hj
  rw [← ht _ (at_tip hs (hs.root_lt j hj))] at rear
  apply ((hw j hj).permute (e j) (hc.fix j hj)).works q rear.1 rear.2
  intro z hz hn w hwm htop
  have hz' := (G.mem_cutTips.mp hz).1
  obtain ⟨i,hi,ha,hj',hiw,hiz⟩ := branch_slot hs hj hz' hn hwm
  have he := (congrArg q hiw.symm).trans (hd i hi)
  obtain ⟨hval,hrest⟩ := hc.arm i hi ha (he ▸ htop)
  refine ⟨he.trans ?_,?_⟩
  · rw [hval,hj',hiz]
    rfl
  intro w' hwm' hne
  obtain ⟨k,hk,hk',_,hkw,hkz⟩ := branch_slot hs hj hz' hn hwm'
  refine (congrArg q hkw.symm).trans ((hd k hk).trans (hrest k hk hk' (hkz.trans hiz.symm) ?_))
  rintro rfl
  exact hne (hkw.symm.trans hiw)

private theorem on_piece {S : Finset V} (hp : G.OnPiece S c q) (he : ∀ z ∈ S, q z = c z) :
    ∀ x ∈ S, (∀ y ∈ G.nb x, q x ≠ q y) ∧ G.Local q x := by
  have h : (fun z => if z ∈ S then c z else q z) = q := by
    funext z
    split
    · exact (he z ‹_›).symm
    · rfl
  unfold OnPiece at hp
  rw [h] at hp
  exact hp

/-- A compatible assignment of the three kinds of pieces fills the original frame. -/
theorem filled (hc : R.Concert D T B l u d y C A f c g e)
    (hs : R.Seat D T B l u d y) (hw : Tuning B l u C A f) : G.Filled := by
  obtain ⟨q,hD,hT,hB⟩ := mix hs g c (fun j => e j ∘ C j)
  have hd (i : ℕ) (hi : i < l.b) : q (d (i/2)) = g (d (i/2)) := by
    obtain ⟨_,ho⟩ := hs.order
    rw [hs.size] at hi
    exact hD _ (R.zone_in (ho.edge i hi).1)
  have pd : G.OnPiece (R.zone D) g q := by
    apply hc.region
    intro i hi
    split
    · rename_i h
      rw [hs.direct i hi h]
      exact hT _ (at_tip hs h)
    · rename_i h
      have ha := le_of_not_gt h
      exact hB _ (slot_lt hs hi ha) _ (hs.via i hi ha).1
  have pt : G.OnPiece (R.zone T) c q := by
    apply hc.special q _ (fun i hi _ => hd i hi)
    intro j hj
    exact (hB j hj _ (B.bridge _ (at_root hs hj)).src).trans
      ((hw j hj).permute _ (hc.fix j hj)).root
  have ok : ∀ x ∈ G.verts, (∀ z ∈ G.nb x, q x ≠ q z) ∧ G.Local q x := by
    intro x hx
    by_cases hm : x ∈ R.zone D
    · exact on_piece pd hD x hm
    have hv : x ∈ (R.remainder D).verts := mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨hx,hm⟩⟩
    rw [B.cover,mem_union] at hv
    rcases hv with ht | hb
    · exact on_piece pt hT x ht
    obtain ⟨a,ha,hx'⟩ := mem_biUnion.mp hb
    rw [← hs.roots.1] at ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    exact on_piece (branch_piece hc hs hw hd hT (mem_range.mp hj)) (hB j (mem_range.mp hj)) x hx'
  exact ⟨q,fun _ _ he => (ok _ (G.src he)).1 _ he,fun x hx => (ok x hx).2⟩

end Chroma.Frame.Routes.Concert
end

/- SeatCounts -/
section
namespace Chroma.Frame.Routes.Seating.Contacts
open Finset PortAtlas

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes} {D T : Finset V}
  {B : (R.remainder D).Branches (R.zone T)} {u d y : ℕ → V}
  {z : List ℕ} {label : V → ℕ}
  (c : Contacts R D T B u z label d y)
  (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
  (ht : (R.skeleton D).Block T) (hn : 1 < T.card)
  (hr : ¬ (G.restrict (R.zone T)).OddRing) (hw : 4 ≤ R.crossing T)
include c

theorem slot_bound (v) (hv : v ∈ (layout (R.crossing T) (R.crossing D) z label y).slots) :
    v < R.crossing T + z.length := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  exact c.bound i (List.mem_range.mp hi)

theorem branch_count (j) (hj : j < z.length) :
    (layout (R.crossing T) (R.crossing D) z label y).slots.count (R.crossing T + j) =
      ∑ x ∈ D, (G.nb x ∩ B.part (u (z.getD j 0))).card := by
  refine c.disk.label_count _ _ (fun x hx => (mem_sdiff.mp
    (Region.branch_sub B (mem_of_number c.lab.roots hj) hx)).2) ?_
  intro i hi
  refine ⟨fun e => ?_,c.lab.part j hj _⟩
  have hv := (c.via i hi (by omega)).1
  rwa [e,Nat.add_sub_cancel_left] at hv

include hd h kc ht hn hr in
theorem tip_count (j) (hj : j < R.crossing T) :
    (layout (R.crossing T) (R.crossing D) z label y).slots.count j =
      if j ∈ z then 0 else 1 := by
  by_cases hz : j ∈ z
  · rw [ite_eq_left hz]
    apply List.count_eq_zero.mpr
    intro hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    exact (c.direct i (List.mem_range.mp hi) hj).1 hz
  rw [ite_eq_right hz]
  have htip := mem_of_number c.lab.tips hj
  have hsub : ∀ t ∈ ({u j} : Finset V), t ∉ R.zone D := by
    intro t ht
    rw [mem_singleton] at ht
    exact ht ▸ c.apart _ (G.mem_cutTips.mp htip).1
  have he (i) (hi : i < R.crossing D) : label (y i) = j ↔ y i ∈ ({u j} : Finset V) := by
    rw [mem_singleton]
    refine ⟨fun e => (c.direct i hi (e ▸ hj)).2.trans (congrArg u e),?_⟩
    exact fun e => (congrArg label e).trans (c.lab.tip j hj)
  refine (c.disk.label_count j _ hsub he).trans ?_
  have hno : u j ∉ (R.remainder D).cutTips (R.zone T) :=
    fun hm => hz ((c.lab.mem _).mpr ⟨hj,hm⟩)
  obtain ⟨x,hx,uniq⟩ := hd.direct_unique h kc ht hn hr B (mem_sdiff.mpr ⟨htip,hno⟩)
  rw [sum_eq_single_of_mem x hx.1]
  · rw [inter_eq_right.mpr (singleton_subset_iff.mpr (G.symm hx.2)),card_singleton]
  intro t ht hne
  apply card_eq_zero.mpr
  ext a
  simp only [mem_inter,mem_singleton,notMem_empty,iff_false]
  rintro ⟨ha,rfl⟩
  exact hne (uniq t ⟨ht,G.symm ha⟩)

include hd h kc ht hr hw

theorem multiplicity (j) (hj : j < z.length) :
    let l := layout (R.crossing T) (R.crossing D) z label y
    2 ≤ l.slots.count (R.crossing T+j) ∧ l.slots.count (R.crossing T+j) ≤ 3 ∧
      (z.length = 2 → l.slots.count (R.crossing T+j) = 2) := by
  dsimp only
  rw [c.branch_count j hj]
  have hu := mem_of_number c.lab.roots hj
  have hq := hd.contact_count h kc ht hr hw B hu
  refine ⟨by omega,by omega,fun hz => ?_⟩
  have h3 := (hd.branch_pair h kc ht hr hw B ((length_eq c.lab.roots).trans hz) hu).1
  rw [hd.branch_count h kc ht hr B hu] at h3
  omega

theorem distinct (hz : z.length = 2) (i) (hi : i < R.crossing D/2) :
    label (y (2*i)) ≠ label (y (2*i+1)) := by
  have hi₀ : 2*i < R.crossing D := by omega
  have hi₁ : 2*i+1 < R.crossing D := by omega
  intro e
  apply c.disk.diff i hi
  rcases lt_or_ge (label (y (2*i))) (R.crossing T) with hl|hl
  · rw [(c.direct _ hi₀ hl).2,(c.direct _ hi₁ (e ▸ hl)).2,e]
  have hu := mem_of_number c.lab.roots
    (show label (y (2*i)) - R.crossing T < z.length by have := c.bound _ hi₀; omega)
  have hp := (hd.branch_pair h kc ht hr hw B ((length_eq c.lab.roots).trans hz) hu).2
  obtain ⟨hx,h0⟩ := c.disk.edge _ hi₀
  have h1 := (c.disk.edge _ hi₁).2
  rw [show (2*i+1)/2 = 2*i/2 by omega] at h1
  have hy := (c.via _ hi₁ (e ▸ hl)).1
  rw [← e] at hy
  exact card_le_one_iff.mp (hp _ hx) (mem_inter.mpr ⟨(mem_sdiff.mp h0).1,(c.via _ hi₀ hl).1⟩)
    (mem_inter.mpr ⟨(mem_sdiff.mp h1).1,hy⟩)

end Chroma.Frame.Routes.Seating.Contacts
end

/- SeatPlan -/
section
namespace Chroma.Frame.Routes
open Finset PortAtlas Seating

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes} {D T : Finset V}
  {B : (R.remainder D).Branches (R.zone T)} {u d y : ℕ → V}
  {z : List ℕ} {label : V → ℕ}

theorem Seating.Contacts.valid (c : Contacts R D T B u z label d y)
    (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (ht : (R.skeleton D).Block T) (hn : 1 < T.card)
    (hr : ¬ (G.restrict (R.zone T)).OddRing) (hw : 4 ≤ R.crossing T) :
    layout (R.crossing T) (R.crossing D) z label y ∈
      plans (R.crossing T) (if R.crossing D = 4 then 2 else 1) := by
  refine Plan.mem_plans (l := layout (R.crossing T) (R.crossing D) z label y)
    hw ?_ ?_ ?_ c.lab.ordered (fun j hj => ((c.lab.mem j).mp hj).1)
    ((length_eq c.lab.roots).symm.le.trans (hd.branch_card_le h kc ht hr hw B))
    c.slot_bound (c.tip_count hd h kc ht hn hr) (c.multiplicity hd h kc ht hr hw) ?_ ?_ ?_
  · rw [Seating.size]
    exact Nat.le.intro (hd.contact_total h kc ht hr B)
  · rw [Seating.size]
    exact hd.width.2
  · rw [Seating.size]
  · rw [Seating.size]
    intro hz i hi
    rw [slot (i := 2*i) (b := R.crossing D) (by omega),
      slot (i := 2*i+1) (b := R.crossing D) (by omega)]
    exact c.distinct hd h kc ht hr hw hz i hi
  · rw [Seating.size]
    intro i hi
    rw [slot (i := 2*i) (b := R.crossing D) (by omega),
      slot (i := 2*i+1) (b := R.crossing D) (by omega)]
    exact c.disk.inner i hi
  · rw [Seating.size]
    intro i j hij hj
    rw [slot (i := 2*i) (b := R.crossing D) (by omega),
      slot (i := 2*i+1) (b := R.crossing D) (by omega),
      slot (i := 2*j) (b := R.crossing D) (by omega),
      slot (i := 2*j+1) (b := R.crossing D) (by omega)]
    exact c.disk.lex i j hij hj

/-- The prescribed order of the block tips extends to an enumerated plan
by sorting the actual contacts of the moving region. -/
theorem Region.seat (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (ht : (R.skeleton D).Block T) (hn : 1 < T.card)
    (hr : ¬ (G.restrict (R.zone T)).OddRing) (hw : 4 ≤ R.crossing T)
    (B : (R.remainder D).Branches (R.zone T))
    (num : Numbers (G.cutTips (R.zone T)) (R.crossing T) u) :
    ∃ l ∈ plans (R.crossing T) (if R.crossing D = 4 then 2 else 1),
      ∃ d y, R.Seat D T B l u d y := by
  obtain ⟨z,label,hl⟩ := labels B num Region.branch_tip_subset
  obtain ⟨d,y,hs⟩ := hd.sorted_disk h label
  have c := contacts hd h kc ht hn hr hl hs
  exact ⟨_,c.valid hd h kc ht hn hr hw,d,y,c.seat hd h kc ht hn hr⟩

end Chroma.Frame.Routes
end

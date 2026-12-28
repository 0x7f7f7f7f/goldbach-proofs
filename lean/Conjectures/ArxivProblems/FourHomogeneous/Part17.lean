import Conjectures.ArxivProblems.FourHomogeneous.Part02
import Conjectures.ArxivProblems.FourHomogeneous.Part09
import Conjectures.ArxivProblems.FourHomogeneous.Part12
import Conjectures.ArxivProblems.FourHomogeneous.Part13
import Conjectures.ArxivProblems.FourHomogeneous.Part14
import Conjectures.ArxivProblems.FourHomogeneous.Part15
import Conjectures.ArxivProblems.FourHomogeneous.Part16

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- QuadJoinAll -/
section
/-! Each row is tested against all the required complementary shores. -/
namespace Chroma.QuadSheet.Join

private theorem small6 : allRows check 6 = true := by decide +kernel
private theorem small8 : allRows check 8 = true := by decide +kernel
private theorem small10 : allRows check 10 = true := by decide +kernel

private def row12 (xs : List ℕ) := xs.all (check 12)

private theorem part0 : chunk12x0.all row12 = true := by decide +kernel
private theorem part1 : chunk12x1.all row12 = true := by decide +kernel
private theorem part2 : chunk12x2.all row12 = true := by decide +kernel
private theorem part3 : chunk12x3.all row12 = true := by decide +kernel
private theorem part4 : chunk12x4.all row12 = true := by decide +kernel
private theorem part5 : chunk12x5.all row12 = true := by decide +kernel
private theorem part6 : chunk12x6.all row12 = true := by decide +kernel
private theorem part7 : chunk12x7.all row12 = true := by decide +kernel

private theorem pieces : blocks 12 =
    (((chunk12x0 ++ chunk12x1) ++ (chunk12x2 ++ chunk12x3)) ++
     ((chunk12x4 ++ chunk12x5) ++ (chunk12x6 ++ chunk12x7))) := rfl

private theorem small12 : allRows check 12 = true := by
  change (blocks 12).all row12 = true
  rw [pieces]
  exact append_all (append_all (append_all part0 part1) (append_all part2 part3))
    (append_all (append_all part4 part5) (append_all part6 part7))

theorem done {n x : ℕ} {xs : List ℕ} (hs : xs ∈ blocks n) (hx : x ∈ xs) :
    check n x = true := on_block small6 small8 small10 small12 hs hx

end Chroma.QuadSheet.Join
end

/- CapInduct -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G H : Frame V} {S : Finset V}
  {x y z : V} {l : List V} {R : G.Routes} {r : H.Routes}

namespace Routes.Capped

theorem marked_arm_iff (h : R.Capped S z r) (he : 0 < l.length) :
    H.Arm x y l ↔ x ∈ S ∧ y ∈ S ∧ G.Arm x y l := by
  have away {u v : V} {m : List V} (p : H.Arm u v m) (hm : 0 < m.length) : u ∈ S := by
    have hu := p.left_joint
    rw [h.joints,mem_insert] at hu
    refine hu.resolve_left ?_
    rintro rfl
    have eq := r.arm_unique h.simple p (h.tip_arm (r.core_mem_iff_arm.mpr ⟨m,p⟩))
    rw [eq,List.length_nil] at hm
    omega
  constructor
  · intro p
    have hx := away p he
    have hy := away p.reverse (by rwa [List.length_reverse])
    exact ⟨hx,hy,(h.arm_iff hx hy).mp p⟩
  · exact fun e => h.arm e.1 e.2.1 e.2.2

theorem marked_iff (h : R.Capped S z r) :
    0 < H.holes ↔ ∃ x ∈ S, ∃ y ∈ S, ∃ l, G.Arm x y l ∧ 0 < l.length := by
  constructor
  · intro hpos
    by_contra hn
    have hj : H.joints.Nonempty := by rw [h.joints]; exact insert_nonempty _ _
    have hz : H.holes = 0 := by
      apply sum_eq_zero
      intro v hv
      rcases joint_or_arm h.linked h.size hj hv with hv | ⟨a,b,m,p,hm⟩
      · rw [mem_joints.mp hv]; decide
      have he := List.length_pos_iff_exists_mem.mpr ⟨v,hm⟩
      obtain ⟨ha,hb,q⟩ := (h.marked_arm_iff he).mp p
      exact (hn ⟨a,ha,b,hb,m,q,he⟩).elim
    omega
  · rintro ⟨a,ha,b,hb,m,p,he⟩
    exact h.marked ha hb p he

theorem filled (h : R.Capped S z r) (b : G.BelowLarge) (hs : 7 ≤ S.card)
    (hm : 0 < H.holes) : H.Filled := by
  by_contra hb
  exact b H h.smaller r ⟨⟨h.linked,h.size,hm,hb⟩,h.stable,by rw [h.count]; omega⟩

theorem filled_of_arm (h : R.Capped S z r) (b : G.BelowLarge) (hs : 7 ≤ S.card)
    (hx : x ∈ S) (hy : y ∈ S) (p : G.Arm x y l) (he : 0 < l.length) : H.Filled :=
  h.filled b hs (h.marked hx hy p he)

end Routes.Capped

theorem LargeBad.contract_colored (h : LargeBad R) (b : G.BelowLarge)
    (hs : S ⊆ G.joints) (hn : 7 ≤ S.card) (hb : 2 ≤ (G.joints \ S).card)
    (hc : R.crossing S = 3) (hz : z ∈ G.joints \ S)
    (hm : ∃ x ∈ S, ∃ y ∈ S, ∃ l, G.Arm x y l ∧ 0 < l.length) :
    ∃ H : Frame V, ∃ r : H.Routes, R.Capped S z r ∧ H.Filled := by
  obtain ⟨H,r,p⟩ := R.contract_three h.linked h.stable hs (by omega) hb hc hz
  exact ⟨H,r,p,p.filled b hn (p.marked_iff.mpr hm)⟩

end Chroma.Frame
end

/- TriCapInduct -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G H : Frame V} {S : Finset V}
  {x y : V} {l : List V} {R : G.Routes} {r : H.Routes}

namespace Routes.TriCapped

theorem marked_arm_iff (h : R.TriCapped S r) (he : 0 < l.length) :
    H.Arm x y l ↔ x ∈ S ∧ y ∈ S ∧ G.Arm x y l := by
  have away {u v : V} {m : List V} (p : H.Arm u v m) (hm : 0 < m.length) : u ∈ S := by
    have hu := p.left_joint
    rw [h.joints,mem_union] at hu
    refine hu.resolve_right ?_
    intro ha
    have eq := r.arm_unique h.simple p (h.tip_arm ha (r.core_mem_iff_arm.mpr ⟨m,p⟩))
    rw [eq,List.length_nil] at hm
    omega
  constructor
  · intro p
    have hx := away p he
    have hy := away p.reverse (by rwa [List.length_reverse])
    exact ⟨hx,hy,(h.arm_iff hx hy).mp p⟩
  · exact fun e => h.arm e.1 e.2.1 e.2.2

theorem filled (h : R.TriCapped S r) (b : G.BelowLarge) (hs : 5 ≤ S.card)
    (hm : 0 < H.holes) : H.Filled := by
  by_contra hb
  exact b H h.smaller r ⟨⟨h.linked,h.size,hm,hb⟩,h.stable,by rw [h.count]; omega⟩

theorem filled_of_arm (h : R.TriCapped S r) (b : G.BelowLarge) (hs : 5 ≤ S.card)
    (hx : x ∈ S) (hy : y ∈ S) (p : G.Arm x y l) (he : 0 < l.length) : H.Filled :=
  h.filled b hs (h.marked hx hy p he)

end Routes.TriCapped

theorem LargeBad.triangle_colored (h : LargeBad R) (b : G.BelowLarge)
    (hs : S ⊆ G.joints) (hn : 5 ≤ S.card) (hb : 4 ≤ (G.joints \ S).card)
    (hc : R.crossing S = 3)
    (hd : ∀ ⦃a b : V⦄ ⦃m : List V⦄, G.Arm a b m → a ∈ S → b ∉ S → m = [])
    (hm : ∃ x ∈ S, ∃ y ∈ S, ∃ l, G.Arm x y l ∧ 0 < l.length) :
    ∃ H : Frame V, ∃ r : H.Routes, R.TriCapped S r ∧ H.Filled := by
  obtain ⟨H,r,p⟩ := R.contract_triangle h.linked h.stable hs hb hc hd
  obtain ⟨x,hx,y,hy,l,q,he⟩ := hm
  exact ⟨H,r,p,p.filled_of_arm b hn hx hy q he⟩

end Chroma.Frame
end

/- ArmShrink -/
section
/-! Shorten a marked arm by two inner vertices, leaving one or more.
The two removed vertices form one side of a seam. Closing the other
side preserves its degrees and replaces just one arm of the skeleton. -/
namespace Chroma
open Finset

theorem ArmFit.add_pair {m : ℕ} {a b c d : Hue} (h : ArmFit m a b c d) (hm : 0 < m) :
    ArmFit (m + 2) a b c d := by
  by_cases hu : m = 1
  · subst m
    exact h.extend_odd rfl
  have he : armRep (m + 2) = armRep m := by unfold armRep; split <;> split <;> omega
  exact armFit_rep.mp (he.symm ▸ armFit_rep.mpr h)

namespace Frame
variable {V : Type} [DecidableEq V] {G H : Frame V} {R : G.Routes}
  {S : Finset V} {x y a b c u : V} {l : List V}

private theorem Seam.kept_nb (s : G.Seam S x c a b) (e : Adds (G.restrict S) H x c)
    (hu : u ∈ S) (hux : u ≠ x) (huc : u ≠ c) : H.nb u = G.nb u := by
  rw [e.other hux huc,G.restrict_nb hu]
  apply inter_eq_left.mpr
  intro v hv
  by_contra h
  exact (s.only u hu v hv h).elim (fun h => hux h.1) (fun h => huc h.1)

private theorem Seam.kept_degree (s : G.Seam S x c a b) (e : Adds (G.restrict S) H x c)
    (hu : u ∈ S) : (H.nb u).card = (G.nb u).card := by
  have tip {v w z : V} (g : Adds (G.restrict S) H v w) (hv : v ∈ S)
      (hz : z ∈ G.nb v) (ho : z ∉ S) : (H.nb v).card = (G.nb v).card := by
    have he : G.nb v = insert z ((G.restrict S).nb v) := by
      ext t
      rw [mem_insert,G.restrict_mem]
      constructor
      · intro ht
        by_cases hi : t ∈ S
        · exact .inr ⟨hv,ht,hi⟩
        exact .inl (s.out_unique hv ht hi hz ho)
      rintro (rfl|ht)
      · exact hz
      exact ht.2.1
    rw [g.at_left,card_insert_of_notMem g.fresh,he,card_insert_of_notMem
      (fun h => ho (G.restrict_mem.mp h).2.2)]
  by_cases hux : u = x
  · subst u
    exact tip e s.xS s.xz (mem_sdiff.mp s.zT).2
  by_cases huc : u = c
  · subst u
    exact tip e.symm s.yS s.yw (mem_sdiff.mp s.wT).2
  rw [s.kept_nb e hu hux huc]

private theorem Arm.pair_seam (p : G.Arm x y (a :: b :: c :: l)) :
    G.Seam (G.verts \ {a,b}) x c a b := by
  have h := p.line
  rw [Line,Line,Line,List.headD_cons,List.headD_cons] at h
  obtain ⟨hxa,ha,hxb,hab,hb,hac,hbc,_⟩ := h
  have hca : c ≠ a := hac.symm
  have hcb := (G.ne hbc).symm
  apply Seam.swap
  refine ⟨insert_subset (G.sub hxa) (singleton_subset_iff.mpr (G.sub hab)),
    mem_insert_self _ _,mem_insert_of_mem (mem_singleton_self _),
    mem_sdiff.mpr ⟨G.src hxa,by simp [G.ne hxa,hxb]⟩,
    mem_sdiff.mpr ⟨G.sub hbc,by simp [hca,hcb]⟩,G.ne hab,
    fun hxc => p.left_notMem (by simp [hxc]),G.symm hxa,hbc,?_⟩
  intro v hv z hz ho
  simp only [mem_insert,mem_singleton] at hv ho
  rcases hv with rfl|rfl
  · rw [ha,mem_insert,mem_singleton] at hz
    exact .inl ⟨rfl,hz.resolve_right (fun h => ho (.inr h))⟩
  rw [hb,mem_insert,mem_singleton] at hz
  exact .inr ⟨rfl,hz.resolve_left (fun h => ho (.inl h))⟩

private theorem Arm.kept_joints (p : G.Arm x y (a :: b :: c :: l))
    (e : Adds (G.restrict (G.verts \ {a,b})) H x c) : H.joints = G.joints := by
  have s := p.pair_seam
  ext v
  constructor
  · intro hv
    have hv' := (mem_filter.mp hv).1
    rw [e.verts,G.restrict_verts s.sub] at hv'
    exact mem_joints.mpr ((s.kept_degree e hv').symm.trans (mem_joints.mp hv))
  intro hv
  have h : v ∉ ({a,b} : Finset V) := by
    intro ht
    rw [mem_insert,mem_singleton] at ht
    have hd := p.degree (List.mem_cons.mpr (ht.imp_right fun z => List.mem_cons.mpr (.inl z)))
    rw [mem_joints.mp hv] at hd
    contradiction
  exact mem_joints.mpr ((s.kept_degree e (mem_sdiff.mpr ⟨(mem_filter.mp hv).1,h⟩)).trans
    (mem_joints.mp hv))

private theorem Arm.remove_pair (p : G.Arm x y (a :: b :: c :: l))
    (e : Adds (G.restrict (G.verts \ {a,b})) H x c) : H.Arm x y (c :: l) := by
  have s := p.pair_seam
  have h := p.line
  rw [Line,Line,Line] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,ht⟩ := h
  obtain ⟨hx,hnd⟩ := List.nodup_cons.mp p.2.2.1
  obtain ⟨ha,hnd⟩ := List.nodup_cons.mp hnd
  obtain ⟨hb,hnd⟩ := List.nodup_cons.mp hnd
  have hv {z} (hz : z ∈ l ++ [y]) : z ∈ G.verts \ {a,b} := by
    have h' := List.mem_cons_of_mem c hz
    refine mem_sdiff.mpr ⟨?_,?_⟩
    · rcases List.mem_append.mp hz with hz|hz
      · exact p.in_verts (by simp [hz])
      rw [List.mem_singleton.mp hz]
      exact (mem_filter.mp p.right_joint).1
    rw [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact ha (List.mem_cons_of_mem _ h')
    exact hb h'
  have hn : x ∉ c :: (l ++ [y]) :=
    fun h => hx (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have hd : l.headD y ∈ l ++ [y] := by cases l <;> simp
  have hd' : l.headD y ∈ H.nb c := e.sub _ (G.restrict_mem.mpr ⟨s.yS,ht.head_mem,hv hd⟩)
  have hne : x ≠ l.headD y := fun h => hn (List.mem_cons_of_mem _ (h.symm ▸ hd))
  have hc : H.nb c = {x,l.headD y} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset (H.symm e.edge) (singleton_subset_iff.mpr hd'))
    rw [card_pair hne,s.kept_degree e s.yS,p.degree (by simp)]
  have hj := p.kept_joints e
  refine ⟨mem_joints.mp (hj.symm ▸ p.left_joint),mem_joints.mp (hj.symm ▸ p.right_joint),
    List.nodup_cons.mpr ⟨hn,hnd⟩,e.edge,hc,hne,ht.copy_inside hd' ?_⟩
  intro z hz
  exact s.kept_nb e (hv (List.mem_append_left _ hz)) (fun h => p.left_notMem (by simp [← h,hz]))
    (fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_append_left _ hz))

/-- Every original arm survives, either intact or shortened in either orientation. -/
private theorem Arm.transport_pair (p : G.Arm x y (a :: b :: c :: l))
    (e : Adds (G.restrict (G.verts \ {a,b})) H x c)
    {v : V} {m : List V} (q : G.Arm u v m) :
    ∃ n, H.Arm u v n ∧ (m.length = n.length ∨ 0 < n.length ∧ m.length = n.length + 2) := by
  by_cases hh : ∃ z ∈ m, z ∈ a :: b :: c :: l
  · obtain ⟨z,hz,hz'⟩ := hh
    rcases q.overlap p hz hz' with ⟨hu,hv,hm⟩|⟨hu,hv,hm⟩ <;> subst u v m
    · exact ⟨_,p.remove_pair e,.inr ⟨by simp,rfl⟩⟩
    exact ⟨_,(p.remove_pair e).reverse,.inr (by simp)⟩
  have hj := p.kept_joints e
  have hu : u ∈ H.joints := hj.symm ▸ q.left_joint
  have hv : v ∈ H.joints := hj.symm ▸ q.right_joint
  have hs {z : V} (hz : z ∈ m) : z ∈ G.verts \ {a,b} := by
    refine mem_sdiff.mpr ⟨q.in_verts hz,fun h => hh ⟨z,hz,?_⟩⟩
    rw [mem_insert,mem_singleton] at h
    exact List.mem_cons.mpr (h.imp_right fun t => List.mem_cons.mpr (.inl t))
  have h0 {z : V} (hz : z ∈ H.joints) : z ∈ G.verts \ {a,b} := by
    have h := (mem_filter.mp hz).1
    rwa [e.verts,G.restrict_verts sdiff_subset] at h
  have hh' : m.headD v ∈ G.verts \ {a,b} := by
    cases m with
    | nil => exact h0 hv
    | cons => exact hs (List.mem_cons_self ..)
  refine ⟨m,⟨mem_joints.mp hu,mem_joints.mp hv,q.2.2.1,q.line.copy_inside
    (e.sub _ (G.restrict_mem.mpr ⟨h0 hu,q.head_mem,hh'⟩)) ?_⟩,.inl rfl⟩
  intro z hz
  refine p.pair_seam.kept_nb e (hs hz) ?_ (fun hc => hh ⟨z,hz,by simp [hc]⟩)
  intro h
  have hd := q.degree hz
  rw [h,p.1] at hd
  contradiction

private theorem Routes.core_sights (r : H.Routes) (hs : r.Simple) (hj : H.joints.Nonempty)
    {f : V → Hue} (hf : H.Marked f) :
    ∃ t : V → V → Hue, (∀ x ∈ H.joints, ((r.core.nb x).image (t x)).card = 2) ∧
      ∀ ⦃x y : V⦄ ⦃l : List V⦄, H.Arm x y l → ArmFit l.length (f x) (t x y) (f y) (t y x) := by
  classical
  obtain ⟨v,_⟩ := hj
  let _ : Nonempty V := ⟨v⟩
  let t := fun z => f ∘ Function.invFunOn (r.dst z) (↑(H.nb z) : Set V)
  have ht {z w} (hz : z ∈ H.joints) (hw : w ∈ H.nb z) : t z (r.dst z w) = f w :=
    congrArg f ((hs z hz).leftInvOn_invFunOn hw)
  have ht' {z w m} (q : H.Arm z w m) : t z w = f (m.headD w) := by
    have h := ht q.left_joint q.head_mem
    rwa [(r.of_arm q).1] at h
  refine ⟨t,?_,?_⟩
  · intro z hz
    rw [r.core_nb hz,image_image,image_congr (f := t z ∘ r.dst z) (g := f) (fun _ hw => ht hz hw)]
    exact hf.skelFit.1 z hz
  intro z w m q
  rw [ht' q,ht' q.reverse]
  exact q.fit hf

private theorem LargeBad.no_long (h : LargeBad R) (below : G.BelowLarge)
    (p : G.Arm x y (a :: b :: c :: l)) : False := by
  have s := p.pair_seam
  have hn : c ∉ G.nb x := by
    intro hc
    have hca : c = a := p.head_eq (by simp) hc
    exact (mem_sdiff.mp s.zT).2 (hca ▸ s.yS)
  obtain ⟨H,e,hl⟩ := s.finish_edge h.linked hn
  have hj := p.kept_joints e
  have hm : 8 ≤ H.joints.card := by rw [hj]; exact h.many
  have hn' : 3 ≤ H.verts.card := le_trans (by omega : 3 ≤ H.joints.card)
    (card_le_card (filter_subset _ _))
  have hlt : H.verts.card < G.verts.card := by
    rw [e.verts,G.restrict_verts s.sub]
    exact lt_trans (Nat.lt_succ_self _) s.shrinks
  obtain ⟨r⟩ := has_routes hl hn'
  have he : r.core = R.core := by
    apply r.core_of_arms h.cubic hj.symm
    intro z w hw
    obtain ⟨m,q⟩ := R.core_mem_iff_arm.mp hw
    obtain ⟨n,q',_⟩ := p.transport_pair e q
    exact ⟨n,q'⟩
  have hs : r.Simple := r.core_cubic_iff.mp (he.symm ▸ h.cubic)
  have st : r.Stable 3 := (r.stable_iff hs).mpr (he.symm ▸ h.triple)
  have hj' : H.joints.Nonempty := card_pos.mp (by omega)
  have hf : H.Filled := by
    by_contra hb
    exact below H hlt r ⟨⟨hl,hn',(p.remove_pair e).has_mark (by simp),hb⟩,st,hm⟩
  obtain ⟨f,hf⟩ := hf
  obtain ⟨t,ht,ha⟩ := r.core_sights hs hj' hf
  rw [he,hj] at ht
  apply h.bad
  apply R.fill_via_core h.linked h.size (hj ▸ hj') f t ht
  intro z w m q
  obtain ⟨n,q',hlen⟩ := p.transport_pair e q
  rcases hlen with hlen|⟨hp,hlen⟩
  · rw [hlen]
    exact ha q'
  rw [hlen]
  exact (ha q').add_pair hp

theorem LargeBad.short_arm (h : LargeBad R) (b : G.BelowLarge) (p : G.Arm x y l) :
    l.length ≤ 2 := by
  rcases l with _|⟨a,_|⟨d,_|⟨c,l⟩⟩⟩
  · simp
  · simp
  · simp
  exact (h.no_long b p).elim

end Frame
end Chroma
end

/- BoardTwinLocal -/
section
/-! In the six-joint example with parallel links be, one is direct and
the other has odd positive length. Their reduced lengths distinguish them. -/
namespace Chroma.Board
open Finset

theorem twin_keyed_fast {x : ℕ} (hx : x ∈ twinBad) : (twin.withCode twinIndex x).Keyed := by
  rw [twinBad,List.mem_cons,List.mem_singleton] at hx
  rcases hx with rfl|rfl <;> unfold Keyed <;> decide +kernel

private def twin_triples (x : ℕ) : List (ℕ × ℕ × ℕ) :=
  [(0,2,0),(0,3,1),(0,5,0),(1,4,0),(1,4,bitPair x 4),(1,5,0),(2,3,1),(2,5,0),(3,4,1)]

private theorem twin_ports_local {x : ℕ} (hx : x ∈ twinBad) :
    ∀ k < 3*twin.size, k < twin.mate k →
      (k/3,twin.mate k/3,bitPair x (dataIx twinIndex k)) ∈ twin_triples x := by
  rw [twinBad,List.mem_cons,List.mem_singleton] at hx
  have ports : ∀ k < 3*twin.size, k < twin.mate k →
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 7 ∨ k = 8 ∨ k = 11 := by decide +kernel
  intro k hk ho
  rcases ports k hk ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hx with rfl|rfl <;> decide +kernel

private theorem twin_word_local (n : ℕ) (ho : n % 2 = 1) :
    ∃ x ∈ twinBad, armRep n = bitPair x 4 := by
  by_cases hn : n = 1
  · exact ⟨69892,by decide,by rw [hn]; decide⟩
  · refine ⟨70404,by decide,?_⟩
    rw [show bitPair 70404 4 = 3 by decide,armRep,ite_eq_right (by omega : ¬ n < 2),ho]

variable {V : Type} [DecidableEq V] {G : Frame V} {a b c d e f : V}

/-- A concrete recognition criterion, including all odd lengths on the second be arm. -/
theorem twin_of_arms_local (R : G.Routes) (hn : G.joints.card = 6)
    (hv : G.joints = {a,b,c,d,e,f})
    (hac : c ∈ G.nb a) (haf : f ∈ G.nb a) (hbe : e ∈ G.nb b)
    (hbf : f ∈ G.nb b) (hcf : f ∈ G.nb c)
    (had : ∃ u, G.Arm a d [u]) (hcd : ∃ u, G.Arm c d [u]) (hde : ∃ u, G.Arm d e [u])
    (ho : ∃ s, G.Arm b e s ∧ s.length % 2 = 1) : Among R twin twinIndex twinBad := by
  obtain ⟨u,hu⟩ := had
  obtain ⟨w,hw⟩ := hcd
  obtain ⟨t,ht⟩ := hde
  obtain ⟨s,hs,ho⟩ := ho
  obtain ⟨x,hx,he⟩ := twin_word_local _ ho
  let v := fun i : ℕ => ([a,b,c,d,e,f][i]?).getD a
  have hverts : (range twin.size).image v = G.joints := by
    rw [show range twin.size = {0,1,2,3,4,5} by decide,image_insert,image_insert,image_insert,
      image_insert,image_insert,image_singleton]
    exact hv.symm
  have hi : Set.InjOn v (↑(range twin.size) : Set ℕ) :=
    card_image_iff.mp (by rw [hverts,card_range,hn]; decide)
  have joint (i : ℕ) (h : i < 6) : v i ∈ G.joints := by
    rw [← hverts]
    exact mem_image_of_mem v (mem_range.mpr h)
  have direct (i j : ℕ) (hi : i < 6) (hj : j < 6) (h : v j ∈ G.nb (v i)) :
      G.Arm (v i) (v j) [] :=
    ⟨Frame.mem_joints.mp (joint i hi),Frame.mem_joints.mp (joint j hj),
      by simp [G.ne h],h⟩
  have table : ∀ T ∈ twin_triples x,
      ∃ L, G.Arm (v T.1) (v T.2.1) L ∧ armRep L.length = T.2.2 := by
    intro T hT
    simp only [twin_triples,List.mem_cons,List.not_mem_nil,or_false] at hT
    rcases hT with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨[],direct 0 2 (by decide) (by decide) hac,rfl⟩
    · exact ⟨[u],hu,rfl⟩
    · exact ⟨[],direct 0 5 (by decide) (by decide) haf,rfl⟩
    · exact ⟨[],direct 1 4 (by decide) (by decide) hbe,rfl⟩
    · exact ⟨s,hs,he⟩
    · exact ⟨[],direct 1 5 (by decide) (by decide) hbf,rfl⟩
    · exact ⟨[w],hw,rfl⟩
    · exact ⟨[],direct 2 5 (by decide) (by decide) hcf,rfl⟩
    · exact ⟨[t],ht,rfl⟩
  exact ⟨x,hx,instance_of_arms R (twin_keyed_fast hx) hverts hi
    (fun k hk ho => table _ (twin_ports_local hx k hk ho))⟩

end Chroma.Board
end

/- FlexiblePiece -/
section
/-! A marked branch with a top-coloured root. Each other contact can
replace one outer top hue by a finite hue fixed at that contact. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}
  {r a x w : V} {c g q alt : V → Hue} {f : Hue}

theorem OnPiece.permute (h : G.OnPiece S c q) (e : Equiv.Perm Hue)
    (he : e topHue = topHue) : G.OnPiece S (e ∘ c) (e ∘ q) := by
  have eq : (fun v => if v ∈ S then (e ∘ c) v else (e ∘ q) v) =
      e ∘ (fun v => if v ∈ S then c v else q v) := by
    funext v
    by_cases hv : v ∈ S <;> simp only [Function.comp_apply,hv,ite_true,ite_false]
  unfold OnPiece
  rw [eq]
  exact fun x hx => ⟨fun y hy => e.injective.ne ((h x hx).1 y hy),(h x hx).2.permute e he⟩

theorem Flexible.permute (h : G.Flexible S r a c alt f) (e : Equiv.Perm Hue)
    (he : e topHue = topHue) : G.Flexible S r a (e ∘ c) (e ∘ alt) (e f) := by
  have fin {b : Hue} (hb : b ≠ topHue) : e b ≠ topHue := he ▸ (e.injective.ne hb)
  refine ⟨(congrArg e h.root).trans he,fin h.ban,?_,?_⟩
  · intro z hz hn
    obtain ⟨hc,ha,hne⟩ := h.tips z hz hn
    exact ⟨fin hc,fin ha,e.injective.ne hne⟩
  intro q ha hb hq
  have inv (v : V) (b : Hue) : (e.symm ∘ q) v = b ↔ q v = e b := e.symm_apply_eq
  have top (v : V) : (e.symm ∘ q) v = topHue ↔ q v = topHue := by rw [inv,he]
  have hp : G.OnPiece S c (e.symm ∘ q) := by
    apply h.works _ (mt (top a).mp ha) (mt (inv a f).mp hb)
    intro z hz hn w hw hw'
    obtain ⟨hv,hu⟩ := hq z hz hn w hw (mt (top w).mpr hw')
    exact ⟨(inv w _).mpr hv,fun y hy hy' => (top y).mpr (hu y hy hy')⟩
  have eq : e ∘ (e.symm ∘ q) = q := funext fun v => e.apply_symm_apply (q v)
  simpa only [eq] using hp.permute e he

private theorem tip_degree (hx : x ∈ G.cutTips S) : ((G.restrict S).nb x).card ≤ 2 := by
  obtain ⟨hs,ho⟩ := G.mem_cutTips.mp hx
  rw [G.restrict_nb hs]
  have := card_pos.mpr ho
  have := card_sdiff_add_card_inter (G.nb x) S
  have := G.bound x
  omega

/-- Realize a front hue at one outside neighbour. Other outside
neighbours, if present, play the role of the remaining marks. -/
private theorem realize_front (hp : (G.restrict S).Proper c) (hi : ∀ v ∈ S, g v = c v)
    (hx : x ∈ S) (hw : w ∈ G.nb x \ S) (hf : (G.restrict S).Front c x (g w))
    (ho : ∀ y ∈ G.nb x \ S, y ≠ w → g y = topHue) :
    (∀ y ∈ G.nb x, g x ≠ g y) ∧ G.Local g x := by
  let E := (G.nb x \ S).erase w
  have hd : E.card + 1 + ((G.restrict S).nb x).card = (G.nb x).card := by
    have := card_pos.mpr (show (G.nb x \ S).Nonempty from ⟨w,hw⟩)
    have := card_sdiff_add_card_inter (G.nb x) S
    rw [G.restrict_nb hx,show E.card = (G.nb x \ S).card - 1 from card_erase_of_mem hw]
    omega
  have him : (G.nb x).image g =
      insert (g w) (E.image g ∪ ((G.restrict S).nb x).image c) := by
    have hn : G.nb x = insert w (E ∪ (G.restrict S).nb x) := by
      rw [← insert_union,show insert w E = G.nb x \ S from insert_erase hw,G.restrict_nb hx]
      ext y
      simp only [mem_union,mem_sdiff,mem_inter]
      tauto
    have eq : ((G.restrict S).nb x).image g = ((G.restrict S).nb x).image c :=
      image_congr fun v hv => hi v (G.restrict_mem.mp hv).2.2
    rw [hn,image_insert,image_union,eq]
  suffices h : g x ∉ (G.nb x).image g ∧ G.Local g x from
    ⟨fun y hy he => h.1 (mem_image.mpr ⟨y,hy,he.symm⟩),h.2⟩
  rw [Local,hi x hx,him]
  obtain ⟨hne,hf⟩ := hf
  rcases E.eq_empty_or_nonempty with hem|⟨u,hu⟩
  · rw [hem,card_empty] at hd
    have he : (G.nb x).card = 3 ↔ ((G.restrict S).nb x).card = 2 := by omega
    rw [hem,image_empty,empty_union,insert_comm topHue]
    simp only [he]
    exact ⟨fun h => (mem_insert.mp h).elim hne (hp.notMem_image x),hf⟩
  · have eq : E.image g = {topHue} := by
      ext t
      rw [mem_image,mem_singleton]
      have ht (y : V) (hy : y ∈ E) := ho y (mem_erase.mp hy).2 (mem_erase.mp hy).1
      exact ⟨fun ⟨y,hy,he⟩ => he ▸ ht y hy,fun he => ⟨u,hu,(ht u hu).trans he.symm⟩⟩
    have hlt : ((G.restrict S).nb x).card ≠ 2 := by
      have := card_pos.mpr (show E.Nonempty from ⟨u,hu⟩)
      have := G.bound x
      omega
    rw [ite_eq_right hlt] at hf
    rw [eq,singleton_union,insert_comm topHue,insert_idem]
    refine ⟨fun h => (mem_insert.mp h).elim hne fun h' =>
      (mem_insert.mp h').elim hf.1 (hp.notMem_image x),?_⟩
    split
    · exact hf.2
    · exact hf

omit [DecidableEq V] in
private theorem top_ban {H : Frame V} {t : Hue} (hr : H.Rooted c r t)
    (hc : c r = topHue) (hd : (H.nb r).card = 2) :
    ∃ b, b ≠ topHue ∧ ∀ u, u ≠ topHue → u ≠ b → H.Front c r u := by
  have hv : H.Valid c := by
    refine ⟨hr.1,fun y hy he => ?_⟩
    have hl := hr.2.2 y hy (by rintro rfl; omega)
    rwa [Local,ite_eq_left he] at hl
  obtain ⟨s,t,hne,hs,ht⟩ := two_allow hv r
  have pair : ∀ i j : Hue, i ≠ j → topHue ≠ i → topHue ≠ j →
      ∃ b : Hue, b ≠ topHue ∧ ∀ u : Hue, u ≠ topHue → u ≠ b → u = i ∨ u = j := by decide
  obtain ⟨b,hb,h⟩ := pair s t hne (hc ▸ hs.1) (hc ▸ ht.1)
  refine ⟨b,hb,fun u hu hu' => ⟨by rw [hc]; exact hu.symm,?_⟩⟩
  rw [ite_eq_left hd]
  rcases h u hu hu' with rfl|rfl
  · exact hs.2 hd
  · exact ht.2 hd

/-- The degree bound makes the displayed outside neighbour at a
top-coloured root unique. Other contacts need not have unique exits. -/
theorem TopRoot.flexible (ht : (G.restrict S).TopRoot r) (hs : S ⊆ G.verts)
    (ha : a ∈ G.nb r \ S) : ∃ c alt f, G.Flexible S r a c alt f := by
  have hd := ht.degree
  obtain ⟨c,t,_,hc,hr⟩ := ht
  obtain ⟨b,hb,hfront⟩ := top_ban hr hc hd
  have each (x : V) (hx : x ∈ G.cutTips S) (hn : x ≠ r) :
      ∃ u, c x ≠ topHue ∧ u ≠ topHue ∧ (G.restrict S).Front c x u := by
    have hxs := (G.mem_cutTips.mp hx).1
    have hl := hr.2.2 x (mem_inter.mpr ⟨hs hxs,hxs⟩) hn
    have hf := (hl.front_top (tip_degree hx)).1
    obtain ⟨u,hu,he⟩ := hr.1.front_finite hf (tip_degree hx)
    exact ⟨u,hf,hu,he⟩
  choose! alt hfin hposs htest using each
  refine ⟨c,alt,b,hc,hb,fun z hz hn =>
    ⟨hfin z hz hn,hposs z hz hn,(htest z hz hn).1⟩,?_⟩
  intro q hqa hqb hq
  let g := fun v => if v ∈ S then c v else q v
  have hi : ∀ v ∈ S, g v = c v := fun _ hv => ite_eq_left hv
  have ho {x y : V} (hy : y ∈ G.nb x \ S) : g y = q y := ite_eq_right (mem_sdiff.mp hy).2
  intro x hx
  by_cases he : x = r
  · subst x
    have eq : G.nb r \ S = {a} := by
      have := card_sdiff_add_card_inter (G.nb r) S
      have := G.bound r
      rw [G.restrict_nb hx] at hd
      exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr ha)
        (by rw [card_singleton]; omega)).symm
    apply realize_front hr.1 hi hx ha (by rw [ho ha]; exact hfront _ hqa hqb)
    intro y hy hn
    exact (hn (mem_singleton.mp (eq ▸ hy))).elim
  have hl := hr.2.2 x (mem_inter.mpr ⟨hs hx,hx⟩) he
  by_cases hm : G.nb x ⊆ S
  · rw [Local,G.restrict_nb hx,inter_eq_left.mpr hm] at hl
    change (∀ y ∈ G.nb x, g x ≠ g y) ∧ G.Local g x
    refine ⟨fun y hy => ?_,?_⟩
    · rw [hi x hx,hi y (hm hy)]
      exact hr.1 (G.restrict_mem.mpr ⟨hx,hy,hm hy⟩)
    · rw [Local,hi x hx,image_congr (fun y hy => hi y (hm hy))]
      exact hl
  obtain ⟨w,hw,hw'⟩ := not_subset.mp hm
  have hwS : w ∈ G.nb x \ S := mem_sdiff.mpr ⟨hw,hw'⟩
  have htip := G.mem_cutTips.mpr ⟨hx,⟨w,hwS⟩⟩
  by_cases hu : ∃ y ∈ G.nb x \ S, q y ≠ topHue
  · obtain ⟨y,hy,hy'⟩ := hu
    obtain ⟨hyq,htop⟩ := hq x htip he y hy hy'
    apply realize_front hr.1 hi hx hy (by rw [ho hy,hyq]; exact htest x htip he)
    exact fun z hz hn => (ho hz).trans (htop z hz hn)
  have alltop (y : V) (hy : y ∈ G.nb x \ S) : g y = topHue :=
    (ho hy).trans (by by_contra hn; exact hu ⟨y,hy,hn⟩)
  exact realize_front hr.1 hi hx hwS (by
    rw [alltop w hwS]; exact hl.front_top (tip_degree htip)) (fun y hy _ => alltop y hy)

end Chroma.Frame
end

/- OSMatched -/
section
namespace Chroma.OS

theorem filled_of_possible {g : Core} {m t : ℕ} {rs : List Law}
    {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes} {f : ℕ → V}
    (hg : (g,t,rs) ∈ ruleBook) (hp : Possible g rs m)
    (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) (hj : G.joints.Nonempty) (hs : R.Simple)
    (hf : R.core.Models g.table f)
    (we : ∀ (i : ℕ) (hi : i < g.edges.length), ∃ l,
      G.Arm (f g.edges[i].1) (f g.edges[i].2) l ∧ l.length = armLength m t i) :
    G.Filled := by
  obtain ⟨ms,hm,hm'⟩ := markBook hg hp
  exact colored hm hl hn hj hs hf hm' we

end Chroma.OS
end

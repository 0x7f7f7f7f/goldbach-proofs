import Conjectures.ArxivProblems.FourHomogeneous.Part01
import Conjectures.ArxivProblems.FourHomogeneous.Part10
import Conjectures.ArxivProblems.FourHomogeneous.Part26
import Conjectures.ArxivProblems.FourHomogeneous.Part30
import Conjectures.ArxivProblems.FourHomogeneous.Part31
import Conjectures.ArxivProblems.FourHomogeneous.Part32
import Conjectures.ArxivProblems.FourHomogeneous.Part33
import Conjectures.ArxivProblems.FourHomogeneous.Part34

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- OctPlug -/
section
/-! When there are at most seven edges from the core and the exterior
splits, one side of the split sends three edges to the core. Adjoin this
side, ordering the three attachment sites by their old indices. -/
namespace Chroma.Oct
open Ten Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {P : Core} {v : ℕ → V} {S : Finset V}

namespace Plug
open Growth

/-- Keep the zero internal cut in the witness so that all three edges
of the chosen shore have their other endpoint in the core. -/
theorem shore (H : G.LongStage) (hs : S ⊆ G.verts) (hi : G.cross S ≤ 7)
    (bad : ¬ (G.restrict (G.verts \ S)).Linked 1) :
    6 ≤ G.cross S ∧ ∃ A ⊆ G.verts \ S, G.cross A = 3 ∧
      (G.restrict (G.verts \ S)).cross A = 0 := by
  let U := G.verts \ S
  have hu : U ⊆ G.verts := sdiff_subset
  unfold Frame.Linked at bad
  rw [G.restrict_verts hu] at bad
  push Not at bad
  obtain ⟨A,ha,hne,hz⟩ := bad
  have left := H.linked A ⟨ha.1.trans hu,fun e => ha.2 (hu.trans e)⟩ hne
  have right := H.linked (U \ A) ⟨sdiff_subset.trans hu,fun e => by
    obtain ⟨x,hx⟩ := hne
    exact (mem_sdiff.mp (e (hu (ha.1 hx)))).2 hx⟩ (sdiff_nonempty.mpr ha.2)
  change (G.restrict U).cross A < 1 at hz
  have zero : (G.restrict U).cross A = 0 := by omega
  have he := G.cross_partition hu ha.1
  rw [zero,show G.cross U = G.cross S from G.cross_compl hs] at he
  refine ⟨by omega,?_⟩
  by_cases e : G.cross A = 3
  · exact ⟨A,ha.1,e,zero⟩
  exact ⟨U \ A,sdiff_subset,by omega,Frame.closed_sdiff hu ha.1 zero⟩

/-- The three outer endpoints either coincide or span a triangle. The
inner endpoints are distinct in both cases. -/
theorem ends (H : G.LongStage) (hs : S ⊆ G.verts) (lo : 4 ≤ S.card)
    {A : Finset V} (ha : A ⊆ G.verts \ S) (he : G.cross A = 3)
    (hz : (G.restrict (G.verts \ S)).cross A = 0) :
    ∃ a b : Fin 3 → V, Function.Injective b ∧
      (∀ i, a i ∉ S ∧ b i ∈ S ∧ a i ∈ G.nb (b i)) ∧
      ((∀ i j, a i = a j) ∨ ∀ i j, j ≠ i → a j ∈ G.nb (a i)) := by
  have sub := ha.trans sdiff_subset
  have far : 4 ≤ (G.verts \ A).card := lo.trans (card_le_card
    (fun _ hx => mem_sdiff.mpr ⟨hs hx,fun h => (mem_sdiff.mp (ha h)).2 hx⟩))
  have hit {x y : V} (hx : x ∈ A) (hy : y ∈ G.nb x) (hn : y ∉ A) : y ∈ S := by
    by_contra h
    exact hn (Frame.cross_zero_iff_closed.mp hz x hx
      (G.restrict_mem.mpr ⟨ha hx,hy,mem_sdiff.mpr ⟨G.sub hy,h⟩⟩))
  rcases H.toLevel.small_shore sub far he with one | three
  · obtain ⟨x,rfl⟩ := card_eq_one.mp one
    have hx : x ∈ ({x} : Finset V) := mem_singleton_self x
    let e : Fin 3 ≃ ↥(G.nb x) :=
      (Fintype.equivFinOfCardEq ((Fintype.card_coe (G.nb x)).trans (H.cubic x (sub hx)))).symm
    refine ⟨fun _ => x,fun i => (e i).val,fun _ _ q => e.injective (Subtype.ext q),
      fun i => ⟨(mem_sdiff.mp (ha hx)).2,hit hx (e i).property ?_,G.symm (e i).property⟩,
      .inl (fun _ _ => rfl)⟩
    exact fun q => (G.ne (e i).property) (mem_singleton.mp q).symm
  obtain ⟨a,b,p⟩ := H.linked.portCut_three H.cubic sub (by omega) (by omega) he
  exact ⟨a,b,p.injB,fun i => ⟨(mem_sdiff.mp (ha (p.left i))).2,
    hit (p.left i) (p.adj i) (mem_sdiff.mp (p.right i)).2,G.symm (p.adj i)⟩,
    .inr (fun i j ne => G.restrict_sub A _ (p.ports_adjacent three.le ne))⟩

variable {i j k : ℕ} {x y z : V}

omit [DecidableEq V] in
theorem oldRows {n p q : ℕ} {u : ℕ → V}
    (ei : extend P.rows.length v u n ∈ G.nb (v i))
    (ej : extend P.rows.length v u p ∈ G.nb (v j))
    (ek : extend P.rows.length v u q ∈ G.nb (v k)) :
    ∀ a < P.rows.length, ∀ b ∈ (if a = i then P.rows[a]?.getD [] ++ [n] else
        if a = j then P.rows[a]?.getD [] ++ [p] else if a = k then P.rows[a]?.getD [] ++ [q]
        else P.rows[a]?.getD []),
      b ∈ P.rows[a]?.getD [] ∨ extend P.rows.length v u b ∈ G.nb (v a) := by
  intro a _ b hb
  split_ifs at hb with e e e
  · subst a
    rcases List.mem_append.mp hb with m | m
    · exact .inl m
    rw [List.mem_singleton.mp m]
    exact .inr ei
  · subst a
    rcases List.mem_append.mp hb with m | m
    · exact .inl m
    rw [List.mem_singleton.mp m]
    exact .inr ej
  · subst a
    rcases List.mem_append.mp hb with m | m
    · exact .inl m
    rw [List.mem_singleton.mp m]
    exact .inr ek
  exact .inl hb

theorem point (h : P.Sound) (c : G.Copy P.rows v)
    (hi : P.Port i) (hj : P.Port j) (hk : P.Port k)
    (ox : CagePlace.Outside P v x)
    (ei : x ∈ G.nb (v i)) (ej : x ∈ G.nb (v j)) (ek : x ∈ G.nb (v k)) :
    ∃ u, G.Copy (addPlug P.rows i j k false) u := by
  let u : ℕ → V := fun _ => x
  have hx : extend P.rows.length v u P.rows.length = x := new P.rows.length 0
  unfold addPlug
  refine ⟨_,enlarge h c _ _ u (fun _ _ => G.sub ei) (fun _ _ => ox) ?_ ?_ ?_⟩
  · intro a ha b hb _
    change a < 1 at ha
    change b < 1 at hb
    omega
  · exact oldRows (P := P) (n := P.rows.length) (p := P.rows.length) (q := P.rows.length)
      (by rw [hx]; exact ei) (by rw [hx]; exact ej) (by rw [hx]; exact ek)
  intro a ha b hb
  change a < 1 at ha
  obtain rfl : a = 0 := by omega
  simp at hb
  rcases hb with rfl | rfl | rfl
  · rw [old hi.1]
    exact G.symm ei
  · rw [old hj.1]
    exact G.symm ej
  rw [old hk.1]
  exact G.symm ek

theorem triangle (h : P.Sound) (c : G.Copy P.rows v)
    (hi : P.Port i) (hj : P.Port j) (hk : P.Port k)
    (ox : CagePlace.Outside P v x) (oy : CagePlace.Outside P v y) (oz : CagePlace.Outside P v z)
    (ei : x ∈ G.nb (v i)) (ej : y ∈ G.nb (v j)) (ek : z ∈ G.nb (v k))
    (xy : y ∈ G.nb x) (xz : z ∈ G.nb x) (yz : z ∈ G.nb y) :
    ∃ u, G.Copy (addPlug P.rows i j k true) u := by
  let u : ℕ → V := fun a => if a = 0 then x else if a = 1 then y else z
  have hx : extend P.rows.length v u P.rows.length = x := new P.rows.length 0
  have hy : extend P.rows.length v u (P.rows.length+1) = y := new P.rows.length 1
  have hz : extend P.rows.length v u (P.rows.length+2) = z := new P.rows.length 2
  unfold addPlug
  refine ⟨_,enlarge h c _ _ u ?_ ?_ ?_ ?_ ?_⟩
  · intro a ha
    change a < 3 at ha
    interval_cases a
    · exact G.sub ei
    · exact G.sub ej
    exact G.sub ek
  · intro a ha
    change a < 3 at ha
    interval_cases a
    · exact ox
    · exact oy
    exact oz
  · intro a ha b hb
    change a < 3 at ha
    change b < 3 at hb
    interval_cases a <;> interval_cases b <;>
      simp [u,G.ne xy,G.ne xz,G.ne yz,(G.ne xy).symm,(G.ne xz).symm,(G.ne yz).symm]
  · exact oldRows (P := P) (n := P.rows.length) (p := P.rows.length+1) (q := P.rows.length+2)
      (by rw [hx]; exact ei) (by rw [hy]; exact ej) (by rw [hz]; exact ek)
  intro a ha b hb
  change a < 3 at ha
  interval_cases a
  · simp at hb
    rcases hb with rfl | rfl | rfl
    · rw [old hi.1]
      exact G.symm ei
    · rw [hy]
      exact xy
    rw [hz]
    exact xz
  · simp at hb
    rcases hb with rfl | rfl | rfl
    · rw [old hj.1]
      exact G.symm ej
    · rw [hx]
      exact G.symm xy
    rw [hz]
    exact yz
  simp at hb
  rcases hb with rfl | rfl | rfl
  · rw [old hk.1]
    exact G.symm ek
  · rw [hx]
    exact G.symm xz
  rw [hy]
  exact G.symm yz

end Plug

theorem grow_split (H : G.LongStage) (hs : S ⊆ G.verts)
    (m : (G.restrict S).Models P.rows v) (h : P.Sound)
    (lo : 4 ≤ P.rows.length) (hi : G.cross S ≤ 7)
    (bad : ¬ (G.restrict (G.verts \ S)).Linked 1) :
    6 ≤ G.cross S ∧ ∃ i j k, P.Port i ∧ P.Port j ∧ P.Port k ∧ i < j ∧ j < k ∧
      ∃ b : Bool, ∃ u, G.Copy (addPlug P.rows i j k b) u := by
  obtain ⟨low,A,ha,he,hz⟩ := Plug.shore H hs hi bad
  have size : S.card = P.rows.length := by
    rw [← G.restrict_verts hs,m.verts,card_image_of_injOn m.inj,card_range]
  obtain ⟨a,b,inj,hits,shape⟩ := Plug.ends H hs (by omega) ha he hz
  have get (r : Fin 3) : ∃ i, P.Port i ∧ v i = b r := by
    obtain ⟨ho,hin,eadj⟩ := hits r
    obtain ⟨i,hi,eq,hd⟩ := m.exit_index h.wf hin eadj ho
    rw [h.sizes i hi] at hd
    exact ⟨i,⟨hi,by split at hd <;> omega⟩,eq⟩
  choose t pt et using get
  have it : Function.Injective t := fun r s e =>
    inj ((et r).symm.trans ((congrArg v e).trans (et s)))
  obtain ⟨row,σ,sort,ij,jk⟩ := Slots.sort_three it
  have info (r : Fin 3) : P.Port (row.idx r) ∧ CagePlace.Outside P v (a (σ.symm r)) ∧
      a (σ.symm r) ∈ G.nb (v (row.idx r)) := by
    have eq : t (σ.symm r) = row.idx r := by rw [sort,Function.comp_apply,σ.apply_symm_apply]
    refine ⟨eq ▸ pt _,?_,?_⟩
    · intro l hl e
      apply (hits (σ.symm r)).1
      rw [e]
      exact (mem_inter.mp (m.copy.verts (mem_image_of_mem v (mem_range.mpr hl)))).2
    rw [← eq,et]
    exact (hits (σ.symm r)).2.2
  obtain ⟨pi,ox,ei⟩ := info 0
  obtain ⟨pj,oy,ej⟩ := info 1
  obtain ⟨pk,oz,ek⟩ := info 2
  refine ⟨low,row.i,row.j,row.k,pi,pj,pk,ij,jk,?_⟩
  rcases shape with one | three
  · rw [one (σ.symm 1) (σ.symm 0)] at ej
    rw [one (σ.symm 2) (σ.symm 0)] at ek
    exact ⟨false,Plug.point h m.copy.lift_restrict pi pj pk ox ei ej ek⟩
  exact ⟨true,Plug.triangle h m.copy.lift_restrict pi pj pk ox oy oz ei ej ek
    (three _ _ (σ.symm.injective.ne (by decide : (1 : Fin 3) ≠ 0)))
    (three _ _ (σ.symm.injective.ne (by decide : (2 : Fin 3) ≠ 0)))
    (three _ _ (σ.symm.injective.ne (by decide : (2 : Fin 3) ≠ 1)))⟩

end Chroma.Oct
end

/- PaneTrail -/
section
namespace Chroma.Frame.Pane
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {B T : Finset V}
  {x y z : V} {i j k m : ℕ} {v w : ℕ → V}

def extra (v w : ℕ → V) (i : ℕ) : ℕ := if w i = v i then 0 else 1

private theorem addTip (h : G.TrailIn T x y m) (c : (G.restrict B).Contact x z)
    (hf : z ≠ x → z ∉ T) :
    G.TrailIn (insert z T) z y (m + if z = x then 0 else 1) := by
  by_cases hz : z = x
  · subst z
    rw [ite_eq_left rfl,Nat.add_zero]
    obtain ⟨f,hx,hy,hm,hi,he⟩ := h
    exact ⟨f,hx,hy,fun i hi' => mem_insert_of_mem (hm i hi'),hi,he⟩
  rw [ite_eq_right hz]
  exact h.first_out (hf hz) (G.symm (G.restrict_sub B _ (c.leaf hz).1))

/-- The two leaves, when present, lie outside this set. -/
private def spine (G : Frame V) (B : Finset V) : Finset V :=
  B.filter fun x => 2 ≤ ((G.restrict B).nb x).card

private theorem tips (p : (G.restrict B).Pane k v w) (hi : i < k) (hj : j < k)
    (hij : i < j) (t : G.TrailIn (spine G B) (v i) (v j) m) :
    G.TrailIn B (w i) (w j) (m + extra v w i + extra v w j) := by
  have fresh (l : ℕ) (hl : l < k) (h : w l ≠ v l) : w l ∉ spine G B := by
    intro h'
    have := (mem_filter.mp h').2
    have := ((p.contact l hl).leaf h).2.2
    omega
  have ne : w j ≠ w i :=
    fun e => hij.ne' (p.w_inj (mem_range.mpr hj) (mem_range.mpr hi) e)
  have left := addTip t (p.contact i hi) (fresh i hi)
  have right := addTip left.turn (p.contact j hj)
    (fun h u => fresh j hj h ((mem_insert.mp u).resolve_left ne))
  obtain ⟨f,hx,hy,hm,hinj,he⟩ := right.turn
  have sub : insert (w j) (insert (w i) (spine G B)) ⊆ B :=
    insert_subset (mem_inter.mp (p.w_mem hj)).2
      (insert_subset (mem_inter.mp (p.w_mem hi)).2 (filter_subset _ _))
  exact ⟨f,hx,hy,fun l hl => sub (hm l hl),hinj,he⟩

theorem trail_line (p : (G.restrict B).Pane k v w) (hi : i < k) (hj : j < k)
    (hij : i < j) : G.TrailIn B (w i) (w j) (j-i + extra v w i + extra v w j) := by
  apply p.tips hi hj hij
  refine ⟨fun l => v (i+l),rfl,congrArg v (by omega),?_,?_,?_⟩
  · intro l hl
    have h : i+l < k := by omega
    exact mem_filter.mpr ⟨(mem_inter.mp (p.mem _ h)).2,(p.contact _ h).degree⟩
  · intro a ha b hb e
    have := p.inj (mem_range.mpr (show i+a < k by omega))
      (mem_range.mpr (show i+b < k by omega)) e
    omega
  · intro l hl
    exact G.restrict_sub B _ (p.edge (i+l) (by omega))

theorem trail_wrap (p : (G.restrict B).Pane k v w) (c : (G.restrict B).Circuit m v)
    (hi : i < k) (hj : j < k) (hij : i < j) (hjm : j < m) :
    G.TrailIn B (w i) (w j) (m+i-j + extra v w i + extra v w j) := by
  apply p.tips hi hj hij
  have a := (WheelArc.wrap hij hjm).rev
  refine ⟨fun l => v (turnAt m j (m+i-j-l)),congrArg v a.first,congrArg v a.last,?_,?_,?_⟩
  · intro l hl
    have h := (a.span l hl).1
    exact mem_filter.mpr ⟨(G.restrict_mem.mp (c.edge _ h)).1,c.two_nb h⟩
  · intro u hu t ht e
    exact a.inj _ hu _ ht (c.inj (mem_range.mpr (a.span u hu).1) (mem_range.mpr (a.span t ht).1) e)
  · intro l hl
    exact G.restrict_sub B _ ((c.arc_half a).edge l hl)

end Chroma.Frame.Pane
end

/- GrovePeel -/
section
namespace Chroma.Short.Graft
open Finset OS Chroma.Frame

variable {V : Type} [DecidableEq V] {H : Frame V} {x : V} {X : Finset V}

private theorem low_leaf (hl : H.Linked 1) (hp : H.P3) (h : ¬ H.Linked 2) :
    ∃ T, H.Block T ∧ H.cross T = 1 ∧ 2 * H.boundary T ≤ H.holes + 2 := by
  obtain ⟨T,U,ht,hu,hne,hc,hd⟩ := hl.two_leaves h
  have sub : ({T,U} : Finset (Finset V)) ⊆ H.blocks :=
    insert_subset (mem_blocks.mpr ht) (singleton_subset_iff.mpr (mem_blocks.mpr hu))
  have le := sum_le_sum_of_subset_of_nonneg (f := fun A => H.boundary A - 3) sub
    (fun _ _ _ => Nat.zero_le _)
  have hc' := card_le_card sub
  rw [sum_pair hne] at le
  rw [card_pair hne] at hc'
  have := hp.block_excess hl h
  by_cases e : H.boundary T ≤ H.boundary U
  · exact ⟨T,ht,hc,by omega⟩
  · exact ⟨U,hu,hd,by omega⟩

theorem peel (hl : H.Linked 1) (hp : H.P3) (h : ¬ H.Linked 2) :
    ∃ X x y, H.Bridge X x y ∧ H.Block (H.verts \ X) ∧
      2 * (H.restrict (H.verts \ X)).holes ≤ H.holes + 2 := by
  obtain ⟨T,ht,hc,he⟩ := low_leaf hl hp h
  obtain ⟨x,y,e⟩ := ht.leaf_iff.mp hc
  refine ⟨_,_,_,e.swap,?_⟩
  rwa [e.compl_compl,H.holes_restrict e.sub,and_iff_right ht]

theorem leaf (ht : H.Thin) (hl : H.Linked 2) (hm : 3 ≤ H.holes)
    (hu : 2*H.holes ≤ 12) (hf : H.holes = 6 → ¬ H.HasCircuit 4) (hx : x ∈ H.verts) :
    ∃ (t : Table) (f : ℕ → V), H.Models t f ∧ f 0 = x ∧ H.holes = max 3 t.length ∧
      (t = oneTile.table ∨ t = (cycleTile 3).table ∨ t = (cycleTile 5).table) := by
  have h : H.holes ≤ 5 := by
    have hn : H.holes ≠ 6 := fun e => ht.no_six hl (hf e) e
    omega
  rcases ht with ho|hr|he
  · obtain ⟨e,f,m⟩ := single_seed ho
    have hv := card_eq_one.mp ho
    obtain ⟨w,hw⟩ := hv
    have he := m.copy.verts (mem_image_of_mem f (mem_range.mpr (by decide : 0 < Forest.w3_0.length)))
    rw [hw,mem_singleton] at hx he
    exact ⟨oneTile.table,_,m,he.trans hx.symm,e,.inl rfl⟩
  · obtain ⟨f,m,hx⟩ := hr.rooted_cycle hl hm h hx
    refine ⟨_,_,m,hx,?_,?_⟩
    · simp only [cycleTile,List.length_map,List.length_range,max_eq_right hm]
    · have := Nat.odd_iff.mp hr.holes_odd
      rcases (show H.holes = 3 ∨ H.holes = 5 by omega) with e|e
      · exact .inr (.inl (by rw [e]))
      · exact .inr (.inr (by rw [e]))
  · have := he.1
    omega

end Chroma.Short.Graft
end

/- GroveLedger -/
section
namespace Chroma.Short.Graft

private def Passed (b : ℕ) (w : List Graft) := ∀ a ∈ w, ∃ z, a.check b z = true

variable {b : ℕ} {w : List Graft}

private theorem passed (h : ∃ z, audit b w z = true) : Passed b w :=
  fun _ ha => audit_sound h.choose_spec ha

private theorem cut (m : ℕ) (ht : Passed b (w.take m)) (hd : Passed b (w.drop m)) :
    Passed b w := by
  intro a ha
  rw [← List.take_append_drop m w,List.mem_append] at ha
  exact ha.elim (ht a) (hd a)

theorem completed (hl : 4 ≤ b) (hu : b ≤ 10) : ∀ a ∈ work b, ∃ z, a.check b z = true := by
  change Passed b (work b)
  interval_cases b
  · exact passed stage4
  · exact passed stage5
  · exact passed stage6
  · exact passed stage7
  · exact passed stage8
  · exact cut 325 (passed stage9_0) (passed stage9_325)
  · refine cut 360 (passed stage10_0) (cut 360 (passed stage10_360) ?_)
    rw [List.drop_drop]
    refine cut 360 (passed stage10_720) ?_
    rw [List.drop_drop]
    exact passed stage10_1080

end Chroma.Short.Graft
end

/- GroveClass -/
section
namespace Chroma.Short.Graft
open Finset OS Chroma.Frame

variable {V : Type} [DecidableEq V] {H : Frame V} {X : Finset V}
  {x y : V} {no4 : Bool}

private theorem branch (h : H.Bridge X x y) (hl : H.Linked 1) (hb : ¬ H.Filled)
    (hn : ¬ H.Appears House.tt) (hu : H.holes ≤ 10)
    (he : (H.restrict X).holes + (H.restrict (H.verts \ X)).holes = H.holes + 2)
    (hk : 4 ≤ H.holes) (hz : 2 * (H.restrict (H.verts \ X)).holes ≤ H.holes + 2)
    (l : ∃ s ∈ forests (decide (H.holes = 10)) (H.restrict X).holes, (H.restrict X).Has s)
    (r : ∃ (t : Table) (g : ℕ → V), (H.restrict (H.verts \ X)).Models t g ∧ g 0 = y ∧
      (H.restrict (H.verts \ X)).holes = max 3 t.length ∧
      (t = oneTile.table ∨ t = (cycleTile 3).table ∨ t = (cycleTile 5).table)) :
    ∃ t ∈ out H.holes, H.Has t := by
  obtain ⟨s,hs,f,hf⟩ := l
  obtain ⟨t,g,hg,rfl,hh,ht⟩ := r
  have hw : WellFormed t ∧ 0 < t.length := by
    rcases ht with rfl|rfl|rfl <;> unfold WellFormed <;> decide +kernel
  obtain ⟨i,hi,ha⟩ := realize h hf hg (forest_wf (by omega) hs) hw.1 hw.2
  have hp : mk s i t ∈ grow H.holes t := by
    unfold grow
    rw [show H.holes + 2 - max 3 t.length = (H.restrict X).holes by omega]
    exact List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨i,hi,rfl⟩⟩
  have hwk : mk s i t ∈ work H.holes := by
    rw [work,List.mem_append,List.mem_append]
    rcases ht with rfl|rfl|rfl
    · exact .inl (.inl hp)
    · exact .inl (.inr hp)
    · change (H.restrict (H.verts \ X)).holes = 5 at hh
      right
      rwa [ite_eq_left (show 8 ≤ H.holes by omega)]
  obtain ⟨_,hc⟩ := completed hk hu _ hwk
  exact ha.pass hl hn hb hu hc

theorem classify (p : H.Shade) (hl : H.Linked 1) (hb : ¬ H.Filled)
    (ht : H.BlocksThin) (hn : ¬ H.Appears House.tt)
    (hu : H.holes ≤ (if no4 then 10 else 9)) (hf : no4 = true → ¬ H.HasCircuit 4) :
    ∃ s ∈ forests no4 H.holes, H.Has s := by
  induction n : H.holes using Nat.strong_induction_on generalizing H no4 with
  | ind n ih =>
    subst n
    by_cases ha : H.Linked 2
    · have hv : H.verts.Nonempty := by
        by_contra h
        exact hb ⟨fun _ => 0,fun _ _ e => (h ⟨_,H.src e⟩).elim,fun _ e => (h ⟨_,e⟩).elim⟩
      have hb' := ht H.verts (ha.whole_block hv)
      rw [H.restrict_self] at hb'
      exact hb'.seed ha (p.holes hv) hu hf
    obtain ⟨X,x,y,h,hs,hz⟩ := peel hl p.p3 ha
    have he := H.boundary_compl h.sub
    rw [h.cross_eq_one,← H.holes_restrict h.sub,← H.holes_restrict h.swap.sub] at he
    have hm := (p.restrict h.sub).holes h.left_nonempty
    have hk := (p.restrict h.swap.sub).holes h.swap.left_nonempty
    have h10 : H.holes ≤ 10 := by split at hu <;> omega
    have hd : H.holes = 10 → no4 = true := by
      cases no4 <;> simp at hu ⊢
      omega
    have hf' : H.holes = 10 → ¬ H.HasCircuit 4 := fun e => hf (hd e)
    have hr := leaf (ht _ hs) hs.2.2.1 hk (by omega)
      (fun e u => hf' (by omega) u.lift_restrict) h.swap.src_mem
    have ht' : (H.restrict X).BlocksThin := by
      intro T he'
      rw [H.restrict_restrict (he'.2.1.trans inter_subset_right)]
      exact ht _ (h.block_of_left he')
    have ml := ih _ (show (H.restrict X).holes < H.holes by omega)
      (H := H.restrict X) (no4 := decide (H.holes = 10))
      (p.restrict h.sub) (h.left_linked hl) (h.not_filled hl p.live hb) ht'
      (fun e => hn e.lift_restrict) (by split <;> omega)
      (fun e u => hf' (of_decide_eq_true e) u.lift_restrict) rfl
    obtain ⟨t,hs,has⟩ := branch h hl hb hn h10 (by omega) (by omega) hz ml hr
    refine ⟨t,?_,has⟩
    unfold out at hs
    by_cases e : H.holes = 10
    · rwa [hd e,← show decide (H.holes = 10) = true by simp [e]]
    rw [decide_eq_false e] at hs
    cases no4 with
    | false => exact hs
    | true => exact long_of_short (by omega) hs has (hf rfl)

end Chroma.Short.Graft

namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}

theorem Level.forests (h : G.Level) (hs : S ⊂ G.verts)
    (hl : (G.restrict S).Linked 1) (hb : ¬ (G.restrict S).Filled)
    (ht : (G.restrict S).BlocksThin) {no4 : Bool}
    (hu : (G.restrict S).holes ≤ (if no4 then 10 else 9))
    (hf : no4 = true → ¬ G.HasCircuit 4) :
    ∃ t ∈ Short.forests no4 (G.restrict S).holes, (G.restrict S).Has t :=
  Short.Graft.classify (h.shade hs) hl hb ht (fun e => h.noDoubleTriangle e.lift_restrict)
    hu (fun e u => hf e u.lift_restrict)

theorem High.forests (h : G.High) (hs : S ⊂ G.verts)
    (hl : (G.restrict S).Linked 1) (hb : ¬ (G.restrict S).Filled) {no4 : Bool}
    (hu : (G.restrict S).holes ≤ (if no4 then 10 else 9))
    (hf : no4 = true → ¬ G.HasCircuit 4) :
    ∃ t ∈ Short.forests no4 (G.restrict S).holes, (G.restrict S).Has t :=
  h.toLevel.forests hs hl hb (h.blocksThin hs hl hb) hu hf

end Chroma.Frame
end

/- EarlyFrontier -/
section
namespace Chroma.Frame
open Finset Short
variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V} {s : Table}

theorem Cubic.size_parity (hc : G.Cubic) : G.verts.card % 2 = 0 := by
  rw [← hc.cross_parity (Subset.refl _)]
  have hz : G.cross G.verts = 0 :=
    sum_eq_zero fun x _ => by rw [sdiff_eq_empty_iff_subset.mpr (fun _ e => G.sub e), card_empty]
  rw [hz]

theorem compl_strict (hs : S ⊆ G.verts) (hp : 0 < S.card) : G.verts \ S ⊂ G.verts := by
  have := card_sdiff_add_card_eq_card hs
  exact ⟨sdiff_subset, fun e => by have := card_le_card e; omega⟩

theorem Level.fold_data (h : G.Level) (hs : S ⊆ G.verts) (hm : (G.restrict S).Has early1) :
    S.card = 9 ∧ (G.restrict (G.verts \ S)).holes = 7 ∧
      (G.restrict (G.verts \ S)).Linked 1 ∧ ¬ (G.restrict (G.verts \ S)).Filled := by
  have he : early1 ∈ early := .head _
  obtain ⟨hn,hg,hl,_⟩ := h.early_geometry he hs hm
  exact ⟨hn,hg,hl,h.standard_obstructed early1 (.head _) S hs hm⟩

theorem Level.fold_large (h : G.Level) (hn : 22 ≤ G.verts.card)
    (hs : S ⊆ G.verts) (hm : (G.restrict S).Has early1) :
    G.Appears specD3 ∧ ∀ x ∈ G.verts \ S, 2 ≤ ((G.restrict (G.verts \ S)).nb x).card := by
  obtain ⟨ha,hg,hl,hb⟩ := h.fold_data hs hm
  have := card_sdiff_add_card_eq_card hs
  exact h.seven_large sdiff_subset hl hb hg (by omega)

theorem Level.fold_limit (h : G.Level) (hn : ¬ G.High) :
    G.verts.card = 20 ∧ ∃ S ⊆ G.verts, (G.restrict S).Has early1 ∧
      ∃ t ∈ Short.forests false 7, (G.restrict (G.verts \ S)).Has t := by
  obtain ⟨hsz,S,hs,hm⟩ := h.early_of_not_high hn
  have he : G.verts.card = 20 := by
    by_contra he
    have := h.cubic.size_parity
    have hd : 22 ≤ G.verts.card := by omega
    obtain ⟨T,ht,hm',x,hx,hh⟩ := h.early_of_d3 (h.fold_large hd hs hm).1
    have := (h.fold_large hd ht hm').2 x hx
    omega
  obtain ⟨ha,hg,hl,hb⟩ := h.fold_data hs hm
  have := card_sdiff_add_card_eq_card hs
  have ht := h.seven_eleven sdiff_subset hl hb hg (by omega)
  refine ⟨he,S,hs,hm,?_⟩
  have hr := h.forests (no4 := false) (compl_strict hs (by omega)) hl hb ht
    (by rw [hg]; decide) (fun e => by contradiction)
  rwa [hg] at hr

theorem High.early_obstructed (h : G.High) (he : s ∈ early) : G.Obstructed s := by
  have hh : s ∈ standard ∨ s = early11 ∨ s = early12 := by
    unfold standard
    rw [List.mem_append]
    rcases List.mem_append.mp (show s ∈ early.take 10 ++ [early11,early12] from he) with e | e
    · exact .inl (.inl e)
    · exact .inr (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using e)
  rcases hh with hu | rfl | rfl
  · exact h.standard_obstructed _ hu
  · exact h.early11_obstructed
  · exact h.early12_obstructed

theorem High.early_limit (h : G.High) (he : s ∈ early) (hs : S ⊆ G.verts)
    (hm : (G.restrict S).Has s) :
    G.verts.card ≤ 20 ∧ ∃ t ∈ Short.forests false (OS.slots s).length,
      (G.restrict (G.verts \ S)).Has t := by
  obtain ⟨_,hg,hl,hk⟩ := h.early_geometry he hs hm
  have hb := h.early_obstructed he S hs hm
  have hp := compl_strict hs (by omega)
  have ht := h.blocksThin hp hl hb
  have := h.thin_small sdiff_subset hl ht (by omega)
  have := card_sdiff_add_card_eq_card hs
  refine ⟨by omega,?_⟩
  have hr := h.forests (no4 := false) hp hl hb (by change _ ≤ 9; omega)
    (fun e => by contradiction)
  rwa [hg] at hr

end Chroma.Frame
end

/- LongObstruction -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G H : Frame V} {S T U E F B : Finset V}
    {L k : ℕ} {v w : ℕ → V}

def CoveredRing (H : Frame V) (T : Finset V) (k d : ℕ) : Prop :=
  ∃ (q : ℕ) (v w : ℕ → V), Odd q ∧ q < k+d ∧ H.Circuit q v ∧
    T = (range q).image v ∧ H.Pane (q-d) v w

def Terminal (H : Frame V) (k : ℕ) : Prop :=
  H.verts.card = 1 ∨ H.MarkWindow k ∨ (∃ T, H.CoveredRing T k 0) ∨
    ∃ T U, H.CoveredRing T k 1 ∧ H.CoveredRing U k 1 ∧ Disjoint T U

omit [DecidableEq V] in
theorem Pane.trim {m : ℕ} (p : H.Pane m v w) (hk : k ≤ m) : H.Pane k v w :=
  ⟨fun _ hi => p.mem _ (hi.trans_le hk),
    p.inj.mono (show ↑(range k) ⊆ (↑(range m) : Set ℕ) from range_mono hk),
    fun _ hi => p.edge _ (hi.trans_le hk),fun _ hi => p.contact _ (hi.trans_le hk)⟩

theorem EndBlock.exposes (d : H.EndBlock T E) (p : H.Shade) (hl : H.Linked 1)
    (hb : ¬ H.Filled) (ht : H.BlocksThin) (hf : H.NoEvenBelow L) (hk : k ≤ L - 2)
    (hn : ¬ H.MarkWindow k) {m : ℕ} (hm : E.card ≤ m) :
    H.CoveredRing T k m := by
  by_cases h : (H.restrict T).OddRing
  · obtain ⟨q,v,w,ho,hc,he,hp⟩ := d.ring_end h
    have hlt : q < k + m := by
      by_contra! hw
      exact hn ⟨v,w,hp.trim (by omega)⟩
    exact ⟨q,v,w,ho,hlt,hc,he,hp.trim (by omega)⟩
  rcases ht _ d.block with ho | hr | ⟨_,R,hR⟩
  · rw [H.restrict_verts d.block.2.1] at ho
    have := d.big
    omega
  · exact (h hr).elim
  obtain ⟨v,c⟩ := d.theta_window p hl hb h R hR hf
  exact (hn ⟨v,v,c.trim hk⟩).elim

theorem Shade.terminal (p : H.Shade) (hl : H.Linked 1) (hb : ¬ H.Filled)
    (ht : H.BlocksThin) (hf : H.NoEvenBelow L) (hk : k ≤ L - 2) : H.Terminal k := by
  by_cases hn : H.MarkWindow k
  · exact .inr (.inl hn)
  rcases p.ends hl hb with h|⟨T,d⟩|⟨T,E,U,F,d,e,hd⟩
  · exact .inl h
  · exact .inr (.inr (.inl ⟨T,d.exposes p hl hb ht hf hk hn (by simp)⟩))
  exact .inr (.inr (.inr ⟨T,U,d.exposes p hl hb ht hf hk hn d.small,
    e.exposes p hl hb ht hf hk hn e.small,hd⟩))

structure EndShore (G : Frame V) (S B : Finset V) (k : ℕ) : Prop where
  sub : B ⊆ G.verts \ S
  nonempty : B.Nonempty
  linked : (G.restrict B).Linked 1
  bad : ¬ (G.restrict B).Filled
  outside : ∀ x ∈ B, ∀ y ∈ G.nb x, y ∉ B → y ∈ S
  shape : (G.restrict B).Terminal k

theorem High.end_shore (h : G.High) (hs : S ⊆ G.verts) (hp : 0 < S.card)
    (hb : ¬ (G.restrict (G.verts \ S)).Filled) (hf : G.NoEvenBelow L) (hk : k ≤ L - 2) :
    ∃ B, G.EndShore S B k := by
  obtain ⟨B,ht,he,hz,hl,hx,_⟩ := h.linked.min_bad sdiff_subset hb
  have hom : B ⊂ G.verts := ⟨ht.trans sdiff_subset,fun e => (compl_strict hs hp).2 (e.trans ht)⟩
  have hn : (G.restrict B).NoEvenBelow L := fun n h₁ h₂ hc => hf n h₁ h₂ hc.lift_restrict
  refine ⟨B,ht,he,hl,hx,?_,(h.shade hom).terminal hl hx (h.blocksThin hom hl hx) hn hk⟩
  intro x xb y xy yn
  by_contra no
  exact yn (cross_zero_iff_closed.mp hz x xb (G.restrict_mem.mpr
    ⟨ht xb,xy,mem_sdiff.mpr ⟨G.sub xy,no⟩⟩))

theorem LongStage.lamp_end (h : G.LongStage) (p : G.LampPatch S T)
    (hl : (G.restrict S).Linked 1) (he : (G.restrict S).ContainsEven)
    (hf : G.NoEvenBelow L) (hk : k ≤ L - 2) : ∃ B, G.EndShore S B k := by
  obtain ⟨n,_,v,hv⟩ := id he
  have h0 := hv.size
  have e := hv.edge 0 (by omega)
  have hn := card_pos.mpr (show S.Nonempty from ⟨_,(G.restrict_mem.mp e).1⟩)
  apply h.end_shore p.sub hn _ hf hk
  intro hb
  have ha := p.lamp.lights hl (fun h6 => h.six_free h6.lift_restrict) he
  exact h.least.bad (p.draw h.cubic ha hb).paint

end Chroma.Frame
end

/- SplitForest -/
section
namespace Chroma.Frame.SplitBad
open Finset Short

variable {V : Type} [DecidableEq V] {G : Frame V} {S B : Finset V} {s : Table}

theorem forests (p : G.SplitBad S B s) (h : G.High) (hf : s = start6 → ¬ G.HasCircuit 4) :
    ∃ t ∈ Short.forests (s == start6) (G.cross B), (G.restrict B).Has t := by
  have hh : (G.restrict B).holes = G.cross B :=
    (G.holes_restrict p.ssub.1).trans (h.cubic.boundary p.ssub.1)
  rw [← hh]
  apply h.forests p.ssub p.linked p.bad
  · have hu := p.upper
    rw [hh]
    split at hu <;> split <;> omega
  exact fun e => hf (beq_iff_eq.mp e)

end Chroma.Frame.SplitBad
end

/- SplitDouble -/
section
/-! Capacities at the receiving vertices of a small bad component. -/
namespace Chroma.Frame
open Finset Short
variable {V : Type} [DecidableEq V] {G : Frame V} {S B : Finset V} {s : Table} {x y : V}

theorem High.bad_span (h : G.High) (hs : B ⊂ G.verts) (hl : (G.restrict B).Linked 1)
    (hb : ¬ (G.restrict B).Filled) (hu : G.cross B ≤ 7) :
    (G.cross B = 3 ∧ (B.card = 1 ∨ B.card = 3)) ∨
    (G.cross B = 4 ∧ B.card = 4) ∨
    (G.cross B = 5 ∧ (B.card = 5 ∨ B.card = 7)) ∨
    (G.cross B = 6 ∧ (B.card = 6 ∨ B.card = 8 ∨ B.card = 10)) ∨
    (G.cross B = 7 ∧ (B.card = 7 ∨ B.card = 9 ∨ B.card = 11)) := by
  have eh := (G.holes_restrict hs.1).trans (h.cubic.boundary hs.1)
  obtain ⟨t,ht,hm⟩ := h.forests (no4 := false) hs hl hb
    (by rw [eh]; change G.cross B ≤ 9; omega) (by simp)
  have small : ∀ k < 8, ∀ t ∈ Short.forests false k,
      (k = 3 ∧ (t.length = 1 ∨ t.length = 3)) ∨ (k = 4 ∧ t.length = 4) ∨
      (k = 5 ∧ (t.length = 5 ∨ t.length = 7)) ∨
      (k = 6 ∧ (t.length = 6 ∨ t.length = 8 ∨ t.length = 10)) ∨
      (k = 7 ∧ (t.length = 7 ∨ t.length = 9 ∨ t.length = 11)) := by
    decide +kernel
  have hc := hm.verts_card
  rw [G.restrict_verts hs.1] at hc
  rw [hc,← eh]
  exact small _ (by omega) t ht

/-- A double attachment lowers the boundary. For a singleton or triangle
this violates edge connectivity, for four or five marks a small cut bound. -/
theorem High.bad_double (h : G.High) (hs : B ⊂ G.verts) (hl : (G.restrict B).Linked 1)
    (hb : ¬ (G.restrict B).Filled) (hu : G.cross B ≤ 6)
    (hx : x ∉ B) (hd : 2 ≤ (G.nb x ∩ B).card) :
    G.cross B = 6 ∧ (G.nb x ∩ B).card = 2 := by
  have span := h.bad_span hs hl hb (by omega)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (G.nb x ∩ B).card by omega)
  have hg := G.src (mem_inter.mp hv).1
  have hi := insert_subset hg hs.1
  have he := G.cross_insert_balance hs.1 hg hx
  have hc := card_insert_of_notMem hx
  have hw := card_sdiff_add_card_eq_card hi
  have hn := h.size
  have hx3 := G.bound x
  have ha := h.linked _ ⟨hi,fun e => by have := card_le_card e; omega⟩ (insert_nonempty x B)
  have ht := h.three _ hi
  have hf := h.tight _ hi
  omega

theorem High.bad_double_unique (h : G.High) (hs : B ⊂ G.verts) (hl : (G.restrict B).Linked 1)
    (hb : ¬ (G.restrict B).Filled) (hu : G.cross B ≤ 6)
    (hx : x ∉ B) (hd : 2 ≤ (G.nb x ∩ B).card)
    (hy : y ∉ B) (he : 2 ≤ (G.nb y ∩ B).card) : x = y := by
  obtain ⟨h6,_⟩ := h.bad_double hs hl hb hu hx hd
  have span := h.bad_span hs hl hb (by omega)
  have mem {v : V} (ht : 2 ≤ (G.nb v ∩ B).card) : v ∈ G.verts := by
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (G.nb v ∩ B).card by omega)
    exact G.src (mem_inter.mp hw).1
  by_contra hne
  have hy' : y ∉ insert x B := fun e => (mem_insert.mp e).elim (Ne.symm hne) hy
  have hdx := G.cross_insert_balance hs.1 (mem hd) hx
  have hdy := G.cross_insert_balance (insert_subset (mem hd) hs.1) (mem he) hy'
  have hyy : 2 ≤ (G.nb y ∩ insert x B).card :=
    he.trans (card_le_card (inter_subset_inter (Subset.refl _) (subset_insert _ _)))
  have ht := insert_subset (mem he) (insert_subset (mem hd) hs.1)
  have hcx := card_insert_of_notMem hx
  have hcy := card_insert_of_notMem hy'
  have hbnd := G.bound x
  have hbnd' := G.bound y
  exact (h.tight _ ht (by omega) (by omega)).not_gt (by omega)

namespace SplitBad
variable (p : G.SplitBad S B s)
include p

theorem count (hs : S ⊆ G.verts) :
    G.cross B = ∑ x ∈ S, (G.nb x ∩ B).card :=
  G.cross_at_receivers p.ssub.1 (fun _ hx =>
    mem_sdiff.mpr ⟨hs hx,fun e => (mem_sdiff.mp (p.sub.1 e)).2 hx⟩) (fun _ _ => p.exit)

theorem double (h : G.High) (hx : x ∈ S) (hd : 2 ≤ (G.nb x ∩ B).card) :
    s = start6 ∧ G.cross B = 6 ∧ (G.nb x ∩ B).card = 2 := by
  have ht := p.upper
  have he := h.bad_double p.ssub p.linked p.bad (by split at ht <;> omega)
    (fun e => (mem_sdiff.mp (p.sub.1 e)).2 hx) hd
  refine ⟨?_,he⟩
  split at ht
  next h6 => exact beq_iff_eq.mp h6
  omega

theorem double_unique (h : G.High) (hx : x ∈ S) (hd : 2 ≤ (G.nb x ∩ B).card)
    (hy : y ∈ S) (he : 2 ≤ (G.nb y ∩ B).card) : x = y :=
  h.bad_double_unique p.ssub p.linked p.bad (p.double h hx hd).2.1.le
    (fun e => (mem_sdiff.mp (p.sub.1 e)).2 hx) hd
    (fun e => (mem_sdiff.mp (p.sub.1 e)).2 hy) he

end SplitBad
end Chroma.Frame
end

/- SplitMulti -/
section
/-! When the minimum number of marks is at least four, the remaining
vertices form one component. A second bad component has only three
possible ordered pairs of boundary sizes. -/
namespace Chroma.Frame.SplitBad
open Finset Short
variable {V : Type} [DecidableEq V] {G : Frame V} {S B : Finset V} {s : Table}
    (p : G.SplitBad S B s)

include p

theorem rest_ssub : (G.verts \ S) \ B ⊂ G.verts := by
  obtain ⟨x,hx⟩ := p.nonempty
  exact ⟨sdiff_subset.trans sdiff_subset,fun e => (mem_sdiff.mp (e (p.ssub.1 hx))).2 hx⟩

theorem rest_exit {x y : V} (hx : x ∈ (G.verts \ S) \ B)
    (hy : y ∈ G.nb x) (hn : y ∉ (G.verts \ S) \ B) : y ∈ S := by
  by_contra he
  exact hn (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨G.sub hy,he⟩,fun h =>
    (mem_sdiff.mp (mem_sdiff.mp hx).1).2 (p.exit h (G.symm hy) (mem_sdiff.mp hx).2)⟩)

theorem rest_linked (h : G.High) (h4 : 4 ≤ G.cross B) :
    (G.restrict ((G.verts \ S) \ B)).Linked 1 := by
  let U := G.verts \ S
  let Z := U \ B
  have hz : Z ⊆ G.verts := p.rest_ssub.1
  have hu : G.cross Z ≤ 6 := by
    have he := p.sum
    have hh := (primary_size s p.primary).2.2
    unfold Z U
    omega
  have hb : 4 ≤ B.card := by
    have hw := p.upper
    have := h.bad_span p.ssub p.linked p.bad (by split at hw <;> omega)
    omega
  intro T ht hne
  change T ⊂ (G.restrict Z).verts at ht
  rw [G.restrict_verts hz] at ht
  change 1 ≤ (G.restrict Z).cross T
  by_contra! he
  have h0 : (G.restrict Z).cross T = 0 := by omega
  have hleft := h.linked T ⟨ht.1.trans hz,fun e => ht.2 (hz.trans e)⟩ hne
  have hright := h.linked (Z \ T) ⟨sdiff_subset.trans hz,fun e => by
    obtain ⟨x,hx⟩ := hne
    exact (mem_sdiff.mp (e (hz (ht.1 hx)))).2 hx⟩ (sdiff_nonempty.mpr ht.2)
  have hs := G.cross_partition hz ht.1
  have hsub : B ⊆ G.verts \ T := fun _ hx =>
    mem_sdiff.mpr ⟨p.ssub.1 hx,fun e => (mem_sdiff.mp (ht.1 e)).2 hx⟩
  have hclosed := closed_trans (closed_sdiff sdiff_subset p.sub.1 p.closed) ht.1 h0
  exact h.toLevel.bad_three (ht.1.trans hz) (hb.trans (card_le_card hsub)) (by omega)
    (p.minimal _ (ht.1.trans sdiff_subset) hclosed (by omega))

theorem pair_cases (h4 : 4 ≤ G.cross B) (hb : ¬ (G.restrict ((G.verts \ S) \ B)).Filled) :
    ((s = start4 ∨ s = start41) ∧ G.cross B = 4 ∧ G.cross ((G.verts \ S) \ B) = 5) ∨
    (s = start6 ∧ ((G.cross B = 4 ∧ G.cross ((G.verts \ S) \ B) = 6) ∨
      (G.cross B = 5 ∧ G.cross ((G.verts \ S) \ B) = 5))) := by
  have hl : G.cross B ≤ G.cross ((G.verts \ S) \ B) :=
    le_of_not_gt fun e => hb (p.good e)
  have he := p.sum
  rcases (primary_size s p.primary).2.2 with h|h|h
  · exact .inl ⟨.inl h.1,by omega,by omega⟩
  · exact .inl ⟨.inr h.1,by omega,by omega⟩
  exact .inr ⟨h.1,by omega⟩

theorem rest_forests (h : G.High) (h4 : 4 ≤ G.cross B)
    (hb : ¬ (G.restrict ((G.verts \ S) \ B)).Filled) (hf : s = start6 → ¬ G.HasCircuit 4) :
    ∃ t ∈ Short.forests (s == start6) (G.cross ((G.verts \ S) \ B)),
      (G.restrict ((G.verts \ S) \ B)).Has t := by
  have hz := p.rest_ssub
  have he := (G.holes_restrict hz.1).trans (h.cubic.boundary hz.1)
  rw [← he]
  apply h.forests hz (p.rest_linked h h4) hb
  · have hu := p.sum
    have hx := (primary_size s p.primary).2.2
    split <;> omega
  exact fun e => hf (beq_iff_eq.mp e)

end Chroma.Frame.SplitBad
end

/- SplitPlug -/
section
namespace Chroma
open Finset

namespace Short
open OS

/-- The B part of the wiring, in the natural order of the slots of B.
A label in R may have neighbours in B and in the rest of the exterior. -/
structure Cable {V : Type} (G : Frame V) (R W : Table) (f g : ℕ → V)
    (p : List ℕ) : Prop where
  len : p.length = (slots W).length
  left : Facing G R W f g p (slots W)
  right : Facing G W R g f (slots W) p
  sort : ∀ i j, i < j → j < p.length →
    (slots W).getD i 0 = (slots W).getD j 0 → p.getD i 0 < p.getD j 0

def Emits (R : Table) (y : ℕ) (c : ℕ → Hue) : Prop :=
  ∀ i < R.length, (typed R i).card ≠ 3 → c i = if i = y then 0 else topHue

/-- The only colours needed from the rest are its hues at y and its sums elsewhere. -/
def Reply (R W : Table) (p : List ℕ) (y : ℕ) (z : Finset Hue) (r : ℕ → ℕ) : Prop :=
  ∃ c w : ℕ → Hue, Emits R y c ∧
    Meets W w (gateHues (slots W) p c) (gateSum (slots W) p c) ∧
    LegalOn R c ∧ ∀ i < R.length, (typed R i).card ≠ 3 →
      c i ∉ gateHues p (slots W) w i ∧
      (if i = y then (((typed R i).image c ∪ gateHues p (slots W) w i) ∪ z).card = 2
      else (innerSum R c i + gateSum p (slots W) w i + r i) % 3 ≠ 0)

end Short

namespace Frame
open Short
variable {V : Type} [DecidableEq V]

def Supplies (G : Frame V) (Z : Finset V) (f : ℕ → V) (R : Table)
    (y : ℕ) (z : Finset Hue) (r : ℕ → ℕ) : Prop :=
  ∃ d : V → Hue,
    (∀ a : V → Hue, Emits R y (a ∘ f) → G.OnPiece Z d a) ∧
    (G.nb (f y) ∩ Z).image d = z ∧
    ∀ i < R.length, (typed R i).card ≠ 3 →
      (if i = y then 0 else topHue) ∉ (G.nb (f i) ∩ Z).image d ∧
      (∑ u ∈ G.nb (f i) ∩ Z, (d u).val) % 3 = r i % 3

end Frame
end Chroma
end

/- R4FastCore -/
section
namespace Chroma.Short.R4
open Finset OS PortAtlas Early

/- Four trits record the sums at the exits other than the opening.
The incoming hues at the opening are kept separately. -/
def blend : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, a, b => (a+b) % 3 + 3*blend n (a/3) (b/3)

theorem blend_project (f g : ℕ → ℕ) (P : List ℕ) :
    blend P.length (project f P) (project g P) = project (fun i => f i + g i) P := by
  induction P with
  | nil => rfl
  | cons i P ih =>
    rw [List.length_cons,project,project,project,blend,
      show (f i % 3 + 3 * project f P)/3 = project f P by omega,
      show (g i % 3 + 3 * project g P)/3 = project g P by omega,ih]
    omega

def raised (y : ℕ) (r : ℕ → ℕ) (i : ℕ) := if i = y then 0 else (r i + 1) % 3

theorem blend_raised {P : List ℕ} {y : ℕ} (hy : y ∉ P) (r : ℕ → ℕ) :
    blend P.length (project r P) (project (fun _ => 1) P) = project (raised y r) P := by
  rw [blend_project]
  induction P with
  | nil => rfl
  | cons i P ih =>
    simp only [List.mem_cons,not_or] at hy
    rw [project,project,ih hy.2,raised,ite_eq_right (Ne.symm hy.1),Nat.mod_mod]

variable {R W : Table} {y w : ℕ} {p P L : List ℕ} {B : List (List ℕ)} {A : Sheet}
  {z : Finset Hue} {r : ℕ → ℕ} {more : Bool}

/-- Evaluate the index once, letting the kernel share equal rooted tables. -/
def atCode (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | n+1 => f (n+1)

theorem atCode_eq (f : ℕ → Bool) (n : ℕ) : atCode f n = f n := by cases n <;> rfl

def testAt (W : Table) (p q : List ℕ) (z : Finset Hue) (P : List ℕ)
    (A : Sheet) (x w : ℕ) : Bool :=
  atCode (fun m => atCode (fun d => m.testBit (blend P.length d x))
    (project (gateSum p (slots W) (pickHue w)) P))
    (lookup (Early.incoming W q w ∪ z) A.rows)

def check (R W : Table) (p : List ℕ) (y : ℕ) (z : Finset Hue) (P : List ℕ)
    (A : Sheet) (B : List (List ℕ)) (L : List ℕ) (more : Bool) : Bool :=
  atCode (fun k =>
    let q := [k]
    let ws := B.getD k []
    decide (p.length = (slots W).length ∧ p ⊆ slots R ∧ q.toFinset = gateSet p y) &&
    ws.all (checkRight W q) &&
    L.all fun x =>
      ws.any (testAt W p q z P A x) ||
      (more && ws.any (testAt W p q z P A (blend P.length x (project (fun _ => 1) P)))))
    (p.idxOf y)

private theorem paint (h : Front R y P A) {q : List ℕ}
    (hl : p.length = (slots W).length) (hp : p ⊆ slots R)
    (hq : q.toFinset = gateSet p y) (hw : checkRight W q w = true)
    (ha : testAt W p q z P A (project r P) w = true) :
    Reply R W p y z r := by
  rw [testAt,atCode_eq,atCode_eq,blend_project,Early.incoming,hq] at ha
  obtain ⟨c,hc,h0,_,he,ht⟩ := h.color _ _ ha
  have emits : Emits R y c := by
    intro i hi hd
    split
    · subst i; exact h0
    exact (ht i ((h.layout.2.2.2.2.2.1 i (mem_range.mpr hi) hd).resolve_left
      (by assumption))).1
  rw [checkRight,Bool.and_eq_true,everyIndex_iff] at hw
  have fit : Meets W (pickHue w) (gateHues (slots W) p c) (gateSum (slots W) p c) := by
    refine ⟨(word_ok hw.1).1,fun i hi hd => ?_⟩
    have hm := of_decide_eq_true (hw.2 i hi) hd
    have e : marksAt W q i = gateHues (slots W) p c i := by
      refine image_congr fun k hk => ?_
      have hk' : k < p.length := hl.symm ▸ (mem_gateSet.mp hk).1
      have hv := hp (gate_getD_mem hk')
      have hc' := List.count_pos_iff.mpr hv
      rw [slot_count (slot_lt hv)] at hc'
      have eqv : k ∈ q ↔ p.getD k 0 = y := by
        rw [← List.mem_toFinset,hq,mem_gateSet,and_iff_right hk']
      simp only [emits _ (slot_lt hv) (by omega),eqv]
    rw [e] at hm
    exact ⟨hm.1,.inl hm.2⟩
  refine ⟨c,_,emits,fit,hc,fun i hi hd => ⟨?_,?_⟩⟩
  · intro hn
    obtain ⟨k,hk,hk'⟩ := mem_image.mp hn
    obtain ⟨hkp,hki⟩ := mem_gateSet.mp hk
    have hg : k ∈ gateSet (slots W) ((slots W).getD k 0) :=
      mem_gateSet.mpr ⟨hl ▸ hkp,rfl⟩
    have hv := slot_lt (gate_getD_mem (hl ▸ hkp : k < (slots W).length))
    have hb : (typed W ((slots W).getD k 0)).card ≠ 3 := by
      have hs := card_pos.mpr ⟨k,hg⟩
      rw [gateSet_card,slot_count hv] at hs
      omega
    exact (fit.2 _ hv hb).1 (mem_image.mpr ⟨k,hg,by rw [hki,hk']⟩)
  split
  · subst i; rwa [union_assoc]
  rw [Nat.add_assoc]
  exact (ht i ((h.layout.2.2.2.2.2.1 i (mem_range.mpr hi) hd).resolve_left
    (by assumption))).2

theorem sound (h : Front R y P A) (hc : check R W p y z P A B L more = true)
    (hx : project r P ∈ L) :
    Reply R W p y z r ∨ more = true ∧ Reply R W p y z (raised y r) := by
  simp only [check,atCode_eq,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hl,hp,hq⟩,hw⟩,hx'⟩ := hc
  have ha := List.all_eq_true.mp hx' _ hx
  rw [Bool.or_eq_true,Bool.and_eq_true,blend_raised h.layout.2.2.2.1] at ha
  rcases ha with ht|⟨hm,ht⟩ <;> obtain ⟨w,hmem,hw'⟩ := List.any_eq_true.mp ht
  · exact .inl (paint h hl hp hq (List.all_eq_true.mp hw w hmem) hw')
  exact .inr ⟨hm,paint h hl hp hq (List.all_eq_true.mp hw w hmem) hw'⟩

end Chroma.Short.R4
end

/- R4FastCharts -/
section
namespace Chroma.Short.R4
open Early Forest

def exits : List ℕ := [0,4,6,7,8]

def rest (y : ℕ) := exits.erase y

def chart : ℕ → Sheet
  | 0 => ⟨1,4,[0,0,1,1,2,2,3,3],
   [([1],0xef003bc01eff7bbfdfef),
    ([2],0xff003fc00ef77bfddeff),
    ([3],0x1b0006c0145a286e8b5f)]⟩
  | 4 => ⟨2,4,[0,1,1,2,2,3,3],
   [([1],0x36000d800f77b8d9eef7),
    ([1,2],0x1bf006fc01f7fbeffefff),
    ([1,3],0x1af006bc0186c36bf0daf),
    ([3],0x1bf006fc01f7fbeffefff)]⟩
  | 6 => ⟨2,4,[0,1,1,2,2,3,3],
   [([1],0x36000d800f77b8d9eef7),
    ([1,2],0x1bf006fc01f7fbeffefff),
    ([1,3],0x1af006bc0186c36bf0daf),
    ([3],0x1bf006fc01f7fbeffefff)]⟩
  | 7 => ⟨2,4,[0,1,1,2,2,3,3],
   [([1],0x36d7efc0000000db5fbf),
    ([1,2],0x36d7efdef86fbbdf5fff),
    ([1,3],0x1ef86fbbdf0df7),
    ([3],0x36d7efdef86fbbdf5fff)]⟩
  | 8 => ⟨2,4,[0,1,1,2,2,3,3],
   [([1],0x36d7efc0000000db5fbf),
    ([1,2],0x36d7efdef86fbbdf5fff),
    ([1,3],0x1ef86fbbdf0df7),
    ([3],0x36d7efdef86fbbdf5fff)]⟩
  | _ => ⟨0,0,[],[]⟩

theorem front {y : ℕ} (hy : y ∈ exits) :
    Front start4 y (rest y) (chart y) := by
  simp only [exits,List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl
  · exact front_of_check (ws := [260932,259976,259972,260936,260996,259912]) (by decide +kernel)
  · exact front_of_check (ws := [260167,259211,260231,259147,259207,260171]) (by decide +kernel)
  · exact front_of_check (ws := [248647,247691,247687,248651,248711,247627]) (by decide +kernel)
  · exact front_of_check (ws := [211783,210827,210823,211787,211847,210763]) (by decide +kernel)
  · exact front_of_check (ws := [64327,63371,63367,64331,64391,63307]) (by decide +kernel)

def book4_0 : List (List ℕ) := [[226,218,230,209,229],[226,218,230,209,229],[46,140,29],[58,176,53]]

def book5_0 : List (List ℕ) := [[83,263,163,523],[92,269,172,526],[113,308,178,568],[212,449,232,706],[788,833,808,898]]

def book5_1 : List (List ℕ) := [[12939,14371,12567,12695],[12942,14380,12573,12701],[3768,11314,3441,3449],[3816,11458,3537,3545],[16024,15713]]

def book5_2 : List (List ℕ) := [[490,449],[490,449],[874,836],[874,836],[106,149]]

end Chroma.Short.R4
end

/- R4FastCases -/
section
namespace Chroma.Short.R4
open Early Forest

/-- The four trits are equal exactly at 0, 40 and 80. -/
def nonflat : List ℕ := (List.range 81).filter fun i => i % 40 != 0

def nonzero : List ℕ := (List.range 81).filter fun i => i != 0

def trial (W : Table) (B : List (List ℕ)) (p : List ℕ) (y : ℕ) (z : Finset Hue)
    (L : List ℕ) (more : Bool) :=
  check start4 W p y z (rest y) (chart y) B L more

def test4 (p : List ℕ) :=
  (p.take 2).all (fun y => trial w4_0 book4_0 p y {1} nonzero false) &&
  (p.drop 2).all (fun y => trial w4_0 book4_0 p y {topHue} (List.range 81) false &&
    trial w4_0 book4_0 p y {1} [40] false)

def test5 (W : Table) (B : List (List ℕ)) (p : List ℕ) :=
  trial W B p 0 ∅ nonflat true && trial W B p 7 {1} [39] false

private theorem cases4 : (orders 4 [4,6,7,8]).all test4 = true := by decide +kernel

private theorem cases5_0 : (orders 5 exits).all (test5 w5_0 book5_0) = true := by decide +kernel
private theorem cases5_1 : (orders 5 exits).all (test5 w5_1 book5_1) = true := by decide +kernel
private theorem cases5_2 : (orders 5 exits).all (test5 w5_2 book5_2) = true := by decide +kernel

theorem ok4 {p : List ℕ} (hp : p.Perm [4,6,7,8]) : test4 p = true :=
  List.all_eq_true.mp cases4 p (in_orders hp)

theorem ok5 {W : Table} {p : List ℕ} (hw : W ∈ forests false 5) (hp : p.Perm exits) :
    ∃ B, test5 W B p = true := by
  have hm := in_orders hp
  change W ∈ [w5_0,w5_1,w5_2] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact ⟨_,List.all_eq_true.mp cases5_0 p hm⟩
  · exact ⟨_,List.all_eq_true.mp cases5_1 p hm⟩
  exact ⟨_,List.all_eq_true.mp cases5_2 p hm⟩

end Chroma.Short.R4
end

/- TriAttach -/
section
/-! Sort the three attachment sites in the primary row and append either
one vertex or a labelled triangle. -/
namespace Chroma.Frame
open Finset Short Hex House

namespace ThreeJoin

def ends (s : Table) : List ℕ :=
  (List.range s.length).filter fun i => (typed s i).card < 3

def mount (s : Table) (tri : Bool) (a b c : ℕ) : Table :=
  if tri then attach (closeRows s a b) [s.length+1,s.length,c]
  else attach s [a,b,c]

variable {V : Type} [DecidableEq V] {G : Frame V} {S B : Finset V}
    {s : Table} {f : ℕ → V} {a b c : ℕ} {x y z : V}

private theorem one (m : Site G S s f) (ha : a < s.length) (hb : b < s.length)
    (hc : c < s.length) (hab : a < b) (hbc : b < c) (hx : x ∉ S)
    (ea : x ∈ G.nb (f a)) (eb : x ∈ G.nb (f b)) (ec : x ∈ G.nb (f c)) :
    G.Appears (mount s false a b c) := by
  have hn : G.nb x ∩ S = {f a,f b,f c} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_inter.mpr ⟨G.symm ea,m.model.on_shore ha⟩)
      (insert_subset (mem_inter.mpr ⟨G.symm eb,m.model.on_shore hb⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨G.symm ec,m.model.on_shore hc⟩)))) ?_
    have pab : f a ≠ f b := fun e => hab.ne (m.model.inj (mem_range.mpr ha) (mem_range.mpr hb) e)
    have pac : f a ≠ f c := fun e =>
      (hab.trans hbc).ne (m.model.inj (mem_range.mpr ha) (mem_range.mpr hc) e)
    have pbc : f b ≠ f c := fun e => hbc.ne (m.model.inj (mem_range.mpr hb) (mem_range.mpr hc) e)
    rw [card_insert_of_notMem (by simp [pab,pac]),card_pair pbc]
    exact (card_le_card inter_subset_left).trans (G.bound x)
  exact (m.add (l := [a,b,c]) (G.sub ea) hx
    (by simp [insert_subset_iff,ha,hb,hc]) (by simpa using hn)).appears

private theorem triangle (m : Site G S s f)
    (ha : a < s.length) (hb : b < s.length) (hc : c < s.length)
    (xa : G.nb x ∩ S = {f a}) (yb : G.nb y ∩ S = {f b}) (zc : G.nb z ∩ S = {f c})
    (hx : x ∉ S) (hy : y ∉ S) (hz : z ∉ S)
    (xy : y ∈ G.nb x) (xz : z ∈ G.nb x) (yz : z ∈ G.nb y) :
    G.Appears (mount s true a b c) := by
  have mx := m.single ha (G.src xy) hx xa
  let u := nextVertex s f x
  let v := nextVertex (attach s [a]) u y
  have len := attach_length s [a]
  have b₁ : u b = f b := joined_old hb
  have x₁ : u s.length = x := joined_at ..
  have my : Site G (insert y (insert x S)) (closeRows s a b) v := by
    apply mx.add (G.sub xy) (fun e => (mem_insert.mp e).elim (G.ne xy).symm hy)
    · simp [insert_subset_iff,len]
      omega
    rw [take (G.symm xy),yb]
    change {x,f b} = [b,s.length].toFinset.image u
    simp [b₁,x₁,pair_comm]
  have v₁ : v (s.length+1) = y := by rw [← len]; exact joined_at ..
  have v₂ : v s.length = x := (show v s.length = u s.length from joined_old (by omega)).trans x₁
  have v₃ : v c = f c := (show v c = u c from joined_old (by omega)).trans (joined_old hc)
  have hn : z ∉ insert y (insert x S) :=
    fun e => (mem_insert.mp e).elim (G.ne yz).symm fun e' =>
      (mem_insert.mp e').elim (G.ne xz).symm hz
  refine (my.add (l := [s.length+1,s.length,c]) (G.sub yz) hn ?_ ?_).appears
  · simp [closeRows,attach_length,insert_subset_iff]
    omega
  rw [take (G.symm yz),take (G.symm xz),zc]
  simp [v₁,v₂,v₃]

private theorem triangle_of_three (m : Site G S s f) (p : G.SplitBad S B s)
    (h : G.High) (hd : G.cross B = 3) (hn : B.card = 3)
    (ha : a < s.length) (hb : b < s.length) (hc : c < s.length) (hab : a < b) (hbc : b < c)
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
    (ea : x ∈ G.nb (f a)) (eb : y ∈ G.nb (f b)) (ec : z ∈ G.nb (f c)) :
    G.Appears (mount s true a b c) := by
  have only := h.linked.three_port_limit h.cubic p.ssub.1 (by omega) hd
  have out {v : V} (hv : v ∈ B) : v ∉ S := (mem_sdiff.mp (p.sub.1 hv)).2
  have inlet {v : V} {i : ℕ} (hv : v ∈ B) (hi : i < s.length) (e : v ∈ G.nb (f i)) :
      G.nb v ∩ S = {f i} := by
    symm
    refine eq_of_subset_of_card_le (singleton_subset_iff.mpr
      (mem_inter.mpr ⟨G.symm e,m.model.on_shore hi⟩)) ?_
    rw [card_singleton]
    exact (card_le_card (show G.nb v ∩ S ⊆ G.nb v \ B from fun _ he =>
      mem_sdiff.mpr ⟨(mem_inter.mp he).1,fun e => out e (mem_inter.mp he).2⟩)).trans (only _ hv)
  have edge {v w : V} (hv : v ∈ B) (hw : w ∈ B) (ne : v ≠ w) : w ∈ G.nb v := by
    have e : G.nb v ∩ B = B.erase v := by
      refine eq_of_subset_of_card_le (fun _ he =>
        mem_erase.mpr ⟨(G.ne (mem_inter.mp he).1).symm,(mem_inter.mp he).2⟩) ?_
      rw [card_erase_of_mem hv]
      have := only v hv
      have := card_sdiff_add_card_inter (G.nb v) B
      have := h.cubic v (p.ssub.1 hv)
      omega
    exact (mem_inter.mp (e.symm ▸ mem_erase.mpr ⟨ne.symm,hw⟩ : w ∈ G.nb v ∩ B)).1
  have xa := inlet hx ha ea
  have yb := inlet hy hb eb
  have zc := inlet hz hc ec
  exact triangle m ha hb hc xa yb zc (out hx) (out hy) (out hz)
    (edge hx hy (m.different ha hb hab.ne xa yb))
    (edge hx hz (m.different ha hc (hab.trans hbc).ne xa zc))
    (edge hy hz (m.different hb hc hbc.ne yb zc))

theorem pull (p : G.SplitBad S B s) (h : G.High) (hs : S ⊆ G.verts)
    (mr : (G.restrict S).Models s f) (hb : G.cross B = 3) :
    ∃ (q : Bool) (a b c : ℕ), a ∈ ends s ∧ b ∈ ends s ∧ c ∈ ends s ∧
      a < b ∧ b < c ∧ G.Appears (mount s q a b c) ∧
      (q = false → ∃ x ∉ S, x ∈ G.nb (f a) ∧ x ∈ G.nb (f b) ∧ x ∈ G.nb (f c)) := by
  have m : Site G S s f := ⟨hs,mr,(primary_size _ p.primary).1⟩
  let T := (range s.length).filter fun i => 0 < (G.nb (f i) ∩ B).card
  have he := p.count hs
  rw [hb,← G.restrict_verts hs,mr.verts,sum_image mr.inj] at he
  have hc : T.card = 3 := by
    have ht : ∀ i ∈ range s.length, (G.nb (f i) ∩ B).card =
        if 0 < (G.nb (f i) ∩ B).card then 1 else 0 := by
      intro i hi
      have hi' : (G.nb (f i) ∩ B).card < 2 := by
        by_contra! e
        have := (p.double h (mr.on_shore (mem_range.mp hi)) e).2.1
        omega
      split <;> omega
    rw [sum_congr rfl ht] at he
    simpa [T] using he.symm
  let r := T.orderEmbOfFin hc
  have get (j : Fin 3) : r j < s.length ∧ r j ∈ ends s ∧ ∃ x ∈ B, x ∈ G.nb (f (r j)) := by
    have hj : r j ∈ T := by
      change r j ∈ (↑T : Set ℕ)
      rw [← show Set.range r = T from T.range_orderEmbOfFin hc]
      exact ⟨j,rfl⟩
    obtain ⟨hi,hd⟩ := mem_filter.mp hj
    replace hi := mem_range.mp hi
    obtain ⟨x,hx⟩ := card_pos.mp hd
    obtain ⟨ex,hx⟩ := mem_inter.mp hx
    refine ⟨hi,List.mem_filter.mpr ⟨List.mem_range.mpr hi,decide_eq_true ?_⟩,x,hx,ex⟩
    have := mr.far_count h.cubic m.form hi
    have := card_pos.mpr (show (G.nb (f (r j)) \ S).Nonempty from
      ⟨x,mem_sdiff.mpr ⟨ex,(mem_sdiff.mp (p.sub.1 hx)).2⟩⟩)
    omega
  obtain ⟨ha,ha',x,hx,ea⟩ := get 0
  obtain ⟨hj,hj',y,hy,eb⟩ := get 1
  obtain ⟨hk,hk',z,hz,ec⟩ := get 2
  have hab := r.strictMono (by decide : (0 : Fin 3) < 1)
  have hbc := r.strictMono (by decide : (1 : Fin 3) < 2)
  have span := h.bad_span p.ssub p.linked p.bad (by omega)
  rcases (show B.card = 1 ∨ B.card = 3 by omega) with e|e
  · have hd : B.card ≤ 1 := e.le
    rw [← card_le_one.mp hd x hx y hy] at eb
    rw [← card_le_one.mp hd x hx z hz] at ec
    have ho := (mem_sdiff.mp (p.sub.1 hx)).2
    exact ⟨false,_,_,_,ha',hj',hk',hab,hbc,one m ha hj hk hab hbc ho ea eb ec,
      fun _ => ⟨x,ho,ea,eb,ec⟩⟩
  exact ⟨true,_,_,_,ha',hj',hk',hab,hbc,
    triangle_of_three m p h hb e ha hj hk hab hbc hx hy hz ea eb ec,by simp⟩

end ThreeJoin
end Chroma.Frame
end

/- ReplyHexDef -/
section
namespace Chroma.Short
open Finset OS

def hexInk (i k : ℕ) : Hue := if k = i then 0 else topHue

def hexHue (W : Table) (w : ℕ → Hue) (k : ℕ) : Hue := w ((slots W).getD k 0)

def hexSum (W : Table) (w : ℕ → Hue) (S : Finset ℕ) :=
  ∑ k ∈ S, (hexHue W w k).val

def HexHit (W : Table) (i j : ℕ) (S T : Finset ℕ) : Prop :=
  ∀ x : Hue, x = 1 ∨ x = topHue → ∀ l h : Fin 3, ∃ (w : ℕ → Hue) (d : Hue),
    (d = 1 ∨ d = 2) ∧
    Meets W w (fun u => (gateSet (slots W) u).image (hexInk i))
      (fun u => ∑ k ∈ gateSet (slots W) u, (hexInk i k).val) ∧
    (hexHue W w j).val % 3 ≠ l.val ∧
    ({x, hexHue W w i, d} : Finset Hue).card = 2 ∧
    (hexSum W w S + 2 * hexSum W w T + 2 * d.val) % 3 ≠ h.val

end Chroma.Short
end

/- ReplyHexBits -/
section
/-! The bits in each word correspond to the two possible incoming colours
and the two forbidden residues.  A word covers a bit if one of the two
choices for the internal colour meets all the constraints. -/
namespace Chroma.Short.HexTab
open Finset OS Border.ThreeCut

def index (x : Hue) (l h : Fin 3) := x.val / 2 + 2*l.val + 6*h.val

def other : ℕ → ℕ
  | 0 => 249660
  | 1 => 212211
  | _ => 62415

def diff : ℕ → ℕ
  | 0 => 262080
  | 1 => 258111
  | _ => 4095

def one : ℕ → ℕ
  | 1 => 174762
  | 3 => 262143
  | _ => 87381

def two : ℕ → ℕ
  | 0 => 0
  | 1 => 87381
  | 2 => 262143
  | _ => 174762

def bits (a b e : ℕ) : ℕ :=
  other (b % 3) &&& ((one a &&& diff ((e + 2) % 3)) ||| (two a &&& diff ((e + 4) % 3)))

private theorem full : ∀ (x : Hue) (l h : Fin 3),
    Nat.testBit 262143 (index x l h) = true := by decide +kernel

private theorem atOther : ∀ (b : Hue) (x : Hue) (l h : Fin 3),
    (other (b.val % 3)).testBit (index x l h) = true → b.val % 3 ≠ l.val := by
  decide +kernel

private theorem atDiff : ∀ (e : Fin 3) (x : Hue) (l h : Fin 3),
    (diff e.val).testBit (index x l h) = true → e.val ≠ h.val := by
  decide +kernel

private theorem atOne : ∀ (a x : Hue) (l h : Fin 3), x = 1 ∨ x = topHue →
    (one a.val).testBit (index x l h) = true → ({x,a,1} : Finset Hue).card = 2 := by
  decide +kernel

private theorem atTwo : ∀ (a x : Hue) (l h : Fin 3), x = 1 ∨ x = topHue →
    (two a.val).testBit (index x l h) = true → ({x,a,2} : Finset Hue).card = 2 := by
  decide +kernel

theorem bits_sound (a b : Hue) (e : ℕ) (x : Hue) (l h : Fin 3) (hx : x = 1 ∨ x = topHue)
    (hb : (bits a.val b.val e).testBit (index x l h) = true) :
    ∃ d : Hue, (d = 1 ∨ d = 2) ∧ b.val % 3 ≠ l.val ∧
      ({x,a,d} : Finset Hue).card = 2 ∧ (e + 2 * d.val) % 3 ≠ h.val := by
  simp only [bits,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true] at hb
  have hk := atOther b x l h hb.1
  rcases hb.2 with ha|ha
  · exact ⟨1,.inl rfl,hk,atOne a x l h hx ha.1,
      atDiff ⟨(e+2) % 3,Nat.mod_lt _ (by decide)⟩ x l h ha.2⟩
  exact ⟨2,.inr rfl,hk,atTwo a x l h hx ha.1,
    atDiff ⟨(e+4) % 3,Nat.mod_lt _ (by decide)⟩ x l h ha.2⟩

def usable (W : Table) (i z : ℕ) : Bool :=
  let c := pickHue z
  decide (∀ u < W.length, c u ∉ (typed W u).image c ∧
    (if (typed W u).card = 3 then ((typed W u).image c).card = 2
     else let Y := (gateSet (slots W) u).image (hexInk i)
          c u ∉ Y ∧ ((typed W u).image c ∪ Y).card = 2))

def tally (W : Table) (z : ℕ) (S : List ℕ) :=
  (S.map fun k => bitPair z ((slots W).getD k 0)).sum

def paint (W : Table) (i j : ℕ) (S T : List ℕ) (z : ℕ) :=
  bits (bitPair z ((slots W).getD i 0)) (bitPair z ((slots W).getD j 0))
    (tally W z S + 2 * tally W z T)

def hit (W : Table) (i j : ℕ) (S T zs : List ℕ) :=
  unionBits (paint W i j S T) zs == 262143

theorem hit_sound {W : Table} {i j : ℕ} {S T zs : List ℕ}
    (hs : S.Nodup) (ht : T.Nodup) (hz : zs.all (usable W i) = true)
    (hc : hit W i j S T zs = true) : HexHit W i j S.toFinset T.toFinset := by
  intro x hx l h
  have hu : (unionBits (paint W i j S T) zs).testBit (index x l h) = true := by
    rw [beq_iff_eq.mp hc]
    exact full x l h
  obtain ⟨z,hm,hp⟩ := (unionBits_iff ..).mp hu
  obtain ⟨d,hd,hb,ha,he⟩ := bits_sound (hexHue W (pickHue z) i) (hexHue W (pickHue z) j)
    (tally W z S + 2 * tally W z T) x l h hx hp
  refine ⟨pickHue z,d,hd,?_,hb,ha,?_⟩
  · have hrow := of_decide_eq_true (List.all_eq_true.mp hz z hm)
    refine ⟨fun u hu => ⟨(hrow u hu).1,fun h3 => ?_⟩,fun u hu h3 => ?_⟩
    · simpa only [ite_eq_left h3] using (hrow u hu).2
    have e := (hrow u hu).2
    rw [ite_eq_right h3] at e
    exact ⟨e.1,.inl e.2⟩
  unfold hexSum
  rw [List.sum_toFinset _ hs,List.sum_toFinset _ ht]
  exact he

end Chroma.Short.HexTab
end

/- ReplyHexIn -/
section
namespace Chroma.Short
open Finset OS

/-- The colour across each slot determines both its outgoing and incoming
properness condition, including the case of repeated labels. -/
theorem hex_ink_meets {R W : Table} {p : List ℕ} {i y : ℕ} {c w : ℕ → Hue}
    (len : p.length = (slots W).length)
    (hp : ∀ a ∈ p, a < R.length ∧ (typed R a).card ≠ 3)
    (hy : gateSet p y = {i}) (hc : Emits R y c)
    (hm : Meets W w (fun u => (gateSet (slots W) u).image (hexInk i))
      (fun u => ∑ k ∈ gateSet (slots W) u, (hexInk i k).val)) :
    Meets W w (gateHues (slots W) p c) (gateSum (slots W) p c) ∧
      ∀ a, c a ∉ gateHues p (slots W) w a := by
  have he (k : ℕ) (hk : k < p.length) : c (p.getD k 0) = hexInk i k := by
    obtain ⟨ha,hb⟩ := hp _ (gate_getD_mem hk)
    have e : p.getD k 0 = y ↔ k = i := by
      have eq : k ∈ gateSet p y ↔ k ∈ ({i} : Finset ℕ) := by rw [hy]
      simpa only [mem_gateSet,and_iff_right hk,mem_singleton] using eq
    rw [hc _ ha hb,hexInk,if_congr e rfl rfl]
  constructor
  · have ha (u : ℕ) (k : ℕ) (hk : k ∈ gateSet (slots W) u) :
        c (p.getD k 0) = hexInk i k :=
      he k (len.symm ▸ (mem_gateSet.mp hk).1)
    have eq₁ : gateHues (slots W) p c =
        fun u => (gateSet (slots W) u).image (hexInk i) :=
      funext fun u => image_congr (ha u)
    have eq₂ : gateSum (slots W) p c =
        fun u => ∑ k ∈ gateSet (slots W) u, (hexInk i k).val :=
      funext fun u => sum_congr rfl fun k hk => congrArg Fin.val (ha u k hk)
    rwa [eq₁,eq₂]
  intro a h
  obtain ⟨k,hmem,eq⟩ := mem_image.mp h
  obtain ⟨hk,rfl⟩ := mem_gateSet.mp hmem
  have hl : k < (slots W).length := len ▸ hk
  have hv := gate_getD_mem hl
  have ht := slot_lt hv
  have hn : (typed W ((slots W).getD k 0)).card ≠ 3 := by
    have hpos := List.count_pos_iff.mpr hv
    rw [slot_count ht] at hpos
    omega
  exact (hm.2 _ ht hn).1 (mem_image.mpr
    ⟨k, mem_gateSet.mpr ⟨hl,rfl⟩, (eq.trans (he k hk)).symm⟩)

end Chroma.Short
end

/- ReplyHexCheck -/
section
namespace Chroma.Short.HexTab
open Finset OS

/-- The symmetry in i and j allows the test to use the smaller slot first. -/
abbrev Allowed (W : Table) (b i j : ℕ) : Prop :=
  let u := (slots W).getD i 0
  let v := (slots W).getD j 0
  (b = 6 → u ≠ v) ∧ (v ∈ typed W u → u ∈ typed W v → Disjoint (typed W u) (typed W v))

def cap (b : ℕ) := if b = 6 then 3 else 2

def rest (b i j : ℕ) := (List.range b).filter fun k => k != i && k != j

def divide : List ℕ → List (List ℕ × List ℕ)
  | [] => [([],[])]
  | k :: ks => (divide ks).flatMap fun p => [(k :: p.1,p.2),(p.1,k :: p.2)]

def checkPair (W : Table) (b : ℕ) (Z : List (List ℕ)) (i j : ℕ) : Bool :=
  if Allowed W b i j then
    (divide (rest b i j)).all fun p =>
      if p.1.length ≤ cap b ∧ p.2.length ≤ cap b then
        hit W i j p.1 p.2 (Z.getD i []) || hit W j i p.2 p.1 (Z.getD j [])
      else true
  else true

def check (W : Table) (b : ℕ) (Z : List (List ℕ)) : Bool :=
  everyIndex (fun j => (Z.getD j []).all (usable W j) &&
    everyIndex (fun i => checkPair W b Z i j) j) b

theorem divide_mem (xs : List ℕ) (S : Finset ℕ) :
    (xs.filter (· ∈ S),xs.filter (· ∉ S)) ∈ divide xs := by
  induction xs with
  | nil => simp [divide]
  | cons k ks ih =>
    apply List.mem_flatMap.mpr
    refine ⟨_,ih,?_⟩
    by_cases h : k ∈ S <;> simp [h]

variable {W : Table} {b i j : ℕ} {Z : List (List ℕ)} {S T : Finset ℕ}

theorem checked_lt (h : check W b Z = true) (hj : j < b) (hlt : i < j)
    (ha : Allowed W b i j) (hs : S ∪ T = range b \ {i,j}) (hd : Disjoint S T)
    (hu : S.card ≤ cap b) (hv : T.card ≤ cap b) :
    HexHit W i j S T ∨ HexHit W j i T S := by
  let xs := rest b i j
  let us := xs.filter (· ∈ S)
  let vs := xs.filter (· ∉ S)
  have hm (k : ℕ) : k ∈ xs ↔ k ∈ S ∨ k ∈ T := by
    rw [← mem_union,hs]
    simp [xs,rest,ne_eq]
  have he : us.toFinset = S := by
    ext k
    simp only [us,List.mem_toFinset,List.mem_filter,hm,decide_eq_true_eq]
    exact ⟨And.right,fun e => ⟨.inl e,e⟩⟩
  have hf : vs.toFinset = T := by
    ext k
    simp only [vs,List.mem_toFinset,List.mem_filter,hm,decide_eq_true_eq]
    exact ⟨fun e => e.1.resolve_left e.2,fun e => ⟨.inr e,fun f => disjoint_left.mp hd f e⟩⟩
  have hxs : xs.Nodup := List.nodup_range.filter _
  have hus : us.Nodup := hxs.filter _
  have hvs : vs.Nodup := hxs.filter _
  have hsize : us.length ≤ cap b ∧ vs.length ≤ cap b := by
    rwa [← List.toFinset_card_of_nodup hus,← List.toFinset_card_of_nodup hvs,he,hf,and_iff_right hu]
  have extract := (everyIndex_iff ..).mp h
  simp only [Bool.and_eq_true] at extract
  have hi := hlt.trans hj
  have p := (everyIndex_iff ..).mp (extract j hj).2 i hlt
  rw [checkPair,ite_eq_left ha] at p
  have q := List.all_eq_true.mp p _ (divide_mem xs S)
  change (if us.length ≤ cap b ∧ vs.length ≤ cap b then
    hit W i j us vs (Z.getD i []) || hit W j i vs us (Z.getD j []) else true) = true at q
  rw [ite_eq_left hsize,Bool.or_eq_true] at q
  rw [← he,← hf]
  exact q.imp (hit_sound hus hvs (extract i hi).1) (hit_sound hvs hus (extract j hj).1)

def Covers (W : Table) (b : ℕ) : Prop :=
  ∀ {i j : ℕ} {S T : Finset ℕ}, i < b → j < b → i ≠ j → Allowed W b i j →
    S ∪ T = range b \ {i,j} → Disjoint S T → S.card ≤ cap b → T.card ≤ cap b →
      HexHit W i j S T ∨ HexHit W j i T S

theorem check_sound (h : check W b Z = true) : Covers W b := by
  intro i j S T hi hj hn ha hs hd hu hv
  rcases lt_or_gt_of_ne hn with hlt|hgt
  · exact checked_lt h hj hlt ha hs hd hu hv
  have ha' : Allowed W b j i :=
    ⟨fun h6 => (ha.1 h6).symm,fun e f => (ha.2 f e).symm⟩
  have hs' : T ∪ S = range b \ {j,i} := by rw [union_comm,hs,pair_comm i j]
  exact (checked_lt h hi hgt ha' hs' hd.symm hv hu).symm

end Chroma.Short.HexTab
end

/- MixCount -/
section
/-! Count the incidences of a bad component separately at the primary
vertices. An unused double outlet is a leaf of the joined shore. -/
namespace Chroma.Frame
open Finset Short ThreeJoin

variable {V : Type} [DecidableEq V] {G : Frame V} {S B T : Finset V}
  {f : ℕ → V} {s : Table} {i j : ℕ} {x : V}

theorem Cubic.remove_leaf_bound (hc : G.Cubic) (ht : T ⊆ G.verts)
    (hx : x ∈ T) (hd : (G.nb x ∩ T).card ≤ 1) : G.cross (T.erase x) + 1 ≤ G.cross T := by
  have hb := G.cross_insert_balance ((erase_subset x T).trans ht) (ht hx) (notMem_erase x T)
  rw [insert_erase hx,hc _ (ht hx)] at hb
  have hh := card_le_card (inter_subset_inter (Subset.refl (G.nb x)) (erase_subset x T))
  omega

namespace SplitBad

theorem count_ends (p : G.SplitBad S B s) (hs : S ⊆ G.verts)
    (m : (G.restrict S).Models s f) :
    G.cross B = ∑ i ∈ (ends s).toFinset, (G.nb (f i) ∩ B).card := by
  have hc := p.count hs
  rw [← G.restrict_verts hs,m.verts,sum_image m.inj] at hc
  rw [hc]
  symm
  refine sum_subset (fun i hi => mem_range.mpr (List.mem_range.mp
    (List.mem_filter.mp (List.mem_toFinset.mp hi)).1)) ?_
  intro i hi hn
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨he,hv⟩ := mem_inter.mp hv
  obtain ⟨j,hj,hij,hd⟩ := m.exit_index (primary_size _ p.primary).1
    (m.on_shore (mem_range.mp hi)) he (mem_sdiff.mp (p.sub.1 hv)).2
  have eq := m.inj (mem_range.mpr hj) hi hij
  subst j
  have hle : (typed s i).card ≤ 3 := by
    rw [← m.copy.card (mem_range.mp hi) (primary_size _ p.primary).1,← m.nb i (mem_range.mp hi)]
    exact (G.restrict S).bound (f i)
  exact hn (List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨List.mem_range.mpr (mem_range.mp hi),decide_eq_true (by omega)⟩))

theorem capacity (p : G.SplitBad S B s) (h : G.High) (m : (G.restrict S).Models s f)
    (hi : i < s.length) : (G.nb (f i) ∩ B).card + (typed s i).card ≤ 3 := by
  have he := m.far_count h.cubic (primary_size _ p.primary).1 hi
  have hl := card_le_card (show G.nb (f i) ∩ B ⊆ G.nb (f i) \ S from
    fun _ e => mem_sdiff.mpr ⟨(mem_inter.mp e).1,(mem_sdiff.mp (p.sub.1 (mem_inter.mp e).2)).2⟩)
  omega

theorem single_cap (p : G.SplitBad S B s) (h : G.High) (hu : G.cross B ≤ 5)
    (hx : x ∈ S) : (G.nb x ∩ B).card ≤ 1 := by
  by_contra! hh
  have := (p.double h hx hh).2.1
  omega

theorem joined_size (p : G.SplitBad S B s) (hs : S ⊆ G.verts)
    (m : (G.restrict S).Models s f) :
    (S ∪ B).card = s.length + B.card := by
  have hc := (show (G.restrict S).Has s from ⟨f,m⟩).verts_card
  rw [G.restrict_verts hs] at hc
  rw [card_union_of_disjoint (disjoint_sdiff.mono_right p.sub.1),hc]

theorem joined_cut (p : G.SplitBad S B s) (hs : S ⊆ G.verts) :
    G.cross B + G.cross (S ∪ B) = (OS.slots s).length := by
  rw [← G.cross_compl (union_subset hs p.ssub.1),
    show G.verts \ (S ∪ B) = (G.verts \ S) \ B by ext; simp only [mem_sdiff,mem_union]; tauto]
  exact p.sum

theorem lonely (p : G.SplitBad S B s) (m : (G.restrict S).Models s f)
    (hi : i < s.length) (hd : (typed s i).card = 1)
    (hc : (G.nb (f i) ∩ B).card = 0) : (G.nb (f i) ∩ (S ∪ B)).card ≤ 1 := by
  rw [inter_union_distrib_left,card_eq_zero.mp hc,union_empty,← G.restrict_nb (m.on_shore hi),
    m.nb i hi,m.copy.card hi (primary_size _ p.primary).1,hd]

theorem mixed4 (p : G.SplitBad S B start4) (h : G.High) (hs : S ⊆ G.verts)
    (m : (G.restrict S).Models start4 f) (h4 : 4 ≤ G.cross B) :
    (G.nb (f 0) ∩ B).card + 4 = G.cross B ∧
      ∀ i ∈ [4,6,7,8], (G.nb (f i) ∩ B).card = 1 := by
  have hr := p.count_ends hs m
  rw [show (ends start4).toFinset = {0,4,6,7,8} by decide] at hr
  simp only [sum_insert (by decide : (0 : ℕ) ∉ ({4,6,7,8} : Finset ℕ)),
    sum_insert (by decide : (4 : ℕ) ∉ ({6,7,8} : Finset ℕ)),
    sum_insert (by decide : (6 : ℕ) ∉ ({7,8} : Finset ℕ)),
    sum_insert (by decide : (7 : ℕ) ∉ ({8} : Finset ℕ)),sum_singleton] at hr
  have hu : G.cross B ≤ 5 := p.upper
  have cap (i : ℕ) (hi : i < 9) := p.single_cap h hu (m.on_shore hi)
  have h0 := cap 0 (by decide)
  have ha := cap 4 (by decide)
  have hb := cap 6 (by decide)
  have hc := cap 7 (by decide)
  have hd := cap 8 (by decide)
  have full : ∀ i ∈ [4,6,7,8], (G.nb (f i) ∩ B).card = 1 := by
    intro i hi
    have hi' : i < start4.length ∧ (typed start4 i).card = 1 :=
      (by decide : ∀ j ∈ [4,6,7,8], j < start4.length ∧ (typed start4 j).card = 1) i hi
    by_contra hn
    have he : (G.nb (f i) ∩ B).card = 0 ∧ G.cross B = 4 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl <;> omega
    have hsize := p.joined_size hs m
    have hcut := p.joined_cut hs
    change (S ∪ B).card = 9 + B.card at hsize
    change _ = 9 at hcut
    have := h.bad_span p.ssub p.linked p.bad (by omega)
    have hsub := union_subset hs p.ssub.1
    have hm := mem_union_left B (m.on_shore hi'.1)
    have hh := h.cubic.remove_leaf_bound hsub hm (p.lonely m hi'.1 hi'.2 he.1)
    have hc' := card_erase_of_mem hm
    exact (h.tight _ ((erase_subset (f i) (S ∪ B)).trans hsub) (by omega) (by omega)).not_gt (by omega)
  refine ⟨?_,full⟩
  have := full 4 (by decide)
  have := full 6 (by decide)
  have := full 7 (by decide)
  have := full 8 (by decide)
  omega

theorem mixed41 (p : G.SplitBad S B start41) (h : G.High) (hs : S ⊆ G.verts)
    (m : (G.restrict S).Models start41 f) (h4 : 4 ≤ G.cross B) :
    (G.nb (f 7) ∩ B).card = 1 ∨
      (G.cross B = 4 ∧ (G.nb (f 7) ∩ B).card = 0 ∧
        ∀ i ∈ [5,8,9,10], (G.nb (f i) ∩ B).card = 1) := by
  have hr := p.count_ends hs m
  rw [show (ends start41).toFinset = {5,7,8,9,10} by decide] at hr
  simp only [sum_insert (by decide : (5 : ℕ) ∉ ({7,8,9,10} : Finset ℕ)),
    sum_insert (by decide : (7 : ℕ) ∉ ({8,9,10} : Finset ℕ)),
    sum_insert (by decide : (8 : ℕ) ∉ ({9,10} : Finset ℕ)),
    sum_insert (by decide : (9 : ℕ) ∉ ({10} : Finset ℕ)),sum_singleton] at hr
  have hu : G.cross B ≤ 5 := p.upper
  have cap (i : ℕ) (hi : i < 11) := p.single_cap h hu (m.on_shore hi)
  have := cap 5 (by decide)
  have := cap 7 (by decide)
  have := cap 8 (by decide)
  have := cap 9 (by decide)
  have := cap 10 (by decide)
  by_cases e : (G.nb (f 7) ∩ B).card = 1
  · exact .inl e
  refine .inr ⟨by omega,by omega,?_⟩
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl <;> omega

theorem mixed6_cap (p : G.SplitBad S B start6) (h : G.High) (_hs : S ⊆ G.verts)
    (m : (G.restrict S).Models start6 f) (i : ℕ) (hi : i ∈ [2,5])
    (j : ℕ) (hj : j ∈ [6,7,8,9]) :
    (G.nb (f i) ∩ B).card + (G.nb (f j) ∩ B).card ≤
      if G.cross B = 6 then 3 else 2 := by
  obtain ⟨u,v⟩ := (by decide :
    ∀ k ∈ [2,5], k < start6.length ∧ (typed start6 k).card = 2) i hi
  have ha := p.capacity h m u
  obtain ⟨u',v'⟩ := (by decide :
    ∀ k ∈ [6,7,8,9], k < start6.length ∧ (typed start6 k).card = 1) j hj
  have hb := p.capacity h m u'
  split
  · omega
  next hn =>
    have hc : G.cross B ≤ 6 := p.upper
    have := p.single_cap h (by omega) (m.on_shore u')
    omega

end SplitBad

/-- Each outlet receives exactly one edge from B. Its two contacts in
the component avoid triangle edges. A six-mark component must also use
different contact vertices. -/
structure MixPair (G : Frame V) (B : Finset V) (f : ℕ → V) (i j : ℕ) : Prop where
  left : (G.nb (f i) ∩ B).card = 1
  right : (G.nb (f j) ∩ B).card = 1
  different : G.cross B = 6 → ∀ x ∈ G.nb (f i) ∩ B, ∀ y ∈ G.nb (f j) ∩ B, x ≠ y
  clear : ∀ x ∈ G.nb (f i) ∩ B, ∀ y ∈ G.nb (f j) ∩ B, y ∈ G.nb x →
    ∀ z ∈ B, z ∈ G.nb x → z ∉ G.nb y

end Chroma.Frame
end

/- ReplyHexTab -/
section
namespace Chroma.Short
open Finset OS

namespace HexTab
open Forest

/-- The certificates store two bits per vertex. Rows are indexed by
the exceptional slot. Each split is tested for a successful orientation. -/
theorem cover_w4_0 : Covers w4_0 4 :=
  check_sound (Z := [[209,226,197,202,229,218,217,230],
    [209,226,197,202,229,218,217,230],
    [140,76,29,46],
    [176,112,53,58]]) (by decide +kernel)

theorem cover_w5_0 : Covers w5_0 5 :=
  check_sound (Z := [[83,163,263,523],
    [92,172,269,526],
    [308,568,113,178],
    [212,232,449,706],
    [788,808,833,898]]) (by decide +kernel)

theorem cover_w5_1 : Covers w5_1 5 :=
  check_sound (Z := [[14403,13443,12695,12907],
    [14412,13452,12701,12910],
    [11316,7224,3449,3766],
    [11460,7368,3540,3816],
    [15764,15976,15977,15766]]) (by decide +kernel)

theorem cover_w5_2 : Covers w5_2 5 :=
  check_sound (Z := [[449,706,725,490],
    [449,706,725,490],
    [836,904,917,874],
    [836,904,917,874],
    [100,152,149,106]]) (by decide +kernel)

theorem cover_w6_0 : Covers w6_0 6 :=
  check_sound (Z := [[50259,51363,51283,50339,54279,59403],
    [50268,51372,51292,50348],
    [50289,51378,51313,50354],
    [50388,51432],
    [29460,45864,29505,45954],
    [31764,48168,31809,48258]]) (by decide +kernel)

theorem cover_w6_2 : Covers w6_2 6 :=
  check_sound (Z := [[255043,252035,254227,250403],
    [255052,252044,254236,250412],
    [242740,227384,241972,225848],
    [242884,227528,242116,225992],
    [193348,127880],
    [195652,130184]]) (by decide +kernel)

theorem cover_w6_3 : Covers w6_3 6 :=
  check_sound (Z := [[3153,3234,3333,3594],
    [3153,3234,3333,3594],
    [1564,2348,589,398,653,334],
    [433,626,689,370],
    [1232,2272,453,714],
    [1796,2824,849,930]]) (by decide +kernel)

theorem cover_w6_4 : Covers w6_4 6 :=
  check_sound (Z := [[32417,48466,32421,48474,32409,48486],
    [32417,48466,32421,48474,32409,48486],
    [51821,50590],
    [50484,51768],
    [13776,15072,13764,15048],
    [63833,63142,64089,62886]]) (by decide +kernel)

theorem covers {W : Table} {b : ℕ} (hw : W ∈ forests true b)
    (hb : 4 ≤ b) (hu : b ≤ 6) : Covers W b := by
  have opts : b = 4 ∨ b = 5 ∨ b = 6 := by omega
  rcases opts with rfl|rfl|rfl
  · simp only [forests,b4,List.mem_singleton] at hw
    subst W
    exact @cover_w4_0
  · simp only [forests,b5,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact @cover_w5_0
    · exact @cover_w5_1
    exact @cover_w5_2
  change W ∈ l6 at hw
  simp only [l6,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact @cover_w6_0
  · exact @cover_w6_2
  · exact @cover_w6_3
  exact @cover_w6_4

end HexTab

theorem hex_table {W : Table} {b i j : ℕ} {S T : Finset ℕ}
    (hw : W ∈ forests true b) (hb : 4 ≤ b) (hu : b ≤ 6)
    (hi : i < b) (hj : j < b) (hne : i ≠ j)
    (hd : b = 6 → (slots W).getD i 0 ≠ (slots W).getD j 0)
    (ht : (slots W).getD j 0 ∈ typed W ((slots W).getD i 0) →
      Disjoint (typed W ((slots W).getD i 0)) (typed W ((slots W).getD j 0)))
    (hs : S ∪ T = range b \ {i,j}) (hst : Disjoint S T)
    (hs' : S.card ≤ if b = 6 then 3 else 2) (ht' : T.card ≤ if b = 6 then 3 else 2) :
    HexHit W i j S T ∨ HexHit W j i T S :=
  HexTab.covers hw hb hu hi hj hne ⟨hd,fun h _ => ht h⟩ hs hst hs' ht'

end Chroma.Short
end

/- Reply41 -/
section
namespace Chroma.Short
open Finset OS PortAtlas
namespace Ridge

/-- Keep the four nonzero exits in a fixed order, low trit first. -/
def others (y : ℕ) : List ℕ := if y = 7 then [5,8,9,10] else [5,7,9,10]

/-- The two hues at the distinguished exit are unordered. The first
component records exactly which trit vectors the listed words cover. -/
def book (y : ℕ) (x t : Hue) : ℕ × List ℕ :=
  if y = 7 then
    if x ≠ t then (2417851639228708593598463,
      [4132468,4135963,4132251,4140146,4140443,4136475,4136083,4140402,4140086,4136091,4140179])
    else if x = 1 then (2115620184325601055735807,
      [4132455,4135993,4132280,4140131,4136625,4140327,4136551,4136113,4140071,4140135,4136035])
    else (2417851639229258349412351,
      [4136083,4140387,4136475,4132499,4132135,4140131,4135963,4136595,4140071,4132195,4132379])
  else
    if x ≠ t then (2417777257768741593153534,
      [3988689,3993062,3984967,3988551,3989209,3992802,3992647,3989063,3992678])
    else if x = 1 then (2257291158545474774892542,
      [3988689,3993062,3984779,3989209,3992802,3988619,3992715,3992971,3988633])
    else (2413119923238308251696632,
      [3988633,3984967,3992678,3984779,3989063,3992971,3992647,3988619])

theorem read_book : ∀ y ∈ [7,8], ∀ x ∈ [1,topHue], ∀ t ∈ [1,topHue],
    (∀ w ∈ (book y x t).2, checksWord start41 (others y) w = true ∧
      pickHue w y = 0 ∧
      (((typed start41 y).image (pickHue w) ∪ {t}) ∪ {x}).card = 2) ∧
    masks start41 (others y) (book y x t).2 = (book y x t).1 := by
  decide +kernel

theorem exits : ∀ i < start41.length, (typed start41 i).card ≠ 3 → i ∈ [5,7,8,9,10] :=
  by decide +kernel

theorem other_mem {i y : ℕ} (hy : y ∈ [7,8]) (hi : i ∈ [5,7,8,9,10]) (hne : i ≠ y) :
    i ∈ others y := by
  exact (by decide : ∀ y ∈ [7,8], ∀ i ∈ [5,7,8,9,10], i ≠ y → i ∈ others y) y hy i hi hne

def Works (W : Table) (k : ℕ) (w : ℕ → Hue) : Prop :=
  Meets W w (fun u => (gateSet (slots W) u).image (hexInk k))
    (fun u => ∑ j ∈ gateSet (slots W) u, (hexInk k j).val)

variable {W : Table} {p : List ℕ} {y k : ℕ} {x t : Hue} {w : ℕ → Hue}

def code (p : List ℕ) (W : Table) (y : ℕ) (r : ℕ → ℕ) (w : ℕ → Hue) :=
  project (fun i => gateSum p (slots W) w i + r i) (others y)

theorem answer (r : ℕ → ℕ)
    (hl : p.length = (slots W).length) (hp : ∀ i ∈ p, i ∈ [5,7,8,9,10])
    (hy : y ∈ [7,8]) (hk : gateSet p y = {k})
    (hx : x ∈ [1,topHue]) (ht : t ∈ [1,topHue])
    (hw : Works W k w) (he : hexHue W w k = t)
    (h : (book y x t).1.testBit (code p W y r w) = true) :
    Reply start41 W p y {x} r := by
  obtain ⟨hb,hm⟩ := read_book y hy x hx t ht
  rw [← hm,masks_iff] at h
  obtain ⟨z,hz,h⟩ := h
  obtain ⟨hwz,h0,hs⟩ := hb z hz
  obtain ⟨ha,hc⟩ := word_ok hwz
  have emits : Emits start41 y (pickHue z) := by
    intro i hi hd
    split
    · subst i
      exact h0
    · exact hc i (other_mem hy (exits i hi hd) (by assumption))
  have seen : ∀ i ∈ p, i < start41.length ∧ (typed start41 i).card ≠ 3 :=
    fun i hi => (by decide : ∀ j ∈ [5,7,8,9,10],
      j < start41.length ∧ (typed start41 j).card ≠ 3) i (hp i hi)
  obtain ⟨h₁,h₂⟩ := hex_ink_meets hl seen hk emits hw
  refine ⟨pickHue z,w,emits,h₁,ha,fun i hi hd => ⟨h₂ i,?_⟩⟩
  split
  · subst i
    rw [gateHues,hk,image_singleton]
    rw [← he] at hs
    exact hs
  · rw [Nat.add_assoc]
    exact (mask_iff (by decide : checksTable start41 = true)
      (fun i => gateSum p (slots W) w i + r i)).mp h i (other_mem hy (exits i hi hd) (by assumption))

/-- On each of the four possible tables, choose a pair of colourings
for each distinguished slot, keeping its hue fixed and changing the
residue at a second slot. -/
def pair (W : Table) (k : ℕ) : ℕ × ℕ :=
  let pairs : List (ℕ × ℕ) :=
    if W = Forest.w4_0 then [(209,197),(209,197),(140,29),(176,53)]
    else if W = Forest.w5_0 then [(83,163),(92,172),(308,568),(212,232),(788,808)]
    else if W = Forest.w5_1 then [(14403,14467),(14412,14476),(11316,3444),(11460,3540),(15684,15636)]
    else [(449,725),(449,725),(836,917),(836,917),(148,152)]
  pairs.getD k (0,0)

local instance (W : Table) (k : ℕ) (u : ℕ → Hue) : Decidable (Works W k u) := by
  unfold Works Meets LegalOn
  infer_instance

theorem pair_ok : ∀ b ∈ [4,5], ∀ W ∈ forests false b, ∀ k < (slots W).length,
    let u := pickHue (pair W k).1
    let v := pickHue (pair W k).2
    Works W k u ∧ Works W k v ∧
    hexHue W u k ∈ [1,topHue] ∧ hexHue W v k = hexHue W u k ∧
    ∃ j < (slots W).length, j ≠ k ∧ (hexHue W u j).val % 3 ≠ (hexHue W v j).val % 3 := by
  dsimp only
  decide +kernel

/-- At exit seven, fixed exterior hues miss at most one pattern. -/
theorem unique_hole : ∀ x ∈ [1,topHue], ∀ t ∈ [1,topHue], ∀ n < 81,
    (book 7 x t).1.testBit n ≠ true → n = if x = t then 78 else 39 := by decide +kernel

theorem single (hn : p.Nodup) (hk : k < p.length) :
    gateSet p (p.getD k 0) = {k} := by
  ext j
  rw [mem_gateSet,mem_singleton]
  refine ⟨fun ⟨hj,he⟩ => ?_,by rintro rfl; exact ⟨hk,rfl⟩⟩
  rw [List.getD_eq_getElem _ _ hj,List.getD_eq_getElem _ _ hk] at he
  exact hn.getElem_inj_iff.mp he

theorem single_key (hn : p.Nodup) (hy : y ∈ p) : gateSet p y = {p.idxOf y} := by
  have hl := List.idxOf_lt_length_iff.mpr hy
  have hs := single hn hl
  rw [List.getD_eq_getElem _ _ hl,List.getElem_idxOf] at hs
  exact hs

theorem distinct {u v : ℕ → Hue} (r : ℕ → ℕ)
    (hl : p.length = (slots W).length) (hn : p.Nodup)
    (hp : ∀ i ∈ p, i ∈ [5,7,8,9,10]) (hk : gateSet p 7 = {k})
    (h : ∃ j < (slots W).length, j ≠ k ∧ (hexHue W u j).val % 3 ≠ (hexHue W v j).val % 3) :
    code p W 7 r u ≠ code p W 7 r v := by
  intro he
  have eq (i : ℕ) (hi : i ∈ others 7) :
      (gateSum p (slots W) u i + r i) % 3 = (gateSum p (slots W) v i + r i) % 3 := by
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hi
    rw [project_digit (fun a => gateSum p (slots W) u a + r a) _ j hj,
      project_digit (fun a => gateSum p (slots W) v a + r a) _ j hj]
    unfold code at he
    rw [he]
  obtain ⟨j,hj,hne,hd⟩ := h
  have hj' : j < p.length := hl.symm ▸ hj
  have hg : p.getD j 0 ≠ 7 := fun e => hne (mem_singleton.mp (hk ▸ mem_gateSet.mpr ⟨hj',e⟩))
  have hm := eq _ (other_mem (by decide : 7 ∈ [7,8]) (hp _ (gate_getD_mem hj')) hg)
  rw [gateSum,gateSum,single hn hj',sum_singleton,sum_singleton] at hm
  unfold hexHue at hd
  omega

theorem seven {b : ℕ} (r : ℕ → ℕ) (hw : W ∈ forests false b)
    (hb : b ∈ [4,5]) (hl : p.length = (slots W).length) (hn : p.Nodup)
    (hp : ∀ i ∈ p, i ∈ [5,7,8,9,10]) (hy : 7 ∈ p) (hx : x ∈ [1,topHue]) :
    Reply start41 W p 7 {x} r := by
  have hk := single_key hn hy
  have hk' : p.idxOf 7 < (slots W).length := hl ▸ List.idxOf_lt_length_iff.mpr hy
  obtain ⟨hu,hv,ht,he,hd⟩ := pair_ok b hb W hw _ hk'
  have ans {w : ℕ → Hue} := answer (w := w) r hl hp (by decide : 7 ∈ [7,8]) hk hx ht
  by_contra no
  have hole (w : ℕ → Hue) (h : Works W (p.idxOf 7) w)
      (hw : hexHue W w (p.idxOf 7) = hexHue W (pickHue (pair W (p.idxOf 7)).1) (p.idxOf 7)) :=
    unique_hole x hx _ ht (code p W 7 r w)
      (project_lt _ (others 7)) (fun ha => no (ans h hw ha))
  exact distinct r hl hn hp hk hd ((hole _ hu rfl).trans (hole _ hv he).symm)

/-- For exit eight the four-slot table suffices. The three choices
at the marked slot cover all 81 residue patterns in every wiring. -/
def third (i : ℕ) : List ℕ :=
  if i < 2 then [209,197,229] else if i = 2 then [140,29,46] else [176,53,58]

def unpack (n i : ℕ) := n / 3 ^ ((others 8).idxOf i) % 3

theorem all_eight : ∀ p ∈ ([5,8,9,10] : List ℕ).permutations', ∀ x ∈ [1,topHue], ∀ n < 81,
    ∃ u ∈ third (p.idxOf 8),
      (book 8 x (hexHue Forest.w4_0 (pickHue u) (p.idxOf 8))).1.testBit
        (code p Forest.w4_0 8 (unpack n) (pickHue u)) = true := by
  decide +kernel

theorem third_ok : ∀ k < (slots Forest.w4_0).length, ∀ u ∈ third k,
    Works Forest.w4_0 k (pickHue u) ∧ hexHue Forest.w4_0 (pickHue u) k ∈ [1,topHue] := by
  decide +kernel

theorem trit_congr {f g : ℕ → ℕ} (p : List ℕ) (h : ∀ i ∈ p, f i % 3 = g i % 3) :
    project f p = project g p := by
  induction p with
  | nil => rfl
  | cons i l ih =>
    rw [project,project,h _ List.mem_cons_self,ih (fun _ hi => h _ (List.mem_cons_of_mem _ hi))]

theorem code_unpack (p : List ℕ) (w : ℕ → Hue) (r : ℕ → ℕ) :
    code p Forest.w4_0 8 (unpack (project r (others 8))) w = code p Forest.w4_0 8 r w := by
  unfold code
  refine trit_congr _ fun i hi => ?_
  have hd := project_digit r _ _ (List.idxOf_lt_length_iff.mpr hi)
  rw [List.getElem_idxOf] at hd
  rw [unpack,← hd,Nat.add_mod_mod]

theorem eight (r : ℕ → ℕ)
    (hl : p.length = (slots Forest.w4_0).length) (hn : p.Nodup)
    (hp : ∀ i ∈ p, i ∈ [5,7,8,9,10]) (hy : 8 ∈ p) (h7 : 7 ∉ p) (hx : x ∈ [1,topHue]) :
    Reply start41 Forest.w4_0 p 8 {x} r := by
  have hsub : p.toFinset ⊆ ([5,8,9,10] : List ℕ).toFinset := by
    intro i hi
    rw [List.mem_toFinset] at hi ⊢
    have hne : i ≠ 7 := by rintro rfl; exact h7 hi
    exact (by decide : ∀ i ∈ [5,7,8,9,10], i ≠ 7 → i ∈ [5,8,9,10]) _ (hp i hi) hne
  have hs := eq_of_subset_of_card_le hsub (by rw [List.toFinset_card_of_nodup hn,hl]; decide)
  have hm : p ∈ ([5,8,9,10] : List ℕ).permutations' := by
    refine List.mem_permutations'.mpr ((List.perm_ext_iff_of_nodup hn (by decide)).mpr ?_)
    intro i
    rw [← List.mem_toFinset,hs,List.mem_toFinset]
  have hk : p.idxOf 8 < (slots Forest.w4_0).length := hl ▸ List.idxOf_lt_length_iff.mpr hy
  obtain ⟨u,hu,hit⟩ := all_eight _ hm x hx (project r (others 8)) (project_lt _ (others 8))
  rw [code_unpack] at hit
  obtain ⟨hw,ht⟩ := third_ok _ hk _ hu
  exact answer r hl hp (by decide) (single_key hn hy) hx ht hw rfl hit

end Ridge

theorem reply41 {W : Table} {p : List ℕ} {b y : ℕ} {x : Hue} (r : ℕ → ℕ)
    (hw : W ∈ forests false b) (hb : b = 4 ∨ b = 5) (hl : p.length = (OS.slots W).length)
    (hn : p.Nodup) (hp : ∀ i ∈ p, i ∈ [5,7,8,9,10])
    (hy : y ∈ p ∧ (y = 7 ∨ y = 8 ∧ b = 4 ∧ 7 ∉ p)) (hx : x = 1 ∨ x = topHue) :
    Reply start41 W p y {x} r := by
  have h : x ∈ [1,topHue] := by simpa using hx
  obtain ⟨hy,rfl | ⟨rfl,rfl,h7⟩⟩ := hy
  · exact Ridge.seven r hw (by simpa using hb) hl hn hp hy h
  have hs : W = Forest.w4_0 := by simpa [forests,Forest.b4] using hw
  subst W
  exact Ridge.eight r hl hn hp hy h7 h

end Chroma.Short
end

/- SplitRest -/
section
namespace Chroma.Frame
open Finset Short
variable {V : Type} [DecidableEq V] {G : Frame V} {S B : Finset V} {s : Table}

theorem High.primary_cases (h : G.High) (hr : s ∈ primary) (hs : S ⊆ G.verts)
    (hm : (G.restrict S).Has s) (hf : s = start6 → ¬ G.HasCircuit 4) :
    ((G.restrict (G.verts \ S)).Linked 1 ∧
      ∃ t ∈ Short.forests (s == start6) (OS.slots s).length, (G.restrict (G.verts \ S)).Has t) ∨
    (∃ B, G.SplitBad S B s ∧ ∃ t ∈ Short.forests (s == start6) (G.cross B),
      (G.restrict B).Has t) := by
  have hb := h.standard_obstructed s (List.mem_append.mpr (.inr hr)) S hs hm
  by_cases hl : (G.restrict (G.verts \ S)).Linked 1
  · refine .inl ⟨hl,?_⟩
    obtain ⟨hw,hd,hc⟩ := primary_size s hr
    have hn := hm.verts_card
    rw [G.restrict_verts hs] at hn
    have hu : G.verts \ S ⊂ G.verts := by
      refine ⟨sdiff_subset,fun e => ?_⟩
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
      exact (mem_sdiff.mp (e (hs hx))).2 hx
    have hg := (hm.holes hw).trans hd
    rw [G.holes_restrict hs,h.cubic.boundary hs] at hg
    have eq : (G.restrict (G.verts \ S)).holes = (OS.slots s).length := by
      rw [G.holes_restrict hu.1,h.cubic.boundary hu.1,G.cross_compl hs,hg]
    rw [← eq]
    apply h.forests hu hl hb
    · split
      · omega
      next e =>
        have hn' : s ≠ start6 := by simpa using e
        rcases hc with hc|hc|hc
        · omega
        · omega
        exact (hn' hc.1).elim
    exact fun e => hf (beq_iff_eq.mp e)
  obtain ⟨B,p⟩ := h.split_bad hr hs hm hl hb
  exact .inr ⟨B,p,p.forests h hf⟩

end Chroma.Frame
end

/- CableFacts -/
section
namespace Chroma.Short
open Finset OS

variable {V : Type} {G : Frame V} {R W : Table} {f g : ℕ → V}
    {p l m : List ℕ} {B : Finset V}

theorem Cable.in_range (h : Cable G R W f g p) {i : ℕ} (hi : i < p.length) :
    p.getD i 0 < R.length := h.right.far_lt _ (h.len ▸ hi)

theorem Cable.neighbour (h : Cable G R W f g p) {i : ℕ} (hi : i < p.length) :
    g ((slots W).getD i 0) ∈ G.nb (f (p.getD i 0)) :=
  (h.left.edges _ (h.in_range hi) _ (h.left.far_lt _ hi)).mpr
    ⟨i,mem_gateSet.mpr ⟨hi,rfl⟩,rfl⟩

variable [DecidableEq V]

theorem Facing.inter_models (h : Facing G R W f g l m)
    (mw : (G.restrict B).Models W g) {i : ℕ} (hi : i < R.length) :
    G.nb (f i) ∩ B = (gateSet l i).image (fun k => g (m.getD k 0)) := by
  have he := h.inter hi (Subset.refl (range W.length))
  rw [← mw.verts,show (G.restrict B).verts = G.verts ∩ B from rfl,
    ← inter_assoc,inter_eq_left.mpr (G.nb_sub _),
    filter_true_of_mem (fun k hk => mem_range.mpr (h.index_lt hk))] at he
  exact he

theorem Cable.count (h : Cable G R W f g p) (mw : (G.restrict B).Models W g)
    {i : ℕ} (hi : i < R.length) :
    (G.nb (f i) ∩ B).card = p.count i := by
  rw [h.left.inter_models mw hi,card_image_of_injOn (h.left.real_inj mw i),gateSet_card]

end Chroma.Short
end

/- UniformProof -/
section
namespace Chroma.Survey

def Bounded (extra : Bool) (a : Name) := Uniform extra a ∧ a.root < limit extra

namespace Contact

variable {extra tri : Bool} {r : ℕ} {a b : Name}

theorem ok_distance {n g d : ℕ} {hit : Bool} (h : BaseOK n g d hit) :
    distanceOK n g d hit = true := by
  cases hit <;> simpa [distanceOK,BaseOK,and_assoc] using h

theorem ok_divert {n d : ℕ} {hit : Bool} (h : ReturnOK n a b d hit) :
    divert n a b d hit = true := by
  unfold divert
  dsimp only
  simp only [Bool.or_eq_true,beq_iff_eq]
  by_cases hs : a.kind.shift = 0
  · exact Or.inl (Or.inl hs)
  by_cases hg : Nat.dist a.root (b.root + a.kind.shift) = 0
  · exact Or.inl (Or.inr hg)
  exact Or.inr (ok_distance (h hs hg))

theorem ok_pair (h : Fit extra a b r tri) : pairOK extra a b r tri = true := by
  unfold Fit at h
  unfold pairOK
  by_cases hr : a.root = b.root
  · simpa [hr,and_assoc] using h
  rw [ite_eq_right hr] at h ⊢
  dsimp only at h ⊢
  obtain ⟨g,d,u,v⟩ := h
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨⟨?_,ok_distance d⟩,ok_divert u⟩,ok_divert v⟩
  split
  · next ht =>
    rw [ite_eq_left ht] at g
    simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
    omega
  · next hf =>
    rw [ite_eq_right hf] at g
    simp only [Bool.or_eq_true,bne_iff_ne]
    tauto

def translate (o : ℕ) (a : Name) : Name := ⟨a.root+o,a.kind⟩

theorem fit_translate (o : ℕ) (h : Fit extra a b r tri) :
    Fit extra (translate o a) (translate o b) r tri := by
  have e (x y d : ℕ) : Nat.dist (x+o) (y+o+d) = Nat.dist x (y+d) := by
    unfold Nat.dist
    omega
  have z (x y : ℕ) : Nat.dist (x+o) (y+o) = Nat.dist x y := by
    unfold Nat.dist
    omega
  simpa only [Fit,ReturnOK,Name.height,translate,Nat.add_right_cancel_iff,e,z] using h

theorem person_exists {c : Role} (h : Role.allowed extra c) :
    ∃ w < 4, person extra w = c := by
  cases extra <;> simp [Role.allowed] at h
  all_goals
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨2,by decide,rfl⟩
    · exact ⟨3,by decide,rfl⟩

theorem standard_covers (extra : Bool) : Covers (standard extra) (Bounded extra) (Fit extra) := by
  constructor
  · rintro a ⟨h,h'⟩
    obtain ⟨w,hw,ha⟩ := person_exists h
    refine ⟨4*a.root+w,show 4*a.root+w < 4*limit extra by omega,?_⟩
    change letter extra _ = _
    rw [letter,show (4*a.root+w)/4 = a.root by omega,show (4*a.root+w) % 4 = w by omega,ha]
  · intro i hi j hj r _ tri hp
    change i < 4*limit extra at hi
    change j < 4*limit extra at hj
    change Fit extra (letter extra i) (letter extra j) r tri at hp
    have hl : limit extra ≤ 15 := by cases extra <;> decide
    let o := 14-i/4
    have ho : i/4+o = 14 := by unfold o; omega
    have hs : 4*o+j < 116 := by omega
    have ht := fit_translate o hp
    have x : translate o (letter extra i) = ⟨14,person extra (i % 4)⟩ := by
      simp [translate,letter,ho]
    have y : translate o (letter extra j) = letter extra (4*o+j) := by
      simp only [translate,letter,show (4*o+j)/4 = j/4+o by omega,show (4*o+j) % 4 = j % 4 by omega]
    rw [x,y] at ht
    apply low_bit hj
    rw [Nat.testBit_shiftRight,force_eq,force_eq]
    apply joinBits_bit hs
    simp [ok_pair ht,Nat.one_shiftLeft,Nat.testBit_two_pow]
    rfl

def goals (a b c : Name) : Bool :=
  (a == ⟨0,.tail⟩ && b == ⟨7,.mid⟩ && c == ⟨8,.mid⟩) ||
  (a == ⟨8,.tail⟩ && b == ⟨0,.mid⟩ && c == ⟨1,.mid⟩)

def startsAtZero (T : Table) (m : Mark) : Bool :=
  (T.read m.a).root == 0 || (T.read m.b).root == 0

def edgeOrder (T : Table) (m n : Mark) : Bool :=
  m.w == 0 && n.w == 1 &&
    (goals (T.read m.a) (T.read n.a) (T.read n.b) ||
     goals (T.read m.a) (T.read n.b) (T.read n.a))

def edgeCheck (extra : Bool) (T : Table) : Bool :=
  (edges T).all fun p =>
    !(startsAtZero T p.1 || startsAtZero T p.2) ||
    (extra && (edgeOrder T p.1 p.2 || edgeOrder T p.2 p.1))

variable {K : Name → Prop} {P : Accept} {T : Table} {m n : Mark} {e : ℕ → ℕ} {f : Columns} {i j : ℕ}

theorem starts_zero (h : Shows T m e f i) (he : e i ≤ 1)
    (hz : ∃ t ≤ e i, (f i t).root = 0) : startsAtZero T m = true := by
  obtain ⟨t,ht,hz⟩ := hz
  rw [startsAtZero,Bool.or_eq_true,beq_iff_eq,beq_iff_eq,h.2.1,h.2.2]
  rcases (show t = 0 ∨ t = e i by omega) with ht' | ht' <;> rw [ht'] at hz
  · exact Or.inl hz
  · exact Or.inr hz

theorem goals_ok {c : Name} (h : goals a b c = true) :
    (a = ⟨0,.tail⟩ ∧ b = ⟨7,.mid⟩ ∧ c = ⟨8,.mid⟩) ∨
    (a = ⟨8,.tail⟩ ∧ b = ⟨0,.mid⟩ ∧ c = ⟨1,.mid⟩) := by
  simpa only [goals,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,and_assoc] using h

theorem order_ok (h : Shows T m e f i) (k : Shows T n e f j) (hp : edgeOrder T m n = true) :
    e i = 0 ∧ e j = 1 ∧ ∃ t < 2,
      ((f i 0 = ⟨0,.tail⟩ ∧ f j t = ⟨7,.mid⟩ ∧ f j (1-t) = ⟨8,.mid⟩) ∨
       (f i 0 = ⟨8,.tail⟩ ∧ f j t = ⟨0,.mid⟩ ∧ f j (1-t) = ⟨1,.mid⟩)) := by
  rw [edgeOrder,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,beq_iff_eq,
    h.1,k.1,h.2.1,k.2.1,k.2.2,Bool.or_eq_true] at hp
  obtain ⟨⟨hi,hj⟩,h0⟩ := hp
  refine ⟨hi,hj,?_⟩
  rw [hj] at h0
  rcases h0 with h0 | h1
  · exact ⟨0,by decide,goals_ok h0⟩
  · exact ⟨1,by decide,goals_ok h1⟩

theorem edge_rule (hc : Covers T K P) (ht : edgeCheck extra T = true)
    (h : Scan K P 2 3 e f) (hz : ∃ i < 2, ∃ j ≤ e i, (f i j).root = 0) :
    extra = true ∧ ∃ i < 2, e i = 0 ∧ e (1-i) = 1 ∧ ∃ j < 2,
      ((f i 0 = ⟨0,.tail⟩ ∧ f (1-i) j = ⟨7,.mid⟩ ∧ f (1-i) (1-j) = ⟨8,.mid⟩) ∨
       (f i 0 = ⟨8,.tail⟩ ∧ f (1-i) j = ⟨0,.mid⟩ ∧ f (1-i) (1-j) = ⟨1,.mid⟩)) := by
  obtain ⟨p,hp,h0,h1⟩ := mem_edges hc h
  have hz' : (startsAtZero T p.1 || startsAtZero T p.2) = true := by
    obtain ⟨i,hi,hz⟩ := hz
    rw [Bool.or_eq_true]
    interval_cases i
    · exact Or.inl (starts_zero h0 (h.width 0 (by decide)) hz)
    · exact Or.inr (starts_zero h1 (h.width 1 (by decide)) hz)
  have hw := List.all_eq_true.mp ht p hp
  simp only [hz',Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true] at hw
  refine ⟨hw.1,?_⟩
  rcases hw.2 with hm|hn
  · exact ⟨0,by decide,order_ok h0 h1 hm⟩
  · exact ⟨1,by decide,order_ok h1 h0 hn⟩

end Contact
end Chroma.Survey
end

/- UniformPivotBase -/
section
namespace Chroma.Survey.Contact.Pivot

def wide (extra : Bool) : Table where
  n := 116
  read := letter extra
  row i r tri :=
    let w := force (fun d => force (middleRow extra tri d) (i % 4)) r
    ((w <<< (4*(i/4))) >>> 56) % (1 <<< 116)

def roots : List ℕ := [56,57,58,59]

def first (T : Table) : List Mark :=
  roots.flatMap fun i =>
    ⟨0,i,i⟩ :: ((bits T.n (T.row i 0 false)).map fun j => ⟨1,i,j⟩)

def anchored (T : Table) (q n : ℕ) : Bool :=
  (first T).all fun m => walk T q n [m] (advance T q (start T) m)

variable {extra : Bool} {e : ℕ → ℕ} {f : Columns} {k q : ℕ}

def broad (extra : Bool) (a : Name) : Prop := Uniform extra a ∧ a.root < 29

theorem height_four (a : Name) : a.height ≤ 4 := by
  unfold Name.height
  cases a.kind <;> decide

theorem gap {a b : Name} {r : ℕ} {tri : Bool} (hr : r ≤ 6) (h : Fit extra a b r tri) :
    Nat.dist a.root b.root ≤ 14 := by
  unfold Fit at h
  split at h
  · next he => simp [he]
  · have ht := h.2.1.1
    have := height_four a
    have := height_four b
    omega

theorem drop_translate {o r : ℕ} {a b : Name} {tri : Bool}
    (h : Fit extra (translate o a) (translate o b) r tri) : Fit extra a b r tri := by
  have e' (x y d : ℕ) : Nat.dist (x+o) (y+o+d) = Nat.dist x (y+d) := by
    unfold Nat.dist
    omega
  have z (x y : ℕ) : Nat.dist (x+o) (y+o) = Nat.dist x y := by
    unfold Nat.dist
    omega
  simpa only [Fit,ReturnOK,Name.height,translate,Nat.add_right_cancel_iff,e',z] using h

theorem covers (extra : Bool) : Covers (wide extra) (broad extra) (Fit extra) := by
  constructor
  · rintro a ⟨h,h'⟩
    obtain ⟨w,hw,ha⟩ := person_exists h
    refine ⟨4*a.root+w,show 4*a.root+w < 116 by omega,?_⟩
    change letter extra _ = _
    rw [letter,show (4*a.root+w)/4 = a.root by omega,show (4*a.root+w) % 4 = w by omega,ha]
  · intro i _ j hj r hr tri hp
    change Fit extra (letter extra i) (letter extra j) r tri at hp
    have hg := gap hr hp
    change Nat.dist (i/4) (j/4) ≤ 14 at hg
    unfold Nat.dist at hg
    let k := 56+j-4*(i/4)
    have hk : k < 116 := by unfold k; omega
    have ht := fit_translate 14 hp
    have x : translate 14 (letter extra i) = translate (i/4) ⟨14,person extra (i % 4)⟩ := by
      simp [translate,letter,Nat.add_comm]
    have y : translate 14 (letter extra j) = translate (i/4) (letter extra k) := by
      simp only [translate,letter,show k/4+i/4 = j/4+14 by unfold k; omega,
        show k % 4 = j % 4 by unfold k; omega]
    rw [x,y] at ht
    apply low_bit hj
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftLeft,Bool.and_eq_true]
    refine ⟨decide_eq_true (by omega),?_⟩
    rw [force_eq,force_eq]
    apply joinBits_bit hk
    simp [ok_pair (drop_translate ht),Nat.one_shiftLeft,Nat.testBit_two_pow]
    rfl

def liftAll (f : Columns) : Columns :=
  fun i j => translate (14-(f 0 0).root) (f i j)

theorem raised (h : Scan (Bounded extra) (Fit extra) k q e f) (hk : 0 < k) :
    Scan (broad extra) (Fit extra) k q e (liftAll f) ∧ ((liftAll f) 0 0).root = 14 := by
  have lim : limit extra ≤ 15 := by cases extra <;> decide
  have a0 := (h.legal 0 hk 0 (Nat.zero_le _)).2
  refine ⟨⟨h.width,?_,?_,?_⟩,?_⟩
  · intro i hi j hj
    obtain ⟨hu,hb⟩ := h.legal i hi j hj
    refine ⟨hu,?_⟩
    simp only [liftAll,translate]
    omega
  · exact fun i hi he => fit_translate _ (h.fork i hi he)
  · intro i hi j hj hij u hu v hv
    have hs := h.path i hi j hj hij u hu v hv
    exact ⟨fit_translate _ hs.1,fun hq => fit_translate _ (hs.2 hq)⟩
  · simp only [liftAll,translate]
    omega

theorem lower (h : Echo e (liftAll f)) : Echo e f := by
  obtain ⟨w,i,hi,ha,hb,hc,hd⟩ := h
  have inj (o : ℕ) (a b : Name) (he : translate o a = translate o b) : a = b := by
    cases a; cases b
    simpa [translate] using he
  exact ⟨w,i,hi,inj _ _ _ ha,inj _ _ _ hb,hc,hd⟩

theorem first_mem {m : ℕ → Mark} (h : Scan (broad extra) (Fit extra) k q e f)
    (hk : 0 < k) (hw : Written (wide extra) k e f m) (hz : (f 0 0).root = 14) :
    m 0 ∈ first (wide extra) := by
  obtain ⟨w,ha,hb⟩ := hw.shows 0 hk
  have hr : (m 0).a/4 = 14 := by
    change ((wide extra).read (m 0).a).root = 14
    rw [ha,hz]
  refine List.mem_flatMap.mpr ⟨(m 0).a,by simp [roots]; omega,?_⟩
  rw [List.mem_cons]
  rcases Nat.eq_zero_or_pos (e 0) with h0|h1
  · exact Or.inl (mark_eq (w.trans h0).symm rfl (hw.direct _ hk h0).symm).symm
  · have he : e 0 = 1 := by have := h.width 0 hk; omega
    have hs := h.fork 0 hk he
    rw [he] at hb
    rw [← ha,← hb] at hs
    have step := (covers extra).step _ (hw.first _ hk) _ (hw.last _ hk) 0 (by decide) false hs
    exact Or.inr (List.mem_map.mpr ⟨(m 0).b,bits_mem (low_lt _ _) step,
      mark_eq (w.trans he).symm rfl rfl⟩)

end Chroma.Survey.Contact.Pivot
end

/- UniformPivot -/
section
namespace Chroma.Survey
open Contact Contact.Pivot

variable {extra : Bool} {a b c : Name} {e : ℕ → ℕ} {f : Columns}

theorem uniform_single (h : Single (Bounded extra) (Fit extra) a b c) : False := by
  apply Contact.single (standard_covers extra) _ h
  cases extra <;> decide +kernel

theorem uniform_five (h : Scan (Bounded extra) (Fit extra) 4 5 e f) : False := by
  have ht : anchored (Chroma.Survey.Contact.Pivot.wide extra) 5 3 = true := by cases extra <;> decide +kernel
  obtain ⟨g,hz⟩ := raised h (by decide)
  have hc := covers extra
  obtain ⟨m,hw⟩ := write_marks hc g
  have s1 := advance_live hc g hw (by decide) (by decide) (by decide : 0 < 4)
    (initial g hw (by decide))
  have t1 := List.all_eq_true.mp ht (m 0) (first_mem g (by decide) hw hz)
  have st := walk_step hc g hw (by decide) (by decide)
  obtain ⟨s2,t2⟩ := st (by decide) s1 t1
  obtain ⟨s3,t3⟩ := st (by decide) s2 t2
  obtain ⟨_,t4⟩ := st (by decide) s3 t3
  simp only [walk,finalCheck] at t4
  contradiction

theorem uniform_echo (h : Scan (Bounded extra) (Fit extra) 5 0 e f) : Echo e f := by
  have ht : anchored (Chroma.Survey.Contact.Pivot.wide extra) 0 4 = true := by cases extra <;> decide +kernel
  obtain ⟨g,hz⟩ := raised h (by decide)
  have hc := covers extra
  obtain ⟨m,hw⟩ := write_marks hc g
  have s1 := advance_live hc g hw (by decide) (by decide) (by decide : 0 < 5)
    (initial g hw (by decide))
  have t1 := List.all_eq_true.mp ht (m 0) (first_mem g (by decide) hw hz)
  have st := walk_step hc g hw (by decide) (by decide)
  obtain ⟨s2,t2⟩ := st (by decide) s1 t1
  obtain ⟨s3,t3⟩ := st (by decide) s2 t2
  obtain ⟨s4,t4⟩ := st (by decide) s3 t3
  obtain ⟨_,t5⟩ := st (by decide) s4 t4
  simp only [walk,finalCheck,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at t5
  obtain ⟨⟨⟨⟨⟨w0,w1⟩,w2⟩,w3⟩,w4⟩,hr⟩ := t5
  apply lower
  constructor
  · intro j hj
    rw [← (hw.shows j hj).1]
    interval_cases j <;> assumption
  · rcases hr with h0 | h1
    · exact ⟨0,by decide,echo_run hw (by decide) h0⟩
    · exact ⟨1,by decide,echo_run hw (by decide) h1⟩

theorem uniform_three (h : Scan (Bounded extra) (Fit extra) 2 3 e f)
    (hz : ∃ i < 2, ∃ j ≤ e i, (f i j).root = 0) :
    extra = true ∧ ∃ i < 2, e i = 0 ∧ e (1-i) = 1 ∧ ∃ j < 2,
      ((f i 0 = ⟨0,.tail⟩ ∧ f (1-i) j = ⟨7,.mid⟩ ∧ f (1-i) (1-j) = ⟨8,.mid⟩) ∨
       (f i 0 = ⟨8,.tail⟩ ∧ f (1-i) j = ⟨0,.mid⟩ ∧ f (1-i) (1-j) = ⟨1,.mid⟩)) := by
  apply edge_rule (standard_covers extra) _ h hz
  cases extra <;> decide +kernel

end Chroma.Survey
end

/- FourTrails -/
section
namespace Chroma.Frame
open Finset OS
variable {V : Type} [DecidableEq V] {G : Frame V}
  {A B C D : Finset V} {a b c d e f g h : V} {t u m n : ℕ}

/-- Join two disjoint simple paths by an edge, counting both its ends. -/
theorem TrailIn.link (p : G.TrailIn A a b t) (q : G.TrailIn B c d u)
    (bc : c ∈ G.nb b) (ab : Disjoint A B) : G.TrailIn (A ∪ B) a d (t+u+1) := by
  obtain ⟨v,vl,vr,vm,vi,ve⟩ := p
  obtain ⟨w,wl,wr,wm,wi,we⟩ := q
  let z (i : ℕ) := if i ≤ t then v i else w (i-(t+1))
  have left (i : ℕ) (hi : i ≤ t) : z i = v i := ite_eq_left hi
  have right (i : ℕ) (hi : t < i) : z i = w (i-(t+1)) := ite_eq_right (not_le.mpr hi)
  have ne (i j : ℕ) (hi : i ≤ t) (hj : j ≤ u) : v i ≠ w j :=
    fun h => disjoint_left.mp ab (vm i hi) (h.symm ▸ wm j hj)
  refine ⟨z,(left 0 (Nat.zero_le _)).trans vl,?_,?_,?_,?_⟩
  · rw [right _ (by omega),show t+u+1-(t+1) = u by omega,wr]
  · intro i hi
    by_cases l : i ≤ t
    · rw [left _ l]
      exact mem_union_left _ (vm i l)
    rw [right _ (by omega)]
    exact mem_union_right _ (wm _ (by omega))
  · intro i hi j hj he
    by_cases l : i ≤ t
    · rw [left _ l] at he
      by_cases r : j ≤ t
      · rw [left _ r] at he
        exact vi i l j r he
      rw [right _ (by omega)] at he
      exact (ne _ _ l (by omega) he).elim
    rw [right _ (by omega)] at he
    by_cases r : j ≤ t
    · rw [left _ r] at he
      exact (ne _ _ r (by omega) he.symm).elim
    rw [right _ (by omega)] at he
    have := wi _ (by omega) _ (by omega) he
    omega
  intro i hi
  rcases lt_trichotomy i t with l|rfl|r
  · rw [left _ l,left _ l.le]
    exact ve i l
  · rw [right (i+1) (Nat.lt_succ_self _),Nat.sub_self,wl,left _ le_rfl,vr]
    exact bc
  rw [right (i+1) (by omega),right _ r,show i+1-(t+1) = i-(t+1)+1 by omega]
  exact we _ (by omega)

omit [DecidableEq V] in
theorem TrailIn.close (p : G.TrailIn A a b t) (ba : a ∈ G.nb b) (ht : 2 ≤ t) :
    G.HasCircuit (t+1) := by
  obtain ⟨v,l,r,_,inj,edge⟩ := p
  refine ⟨v,by omega,fun i hi j hj => inj _ (Nat.le_of_lt_succ (mem_range.mp hi))
    _ (Nat.le_of_lt_succ (mem_range.mp hj)),?_⟩
  intro i hi
  rw [roll]
  split
  · exact edge i (by omega)
  rw [show i = t by omega,l,r]
  exact ba

/-- The four paths may independently have length zero. -/
theorem TrailIn.four (p : G.TrailIn A a b t) (q : G.TrailIn B c d u)
    (r : G.TrailIn C e f m) (s : G.TrailIn D g h n)
    (bc : c ∈ G.nb b) (de : e ∈ G.nb d) (fg : g ∈ G.nb f) (ha : a ∈ G.nb h)
    (ab : Disjoint A B) (ac : Disjoint A C) (ad : Disjoint A D)
    (bc' : Disjoint B C) (bd : Disjoint B D) (cd : Disjoint C D) :
    G.HasCircuit (t+u+m+n+4) := by
  have sep : Disjoint (A ∪ B) (C ∪ D) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨ac,ad⟩,
      disjoint_union_right.mpr ⟨bc',bd⟩⟩
  have z := (p.link q bc ab).link (r.link s fg cd) de sep
  rw [show t+u+m+n+4 = (t+u+1)+(m+n+1)+1+1 by omega]
  exact z.close ha (by omega)

end Chroma.Frame
end

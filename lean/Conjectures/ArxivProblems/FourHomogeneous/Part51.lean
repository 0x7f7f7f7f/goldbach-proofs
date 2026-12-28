import Conjectures.ArxivProblems.FourHomogeneous.Part06
import Conjectures.ArxivProblems.FourHomogeneous.Part10
import Conjectures.ArxivProblems.FourHomogeneous.Part15
import Conjectures.ArxivProblems.FourHomogeneous.Part29
import Conjectures.ArxivProblems.FourHomogeneous.Part31
import Conjectures.ArxivProblems.FourHomogeneous.Part33
import Conjectures.ArxivProblems.FourHomogeneous.Part36
import Conjectures.ArxivProblems.FourHomogeneous.Part38
import Conjectures.ArxivProblems.FourHomogeneous.Part40
import Conjectures.ArxivProblems.FourHomogeneous.Part43
import Conjectures.ArxivProblems.FourHomogeneous.Part44
import Conjectures.ArxivProblems.FourHomogeneous.Part46
import Conjectures.ArxivProblems.FourHomogeneous.Part47
import Conjectures.ArxivProblems.FourHomogeneous.Part48
import Conjectures.ArxivProblems.FourHomogeneous.Part49
import Conjectures.ArxivProblems.FourHomogeneous.Part50

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- CageDuoMirror -/
section
namespace Chroma.Ten.CageDuo
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {f : ℕ × ℕ → V}
  {v v' : ℕ → V} {S : Finset V} {b b' e e' X Y p l r : V}
  {i j k m : ℕ}

/-- Identify the unique neighbour off the core without assuming that the
two copies of the cage (which have different depths at 10 and 12) agree. -/
private structure Joint (G : Frame V) (p l r X : V) : Prop where
  left : l ∈ G.nb p
  right : r ∈ G.nb p
  tip : X ∈ G.nb p
  apart : l ≠ r
  offLeft : X ≠ l
  offRight : X ≠ r

private theorem align (hc : G.Cubic) (h : Joint G p l r X) (h' : Joint G p r l Y) : X = Y := by
  have mr := mem_erase.mpr (show r ≠ l ∧ r ∈ G.nb p from ⟨h.apart.symm,h.right⟩)
  have bound : (((G.nb p).erase l).erase r).card ≤ 1 := by
    rw [card_erase_of_mem mr,card_erase_of_mem h.left,hc p (G.src h.left)]
  exact card_le_one_iff.mp bound
    (mem_erase.mpr ⟨h.offRight,mem_erase.mpr ⟨h.offLeft,h.tip⟩⟩)
    (mem_erase.mpr ⟨h'.offLeft,mem_erase.mpr ⟨h'.offRight,h'.tip⟩⟩)

private theorem coord (hi : i < F9.rows.length) (hj : j < F9.width i) :
    (i,j) ∈ F9.cells := by simp [Core.cells,hi,hj]

private theorem row (z : Cage G F9 S f) (hv : ∀ i < F9.rows.length, f (i,0) = v i)
    (i j k : ℕ) (hi : i < F9.rows.length) (hj : j < F9.rows.length) (hk : k < F9.rows.length)
    (hw : 1 < F9.width i) (ne : j ≠ k)
    (left : j ∈ typed F9.rows i) (right : k ∈ typed F9.rows i) :
    Joint G (v i) (v j) (v k) (f (i,1)) := by
  have base {m : ℕ} (h : m < F9.rows.length) : (m,0) ∈ F9.cells :=
    coord h (by unfold Core.width; split_ifs <;> decide)
  have atRoot {a : ℕ × ℕ} (h : a ∈ F9.inner i 0) : f a ∈ G.nb (f (i,0)) := by
    have m : f a ∈ G.nb (f (i,0)) ∩ S := by
      rw [z.adj i hi 0 (by omega)]
      exact mem_image_of_mem _ h
    exact (mem_inter.mp m).1
  have step {m} (h : m ∈ typed F9.rows i) : f (m,0) ∈ G.nb (f (i,0)) := by
    apply atRoot
    rw [Core.inner,ite_eq_left rfl]
    exact mem_union_left _ (mem_image_of_mem (fun n => (n,0)) h)
  rw [← hv _ hi,← hv _ hj,← hv _ hk]
  refine ⟨step left,step right,atRoot (by simp [Core.inner,hw]),?_,?_,?_⟩
  · exact fun eq => ne (congrArg Prod.fst (z.inj (base hj) (base hk) eq))
  · exact fun eq => Nat.one_ne_zero (congrArg Prod.snd (z.inj (coord hi hw) (base hj) eq))
  exact fun eq => Nat.one_ne_zero (congrArg Prod.snd (z.inj (coord hi hw) (base hk) eq))

private theorem joints (z : Cage G F9 S f) (hv : ∀ i < F9.rows.length, f (i,0) = v i) :
    Joint G (v 5) (v 4) (v 6) (f (5,1)) ∧ Joint G (v 6) (v 5) (v 7) (f (6,1)) ∧
    Joint G (v 11) (v 10) (v 12) (f (11,1)) := by
  refine ⟨row z hv 5 4 6 ?_ ?_ ?_ ?_ ?_ ?_ ?_,row z hv 6 5 7 ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    row z hv 11 10 12 ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> decide

/-- The two paths toward the common tip need not have disjoint interiors.
If they meet early, truncate them at a shared vertex. -/
private theorem meet (be : e ∈ G.nb b) (ey : Y ∈ G.nb e)
    (be' : e' ∈ G.nb b') (ey' : Y ∈ G.nb e') (by₁ : b ≠ Y) (by₂ : b' ≠ Y) :
    ∃ t ≤ 4, G.TrailIn ({b,e} ∪ {Y,e',b'}) b b' t := by
  by_cases eq : b = b'
  · subst b'
    exact ⟨0,by decide,still (by simp)⟩
  by_cases eq₁ : b = e'
  · subst e'
    exact ⟨1,by decide,one (by simp) (by simp) (G.symm be')⟩
  by_cases eq₂ : e = b'
  · subst e
    exact ⟨1,by decide,one (by simp) (by simp) be⟩
  by_cases eq₃ : e = e'
  · subst e'
    exact ⟨2,by decide,two (by simp) (by simp) (by simp) be (G.symm be') eq⟩
  have left : G.TrailIn {b,e} b e 1 := one (by simp) (by simp) be
  have right : G.TrailIn {Y,e',b'} Y b' 2 :=
    two (by simp) (by simp) (by simp) (G.symm ey') (G.symm be') by₂.symm
  have sep : Disjoint ({b,e} : Finset V) {Y,e',b'} := by
    simp only [disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton,not_or]
    exact ⟨⟨by₁,eq₁,eq⟩,G.ne ey,eq₃,eq₂⟩
  exact ⟨4,le_rfl,left.link right ey sep⟩

private theorem inside (z : Cage G F9 S f) (hv : ∀ i < F9.rows.length, f (i,0) = v i) :
    f (5,1) ∈ S ∧ v 5 ∈ S ∧ f (6,1) ∈ S ∧ v 6 ∈ S ∧ f (11,1) ∈ S := by
  rw [z.cover,← hv 5 (by decide),← hv 6 (by decide)]
  refine ⟨mem_image_of_mem f (coord ?_ ?_),mem_image_of_mem f (coord ?_ ?_),
    mem_image_of_mem f (coord ?_ ?_),mem_image_of_mem f (coord ?_ ?_),
    mem_image_of_mem f (coord ?_ ?_)⟩ <;> decide

private theorem basePath (z : Cage G F9 S f) (hv : ∀ i < F9.rows.length, f (i,0) = v i) :
    let Q := ({f (6,1),v 6} : Finset V) ∪ {v 5,f (5,1)}
    G.TrailIn Q (f (6,1)) (f (5,1)) 3 ∧ f (11,1) ∉ Q := by
  intro Q
  obtain ⟨u,w,_⟩ := joints z hv
  have card {i j k m} (hi : i < F9.rows.length) (hj : j < F9.width i)
      (hk : k < F9.rows.length) (hm : m < F9.width k) (h : i ≠ k) :
      f (i,j) ≠ f (k,m) :=
    fun eq => h (congrArg Prod.fst (z.inj (coord hi hj) (coord hk hm) eq))
  have dist : f (6,1) ≠ f (5,1) := card (by decide) (by decide) (by decide) (by decide) (by decide)
  have left : G.TrailIn {f (6,1),v 6} (f (6,1)) (v 6) 1 := one (by simp) (by simp) (G.symm w.tip)
  have right : G.TrailIn {v 5,f (5,1)} (v 5) (f (5,1)) 1 := one (by simp) (by simp) u.tip
  have sep : Disjoint ({f (6,1),v 6} : Finset V) {v 5,f (5,1)} := by
    simp only [disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton,not_or]
    exact ⟨⟨w.offLeft,dist⟩,G.ne w.left,u.offRight.symm⟩
  refine ⟨left.link right w.left sep,?_⟩
  unfold Q
  rw [← hv 6 (by decide),← hv 5 (by decide)]
  simp only [mem_union,mem_insert,mem_singleton,not_or]
  refine ⟨⟨card ?_ ?_ ?_ ?_ ?_,card ?_ ?_ ?_ ?_ ?_⟩,card ?_ ?_ ?_ ?_ ?_,card ?_ ?_ ?_ ?_ ?_⟩ <;>
    decide

/-- The reflected copy interchanges 5 and 6 while keeping 11 fixed.
The two surviving paths meet at or before the unique tip above 11. -/
theorem no_reflection (hc : G.Cubic) (nt : NoTouch G) (p : Escape G v) (q : Escape G v')
    (h4 : v' 4 = v 7) (h5 : v' 5 = v 6) (h6 : v' 6 = v 5) (h7 : v' 7 = v 4)
    (h10 : v' 10 = v 12) (h11 : v' 11 = v 11) (h12 : v' 12 = v 10) : False := by
  obtain ⟨S,f,z,hv,b,hb,e,he,xb,be,ey,tri⟩ := p
  obtain ⟨T,g,z',hv',b',hb',e',he',xb',be',ey',_⟩ := q
  obtain ⟨u,w,a⟩ := joints z hv
  obtain ⟨u',w',a'⟩ := joints z' hv'
  rw [h5,h4,h6] at u'
  rw [h6,h5,h7] at w'
  rw [h11,h10,h12] at a'
  have x5 := align hc u w'
  have x6 := align hc w u'
  have y := align hc a a'
  rw [← x6] at xb'
  rw [← y] at ey'
  obtain ⟨m5,r5,m6,r6,my⟩ := inside z hv
  obtain ⟨m5',r5',m6',r6',my'⟩ := inside z' hv'
  rw [← x6] at m5'
  rw [← x5] at m6'
  rw [h5] at r5'
  rw [h6] at r6'
  rw [← y] at my'
  let Q := ({f (6,1),v 6} : Finset V) ∪ {v 5,f (5,1)}
  have sub : Q ⊆ S := by simp [Q,insert_subset_iff,m5,m6,r5,r6]
  have sub' : Q ⊆ T := by simp [Q,insert_subset_iff,m5',m6',r5',r6']
  obtain ⟨back,out⟩ := basePath z hv
  obtain ⟨t,ht,path⟩ := meet be ey be' ey' (fun h => hb (h.symm ▸ my)) (fun h => hb' (h.symm ▸ my'))
  have sep : Disjoint ({b,e} ∪ {f (11,1),e',b'}) Q := by
    simp only [disjoint_union_left,disjoint_insert_left,disjoint_singleton_left]
    exact ⟨⟨fun h => hb (sub h),fun h => he (sub h)⟩,out,
      fun h => he' (sub' h),fun h => hb' (sub' h)⟩
  exact touched nt (path.link back (G.symm xb') sep) xb tri (by omega) (by omega)

end Chroma.Ten.CageDuo
end

/- OctHub -/
section
namespace Chroma.Oct
open Finset OS
variable {V : Type} [DecidableEq V] {W : Frame V} {T : Finset V} {x y a b : V}
  {q : ℕ} {v : ℕ → V}

private theorem circ_row (c : W.Circuit q v) {i : ℕ} (hi : i < q)
    (deg : (W.nb (v i)).card = 2) : W.nb (v i) = {v (behind q i),v (roll q i)} := by
  have j : behind q i < q := by unfold behind; split <;> omega
  have e : roll q (behind q i) = i := by unfold roll behind; split_ifs <;> omega
  have f := c.edge _ j
  rw [e] at f
  have ne := c.no_reverse j hi (congrArg v e)
  exact (eq_of_subset_of_card_le
    (insert_subset (W.symm f) (singleton_subset_iff.mpr (c.edge i hi)))
    (by rw [deg,card_pair ne.symm])).symm

/-- The original circuit places the first contact last. Either direction
then moves that contact to the first index. -/
private def readAt (q : ℕ) (back : Bool) (i : ℕ) : ℕ :=
  if back then q-1-i else behind q i

omit [DecidableEq V] in
private theorem read_circuit (c : W.Circuit q v) (d : Bool) :
    W.Circuit q (fun i => v (readAt q d i)) := by
  have bound (i : ℕ) (hi : i < q) : readAt q d i < q := by
    unfold readAt behind
    split_ifs <;> omega
  refine ⟨c.size,?_,?_⟩
  · intro i hi j hj h
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have e := c.inj (mem_range.mpr (bound i hi')) (mem_range.mpr (bound j hj')) h
    unfold readAt behind at e
    split_ifs at e <;> omega
  intro i hi
  cases d
  · have e : readAt q false (roll q i) = roll q (readAt q false i) := by
      simp only [readAt,Bool.false_eq_true,ite_false]
      trans i
      · by_cases h : i+1 < q
        · rw [roll,ite_eq_left h,behind,ite_eq_right (by omega)]; omega
        rw [roll,ite_eq_right h,behind,ite_eq_left rfl]; omega
      symm
      unfold roll behind
      split_ifs <;> omega
    rw [e]
    exact c.edge _ (bound i hi)
  · have e : readAt q true i = roll q (readAt q true (roll q i)) := by
      simp only [readAt,ite_true]
      unfold roll
      split_ifs <;> omega
    rw [e]
    exact W.symm (c.edge _ (bound _ (roll_lt c.pos i)))

private theorem orient (c : W.Circuit q v) (last : v (q-1) = x)
    (e : y ∈ W.nb x) (deg : (W.nb x).card = 2) :
    ∃ w, W.Circuit q w ∧ w 0 = x ∧ w 1 = y ∧ (range q).image w = (range q).image v := by
  have n := c.size
  have pair : W.nb x = {v (q-2),v 0} := by
    have row := circ_row c (i := q-1) (by omega) (by rw [last,deg])
    rwa [last,show behind q (q-1) = q-2 by unfold behind; split <;> omega,
      show roll q (q-1) = 0 by unfold roll; split <;> omega] at row
  rw [pair,mem_insert,mem_singleton] at e
  obtain ⟨d,hd⟩ : ∃ d, v (readAt q d 1) = y := by
    rcases e with rfl | rfl
    · exact ⟨true,rfl⟩
    exact ⟨false,rfl⟩
  have r := read_circuit c d
  refine ⟨_,r,by cases d <;> exact last,hd,?_⟩
  apply eq_of_subset_of_card_le
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    have hi' := mem_range.mp hi
    exact mem_image_of_mem v (mem_range.mpr (by unfold readAt behind; split_ifs <;> omega))
  rw [card_image_of_injOn c.inj,card_image_of_injOn r.inj]

private theorem ordered (p : W.OddRing) (e : y ∈ W.nb x) :
    ∃ q v, W.Circuit q v ∧ q % 2 = 1 ∧ v 0 = x ∧ v 1 = y ∧
      (range q).image v = W.verts := by
  have deg := p.degree (W.src e)
  obtain ⟨l,c,hv,ho⟩ := p
  obtain ⟨t,r,ht,hn⟩ := c.reroot (List.mem_toFinset.mp (hv.symm ▸ W.src e))
  obtain ⟨u,cu,hu,last⟩ := r.last_circuit
  obtain ⟨v,cv,lx,ry,hvu⟩ := orient cu last e deg
  refine ⟨_,v,cv,?_,lx,ry,hvu.trans (hu.symm.trans (ht.trans hv))⟩
  rw [List.length_cons] at hn
  rw [hn]
  exact Nat.odd_iff.mp ho

private theorem block_exit (hl : W.Linked 1) (bt : W.Block T)
    {z r : V} (hz : z ∈ T) (he : r ∈ W.nb z) (hr : r ∉ T) :
    ∃ U, W.Bridge U r z ∧ Disjoint U T := by
  obtain ⟨S,d⟩ := hl.bridge_of_exit bt hz he hr
  have st := d.block_subset bt hz d.src
  exact ⟨_,d.swap,disjoint_left.mpr fun _ hu ht => (mem_sdiff.mp hu).2 (st ht)⟩

private theorem extend_exit (hl : W.Linked 1) (bt : W.Block T)
    (ba : W.Block {a}) (bb : W.Block {b})
    (hx : x ∈ T) (hy : y ∈ T) (ax : x ∈ W.nb a) (by' : y ∈ W.nb b)
    {z r : V} (hz : z ∈ insert a (insert b T)) (he : r ∈ W.nb z)
    (hr : r ∉ insert a (insert b T)) :
    ∃ U, W.Bridge U r z ∧ Disjoint U (insert a (insert b T)) := by
  have cover : ∃ B, W.Block B ∧ z ∈ B ∧ B ⊆ insert a (insert b T) := by
    rw [mem_insert,mem_insert] at hz
    rcases hz with rfl | rfl | h
    · exact ⟨_,ba,mem_singleton_self _,singleton_subset_iff.mpr (mem_insert_self ..)⟩
    · exact ⟨_,bb,mem_singleton_self _,singleton_subset_iff.mpr
        (mem_insert_of_mem (mem_insert_self ..))⟩
    exact ⟨_,bt,h,fun _ m => mem_insert_of_mem (mem_insert_of_mem m)⟩
  obtain ⟨B,bk,hzB,sub⟩ := cover
  obtain ⟨S,d⟩ := hl.bridge_of_exit bk hzB he (fun e => hr (sub e))
  have move {u w : V} (hu : u ∈ S) (hw : w ∈ insert a (insert b T)) (e : w ∈ W.nb u) :
      w ∈ S := by
    by_contra hn
    exact hr ((d.only hu hn e).2 ▸ hw)
  have reach : T ⊆ S := by
    have hit : ∃ v ∈ T, v ∈ S := by
      rw [mem_insert,mem_insert] at hz
      rcases hz with rfl | rfl | h
      · exact ⟨_,hx,move d.src (mem_insert_of_mem (mem_insert_of_mem hx)) ax⟩
      · exact ⟨_,hy,move d.src (mem_insert_of_mem (mem_insert_of_mem hy)) by'⟩
      exact ⟨_,h,d.src⟩
    obtain ⟨_,ht,hs⟩ := hit
    exact d.block_subset bt ht hs
  have sa := move (reach hx) (mem_insert_self ..) (W.symm ax)
  have sb := move (reach hy) (mem_insert_of_mem (mem_insert_self ..)) (W.symm by')
  have all := insert_subset sa (insert_subset sb reach)
  exact ⟨_,d.swap,disjoint_left.mpr fun _ hu ht => (mem_sdiff.mp hu).2 (all ht)⟩

private theorem direct (hl : W.Linked 1) (bt : W.Block T) (p : (W.restrict T).OddRing)
    (hx : x ∈ T) (hy : y ∈ T) (e : y ∈ W.nb x) :
    ∃ q v, Hub W x y q false v ∧ hubSet q false v = T := by
  obtain ⟨n,w,c,odd,l,r,vt⟩ := ordered p (W.restrict_mem.mpr ⟨hx,e,hy⟩)
  rw [W.restrict_verts bt.2.1] at vt
  have hs : hubSet n false w = T := vt
  have hw (i : ℕ) (hi : i < n) : w i ∈ T := vt ▸ mem_image_of_mem w (mem_range.mpr hi)
  refine ⟨n,w,⟨c.size,odd,l,r,hs.symm ▸ bt.2.1,?_,?_⟩,hs⟩
  · rw [hs]
    have len : (hubRows n false).length = n := hubRows_length n false
    refine ⟨by rw [len,vt,W.restrict_verts bt.2.1],by rw [len]; exact c.inj,?_⟩
    intro i hi
    rw [len] at hi
    have deg := p.degree ((W.restrict T).src (c.edge i hi))
    rw [circ_row c hi deg,hubRows_core hi]
    simp
  intro i hi u hu hn
  rw [hs] at hn ⊢
  exact block_exit hl bt (hw i hi) hu hn

private theorem tip_row (hl : W.Linked 1) (bt : W.Block T) (ba : W.Block {a})
    (ne : a ≠ b) (hx : x ∈ T) (hy : y ∈ T) (ax : x ∈ W.nb a) (by' : y ∈ W.nb b) :
    a ∉ T ∧ (W.restrict (insert a (insert b T))).nb a = {x} := by
  obtain ⟨S,d⟩ := hl.bridge_of_exit ba (mem_singleton_self _) ax
    (fun e => W.ne ax (mem_singleton.mp e).symm)
  have out (z : V) (hz : z ∈ T) : z ∉ S :=
    (mem_sdiff.mp (d.swap.block_subset bt hx d.dst hz)).2
  have bo : b ∉ S := fun hb => ne (d.only hb (out _ hy) by').1.symm
  refine ⟨fun h => out _ h d.src,?_⟩
  ext z
  simp only [W.restrict_mem,mem_singleton,mem_insert]
  constructor
  · rintro ⟨_,hz,h⟩
    rcases h with e | e | t
    · exact (W.ne hz e.symm).elim
    · exact (d.only d.src (e.symm ▸ bo) hz).2
    exact (d.only d.src (out _ t) hz).2
  rintro rfl
  exact ⟨.inl trivial,ax,.inr (.inr hx)⟩

private theorem with_tips {P Q : Prop} (ht : x ∈ T)
    (l : a ∈ (W.restrict (insert a (insert b T))).nb x ↔ P)
    (r : b ∈ (W.restrict (insert a (insert b T))).nb x ↔ Q) (z : V) :
    z ∈ (W.restrict (insert a (insert b T))).nb x ↔ z ∈ (W.restrict T).nb x ∨
      (z = a ∧ P) ∨ (z = b ∧ Q) := by
  constructor
  · intro hz
    obtain ⟨_,h,e⟩ := W.restrict_mem.mp hz
    rw [mem_insert,mem_insert] at e
    rcases e with rfl | rfl | u
    · exact .inr (.inl ⟨rfl,l.mp hz⟩)
    · exact .inr (.inr ⟨rfl,r.mp hz⟩)
    exact .inl (W.restrict_mem.mpr ⟨ht,h,u⟩)
  rintro (h | ⟨rfl,e⟩ | ⟨rfl,e⟩)
  · obtain ⟨_,h',m⟩ := W.restrict_mem.mp h
    exact W.restrict_mem.mpr ⟨mem_insert_of_mem (mem_insert_of_mem ht),h',
      mem_insert_of_mem (mem_insert_of_mem m)⟩
  · exact l.mpr e
  exact r.mpr e

private theorem tip_image (av : v q = a) (bv : v (q+1) = b) (z : V) (i : ℕ) :
    z ∈ (if true && i < 2 then ({q+i} : Finset ℕ) else ∅).image v ↔
      (z = a ∧ i = 0) ∨ (z = b ∧ i = 1) := by
  rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | h
  · simp [av]
  · simp [bv]
  simp [show ¬ i < 2 by omega,show i ≠ 0 by omega,show i ≠ 1 by omega]

private theorem extra_core {i : ℕ} (hi : i < q) (ht : v i ∈ T)
    (old : (W.restrict T).nb (v i) = {v (behind q i),v (roll q i)})
    (l : (W.restrict (insert a (insert b T))).nb a = {v 0})
    (r : (W.restrict (insert a (insert b T))).nb b = {v 1})
    (eq0 : v i = v 0 ↔ i = 0) (eq1 : v i = v 1 ↔ i = 1)
    (av : v q = a) (bv : v (q+1) = b) :
    (W.restrict (insert a (insert b T))).nb (v i) = (typed (hubRows q true) i).image v := by
  let H := W.restrict (insert a (insert b T))
  have la : a ∈ H.nb (v i) ↔ i = 0 := by rw [H.mem_swap,l,mem_singleton,eq0]
  have rb : b ∈ H.nb (v i) ↔ i = 1 := by rw [H.mem_swap,r,mem_singleton,eq1]
  ext z
  rw [with_tips ht la rb,old,hubRows_core hi,image_insert,image_insert]
  simp only [mem_insert,mem_singleton,tip_image av bv,or_assoc]

private theorem pair_extend (hl : W.Linked 1) (bt : W.Block T)
    (ba : W.Block {a}) (bb : W.Block {b}) (ne : a ≠ b)
    (hx : x ∈ T) (hy : y ∈ T) (ax : x ∈ W.nb a) (by' : y ∈ W.nb b)
    (p : Hub W x y q false v) (ht : hubSet q false v = T) :
    ∃ w, Hub W a b q true w := by
  obtain ⟨na,la⟩ := tip_row hl bt ba ne hx hy ax by'
  obtain ⟨nb,rb⟩ := tip_row hl bt bb ne.symm hy hx by' ax
  rw [insert_comm b a] at rb
  have size := p.size
  let w (i : ℕ) := if i < q then v i else if i = q then a else b
  have av : w q = a := by simp [w]
  have bv : w (q+1) = b := by simp [w]
  have core (i : ℕ) (hi : i < q) : w i = v i := ite_eq_left hi
  have h0 : w 0 = x := (core _ (by omega)).trans p.left
  have h1 : w 1 = y := (core _ (by omega)).trans p.right
  have im : (range q).image w = T :=
    (image_congr (fun i hi => core i (mem_range.mp hi))).trans ht
  have hs : hubSet q true w = insert a (insert b T) := by
    change (range (q+2)).image w = _
    rw [range_add_one,range_add_one,image_insert,image_insert,av,bv,im,insert_comm]
  have sub : insert a (insert b T) ⊆ W.verts := insert_subset (W.src ax)
    (insert_subset (W.src by') bt.2.1)
  have newlen : (hubRows q true).length = q+2 := hubRows_length q true
  have oldlen : (hubRows q false).length = q := hubRows_length q false
  have inj : Set.InjOn w (↑(range (q+2)) : Set ℕ) := by
    have card : T.card = q := by
      rw [← ht]
      have hv := p.model.inj
      rw [oldlen] at hv
      change ((range q).image v).card = q
      rw [card_image_of_injOn hv,card_range]
    apply card_image_iff.mp
    change (hubSet q true w).card = _
    rw [hs,card_insert_of_notMem (by simp [na,ne]),card_insert_of_notMem nb,card,card_range]
  have eq (i : ℕ) (hi : i < q) (j : ℕ) (hj : j < q) : w i = w j ↔ i = j :=
    ⟨fun h => inj (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) h,by rintro rfl; rfl⟩
  refine ⟨w,p.size,p.odd,av,bv,hs.symm ▸ sub,?_,?_⟩
  · refine ⟨by rw [W.restrict_verts (hs.symm ▸ sub),newlen]; rfl,
      by rw [newlen]; exact inj,?_⟩
    intro i hi
    rw [newlen] at hi
    rw [hs]
    by_cases k : i < q
    · have old : (W.restrict T).nb (w i) = {w (behind q i),w (roll q i)} := by
        have e := p.model.nb i (by rwa [oldlen])
        rw [ht,hubRows_core k] at e
        rw [core _ k,core _ (by unfold behind; split <;> omega),core _ (roll_lt (by omega) _)]
        simpa using e
      refine extra_core k (im ▸ mem_image_of_mem w (mem_range.mpr k)) old
        (by rw [h0]; exact la) (by rw [h1]; exact rb)
        (eq _ k _ (by omega)) (eq _ k _ (by omega)) av bv
    rcases (show i = q ∨ i = q+1 by omega) with h | h <;> subst i
    · rw [av,la,show typed (hubRows q true) q = {0} from hubRows_tip (i := 0) (by decide),
        image_singleton,h0]
    rw [bv,rb,hubRows_tip (i := 1) (by decide),image_singleton,h1]
  intro i hi r hr ho
  have hz : w i ∈ hubSet q true w := mem_image_of_mem w (mem_range.mpr hi)
  rw [hs] at hz ho ⊢
  exact extend_exit hl bt ba bb hx hy ax by' hz hr ho

theorem Rare.hub (p : Rare W a b) (hl : W.Linked 1) (ne : a ≠ b)
    (_t : Two W a b) (_sep : Disjoint (W.nb a) (W.nb b)) : ∃ q h v, Hub W a b q h v := by
  rcases p with ⟨T,bt,h,ha,hb,e⟩ | ⟨ba,bb,x,ax,y,by',e,T,bt,h,hx,hy⟩
  · obtain ⟨n,w,c,_⟩ := direct hl bt h ha hb e
    exact ⟨n,false,w,c⟩
  obtain ⟨n,w,c,ht⟩ := direct hl bt h hx hy e
  exact ⟨n,true,pair_extend hl bt ba bb ne hx hy ax by' c ht⟩

end Chroma.Oct
end

/- FarWitness -/
section
namespace Chroma.Ten.FarRoads
open Finset Survey
variable {V : Type} [DecidableEq V] {G : Frame V} {P : Core} {S : Finset V}
  {f : Site → V} {x y : Site} {i j s t w : ℕ} {B : Far.Book}

private theorem cell {a b : ℕ} : (a,b) ∈ P.cells ↔ a < P.rows.length ∧ b < P.width a := by
  simp [Core.cells]

private theorem start (h : (P,s) ∈ stageList) (hi : i < (book P).T.n) :
    point (book P) i ∈ P.cells := by
  have e := book_known h i hi
  unfold point
  generalize (book P).T.read i = a at *
  rcases a with ⟨a,c⟩
  rcases e with ⟨p,b,hb,hc⟩
  change c = code b at hc
  subst c
  refine cell.mpr ⟨p.1,?_⟩
  rcases hb with ⟨hd,rfl⟩|⟨hd,rfl⟩|⟨hd,rfl|rfl⟩ <;>
    simp [number,code,Core.width,hd]

private theorem hop (z : Cage G P S f) (hx : x ∈ P.cells) (e : y ∈ lanes P x) :
    y ∈ P.cells ∧ f y ∈ G.nb (f x) := by
  rcases x with ⟨a,b⟩
  obtain ⟨ha,hb⟩ := cell.mp hx
  have l : (lanes P (a,b)).toFinset = P.inner a b := by
    simp only [lanes,Core.inner]
    split_ifs <;> ext q <;> simp [typed]
  have he := l ▸ (List.mem_toFinset.mpr e)
  refine ⟨?_,(mem_inter.mp ((z.adj a ha b hb).symm ▸ mem_image_of_mem f he :
    f y ∈ G.nb (f (a,b)) ∩ S)).1⟩
  have pos (u : ℕ) : 0 < P.width u := by unfold Core.width; split_ifs <;> decide
  unfold Core.inner at he
  split at he
  · rcases mem_union.mp he with e|e
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp e
      exact cell.mpr ⟨mem_range.mp (z.sound.wf _ ha hk),pos _⟩
    split at e
    · rw [mem_singleton.mp e]
      exact cell.mpr ⟨ha,by assumption⟩
    exact (notMem_empty y e).elim
  split at he
  · rcases mem_insert.mp he with rfl|e
    · exact cell.mpr ⟨ha,pos _⟩
    split at e
    · rename_i hd
      simp only [mem_insert,mem_singleton] at e
      rcases e with rfl|rfl <;> simp [cell,ha,Core.width,hd]
    exact (notMem_empty y e).elim
  rw [mem_singleton.mp he]
  exact cell.mpr ⟨ha,by omega⟩

private theorem trace (z : Cage G P S f) (hx : x ∈ P.cells)
    (h : fresh (way P x w) t = true) :
    let p := way P x w
    (∀ k ≤ t, p k ∈ P.cells) ∧ Line G S (f x) (f (p t)) t (f ∘ p) := by
  let p := way P x w
  change fresh p t = true at h
  simp only [fresh,List.all_eq_true,List.mem_range,bne_iff_ne] at h
  have step (k : ℕ) (hk : k < t) (ha : p k ∈ P.cells) :
      p (k+1) ∈ P.cells ∧ f (p (k+1)) ∈ G.nb (f (p k)) := by
    apply hop z ha
    let a := (w >>> (2*k)) % 4
    let l := lanes P (p k)
    change l.getD a (p k) ∈ l
    by_cases hl : a < l.length
    · rw [List.getD_eq_getElem _ _ hl]
      exact List.getElem_mem _
    exact (h (k+1) (by omega) k (by omega)
      (show l.getD a (p k) = p k by
        rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (le_of_not_gt hl)]; rfl)).elim
  have cells (k : ℕ) (hk : k ≤ t) : p k ∈ P.cells := by
    induction k with
    | zero => exact hx
    | succ k ih => exact (step k hk (ih (by omega))).1
  refine ⟨cells,rfl,rfl,?_,?_,fun k hk => (step k hk (cells k hk.le)).2⟩
  · intro k hk
    rw [z.cover]
    exact mem_image_of_mem f (cells k hk)
  intro k hk m hm e
  have eq := z.inj (cells k hk) (cells m hm) e
  exact le_antisymm (le_of_not_gt fun g => h k (by omega) m g eq)
    (le_of_not_gt fun g => h m (by omega) k g eq.symm)

private theorem append {a b x : V} (p : G.TrailIn S a b t)
    (hx : x ∈ S) (e : b ∈ G.nb x) :
    ∃ k ≤ t+1, G.TrailIn S a x k := by
  obtain ⟨u,l,r,m,d,g⟩ := p
  by_cases old : ∃ i ≤ t, u i = x
  · obtain ⟨i,hi,eq⟩ := old
    exact ⟨i,by omega,u,l,eq,fun j hj => m j (hj.trans hi),
      fun j hj k hk => d j (hj.trans hi) k (hk.trans hi),fun j hj => g j (hj.trans_le hi)⟩
  push Not at old
  let v (k : ℕ) := if k ≤ t then u k else x
  have eq (k) (hk : k ≤ t) : v k = u k := ite_eq_left hk
  have end' : v (t+1) = x := ite_eq_right (by omega)
  refine ⟨t+1,le_rfl,v,(eq 0 (by omega)).trans l,end',?_,?_,?_⟩
  · intro i hi
    rcases hi.eq_or_lt with rfl|h
    · rwa [end']
    rw [eq i (by omega)]
    exact m _ (by omega)
  · intro i hi j hj
    unfold v
    split_ifs with a b
    · exact d _ a _ b
    · exact fun h => (old _ a h).elim
    · exact fun h => (old j (by omega) h.symm).elim
    · omega
  intro i hi
  rw [eq i (by omega)]
  rcases (show i ≤ t by omega).eq_or_lt with rfl|h
  · rw [end',r]
    exact G.symm e
  rw [eq (i+1) h]
  exact g i h

private theorem pick {g : ℕ → ℕ} (h : (Contact.joinBits g t).testBit j = true) :
    ∃ i < t, (g i).testBit j = true := by
  induction t with
  | zero => simp [Contact.joinBits] at h
  | succ t ih =>
    rw [Contact.joinBits,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨i,hi,e⟩ := ih h
      exact ⟨i,by omega,e⟩
    exact ⟨t,by omega,h⟩

private theorem find {g : Site → ℕ} {l : List Site} (h : (span g l).testBit j = true) :
    ∃ y ∈ l, (g y).testBit j = true := by
  induction l with
  | nil => simp [span] at h
  | cons a l ih =>
    rw [span,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨a,List.mem_cons_self,h⟩
    obtain ⟨y,hy,e⟩ := ih h
    exact ⟨y,List.mem_cons_of_mem _ hy,e⟩

private theorem nearby (z : Cage G P S f) (hx : x ∈ P.cells)
    (h : (halo P B t x).testBit j = true) :
    ∃ k ≤ t, G.TrailIn S (f (point B j)) (f x) k := by
  have hs : f x ∈ S := by rw [z.cover]; exact mem_image_of_mem f hx
  induction t generalizing x with
  | zero =>
    rw [halo] at h
    obtain ⟨i,_,e⟩ := pick h
    split at e
    · rename_i hi
      have eq : i = j := by simpa [Nat.one_shiftLeft,Nat.testBit_two_pow,eq_comm] using e
      rw [← eq,hi]
      exact ⟨0,le_rfl,fun _ => f x,rfl,rfl,fun _ _ => hs,by intros; omega,by intros; omega⟩
    simp at e
  | succ t ih =>
    rw [halo] at h
    obtain ⟨y,hy,e⟩ := find h
    rcases List.mem_cons.mp hy with rfl|hy
    · obtain ⟨k,hk,p⟩ := ih hx e hs
      exact ⟨k,by omega,p⟩
    obtain ⟨hy,he⟩ := hop z hx hy
    have my : f y ∈ S := by rw [z.cover]; exact mem_image_of_mem f hy
    obtain ⟨k,hk,p⟩ := ih hy e my
    obtain ⟨j,hj,q⟩ := append p hs he
    exact ⟨j,by omega,q⟩

private theorem included {a b : ℕ} (h : agrees a b = true) (e : a.testBit j = true) :
    b.testBit j = true := by
  simp only [agrees,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with rfl|h
  · simp at e
  simpa [Nat.testBit_and,e] using congrArg (fun n : ℕ => n.testBit j) h

omit [DecidableEq V] in
private theorem facing {u : ℕ → V}
    (h : Line G S (f (point B (min i j))) (f (point B (max i j))) t u) :
    ∃ v, Line G S (f (point B i)) (f (point B j)) t v ∧
      ∀ k ≤ t, ∃ l ≤ t, v l = u k := by
  rcases le_total i j with a|a
  · rw [min_eq_left a,max_eq_right a] at h
    exact ⟨u,h,fun k hk => ⟨k,hk,rfl⟩⟩
  rw [min_eq_right a,max_eq_left a] at h
  obtain ⟨l,r,m,d,e⟩ := h
  refine ⟨fun k => u (t-k),⟨r,by simpa using l,fun k _ => m _ (Nat.sub_le _ _),?_,?_⟩,?_⟩
  · intro k hk n hn eq
    have := d _ (Nat.sub_le _ _) _ (Nat.sub_le _ _) eq
    omega
  · intro k hk
    have h' := G.symm (e (t-(k+1)) (by omega))
    rwa [show t-(k+1)+1 = t-k by omega] at h'
  intro k hk
  exact ⟨t-k,by omega,congrArg u (by omega)⟩

private def Guarded (B : Far.Book) : Prop := ∀ i j r d a,
  (B.block i j r d).testBit a = true → (B.ten i r).testBit j = true

private theorem guarded (P : Core) : Guarded (book P) := by
  have all (n m xs p u v b) : Guarded (unpackBook n m xs p u v b) := by
    intro i j r d a h
    simp only [unpackBook] at h ⊢
    split at h
    · assumption
    simp at h
  unfold book
  split_ifs <;> exact all _ _ _ _ _ _ _

variable {r c : ℕ}

private theorem row (h : test P B c = true) (hi : i < B.T.n) (hr : r ≤ 8) :
    agrees (B.short i r) (Contact.joinBits (fun a => B.ten i (r+a)) (9-r)) = true ∧
    ∀ j < B.T.n, (B.ten i r).testBit j = true → claim P B c i j r = true := by
  have e := List.all_eq_true.mp
    (List.all_eq_true.mp h i (List.mem_range.mpr hi)) r (List.mem_range.mpr (by omega))
  rw [Bool.and_eq_true] at e
  obtain ⟨a,b⟩ := e
  exact ⟨a,fun j hj bit => List.all_eq_true.mp b j
    (Contact.bits_mem (Contact.low_lt _ _) (Contact.low_bit hj bit))⟩

private theorem route (z : Cage G P S f) (st : (P,s) ∈ stageList)
    (hi : i < (book P).T.n) (h : claim P (book P) c i j r = true) :
    ∃ u, Line G S (f (point (book P) i)) (f (point (book P) j)) (8-r) u ∧
      ∀ d ≤ 2, ∀ a, ((book P).block i j r d).testBit a = true →
        ∃ k ≤ 8-r, ∃ m, G.TrailIn S (f (point (book P) a)) (u k) m ∧ m+1+d < minEar s := by
  let B := book P
  let w := c >>> (16 * (r % 2 + 2*min i j + max i j * (max i j+1)))
  let p := way P (point B (min i j)) w
  simp only [claim,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq] at h
  have hx := start st (lt_of_le_of_lt (min_le_left i j) hi)
  obtain ⟨cells,line⟩ := trace z hx (show fresh p (8-r) = true from h.2.1)
  have last : p (8-r) = point B (max i j) := h.1
  change Line G S _ (f (p (8-r))) (8-r) (f ∘ p) at line
  rw [last] at line
  obtain ⟨v,hv,reach⟩ := facing line
  refine ⟨v,hv,?_⟩
  intro d hd a bit
  have hit : (meets P B p (8-r) d).testBit a = true := included (h.2.2 d (by omega)) bit
  unfold meets at hit
  split at hit
  · obtain ⟨k,hk,e⟩ := pick hit
    obtain ⟨l,hl,eq⟩ := reach k (by omega)
    obtain ⟨m,hm,tr⟩ := nearby z (cells k (by omega)) e
    refine ⟨l,hl,m,eq.symm ▸ tr,?_⟩
    rw [← book_minEar st]
    change m+1+d < B.m
    omega
  simp at hit

end Chroma.Ten.FarRoads

namespace Chroma.Ten
open Survey FarRoads
variable {V : Type} [DecidableEq V] {G : Frame V} {P : Core} {S : Finset V}
  {f : ℕ × ℕ → V} {s : ℕ} {A : Accept}

/-- Each indicated short path uses a ten entry at least as far along its row.
For a blocked tip the same ten path supplies the point of contact. -/
theorem witness (z : Cage G P S f) (h : (P,s) ∈ stageList)
    (pair : Seven.Covers (book P).T P.Known A) :
    Far.Covers (book P) P.Known A (traffic G S f (minEar s)) := by
  have all : test P (book P) (codes P) = true := List.all_eq_true.mp checked (P,s) h
  refine ⟨pair,(book_minEar h).le,?_,?_,?_⟩
  · intro i hi j hj r hr b
    obtain ⟨a,ha,hb⟩ := pick (included (row all hi hr).1 b)
    obtain ⟨u,l,_⟩ := route z h hi ((row all hi (show r+a ≤ 8 by omega)).2 j hj hb)
    exact ⟨8-(r+a),⟨u,l⟩,by omega⟩
  · intro i hi j hj r hr b
    obtain ⟨u,l,_⟩ := route z h hi ((row all hi hr).2 j hj b)
    exact ⟨8-r,⟨u,l⟩,by omega⟩
  intro i hi j hj r hr d hd a _ b
  obtain ⟨u,l,near⟩ := route z h hi ((row all hi hr).2 j hj (guarded P i j r d a b))
  exact ⟨8-r,u,l,by omega,near d hd a b⟩

end Chroma.Ten
end

/- PairSignalEnd -/
section
namespace Chroma.TriWord.Placed
open Finset Survey OS
variable {V : Type} [DecidableEq V] {G : Frame V} {n : ℕ}
  {v u w u' w' : ℕ → V} {s : Script} {S B : Finset V} {f : ℕ × ℕ → V}
  {a : V → Name} {g g' : ℕ → ℕ → V}

/-- The direct contact to either port at the leaf uses two edges of B. -/
private theorem signal_path {i j : ℕ} (c : (G.restrict B).Circuit 3 u)
    (t : G.Tickets S B 2 u w g) (hi : i < 2) (h0 : Frame.Pane.extra u w i = 0)
    (h1 : Frame.Pane.extra u w (1-i) = 1) (hj : j < 2) :
    G.PortsAt S B a (a (g i 0)) (a (g (1-i) j)) 2 true := by
  have d : G.Detailed S B a (fun _ => True) (G.PortsAt S B a) 3 :=
    ⟨fun _ _ _ _ => trivial,fun h _ _ => h⟩
  have h := t.scan d (by decide) (q := 3) (.inr ⟨by decide,le_rfl,c⟩)
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · change Frame.Pane.extra u w 1 = 1 at h1
    have p := (h.path 0 (by decide) 1 (by decide) (by decide) 0 (Nat.zero_le _) j
      (by omega)).1
    rw [h0,h1] at p
    exact p
  change Frame.Pane.extra u w 0 = 1 at h1
  have p := (h.path 0 (by decide) 1 (by decide) (by decide) j (by omega) 0
    (Nat.zero_le _)).1
  rw [h0,h1] at p
  exact p.swap

/-- In either orientation one ear of length eight spans a linear gap of
seven. The short arc has length at most seven even if the cut moves. -/
private theorem signal_span {x y : Name} (z : Placed G n v s S f) (H : G.LongStage)
    (hn : 15 ≤ n) (tags : Tags s f a) (hb : B ⊆ G.verts \ S)
    (p : G.PortsAt S B a x y 2 true) (hx : (wide n true x).kind = .tail)
    (hy : (wide n true y).kind = .mid)
    (gap : Nat.dist (wide n true x).root (wide n true y).root = 7) : n = 15 := by
  change Nat.dist (roll n x.root) (roll n y.root) = 7 at gap
  have ne : x.root ≠ y.root := by
    intro eq
    rw [eq] at gap
    unfold Nat.dist at gap
    omega
  obtain ⟨_,q,ear,_,hit⟩ := z.outlines H tags hb p ne false ne
  obtain ⟨k,hk,tri⟩ := hit (.inl rfl)
  change G.Ear n v x.root y.root (x.height + y.height + 2) q at ear
  have hgap : arcGap n x.root y.root ≤ 7 := by
    have := ear.left
    have := ear.right
    unfold arcGap Nat.dist
    unfold Nat.dist roll at gap
    split_ifs at gap <;> omega
  have xh : x.height = 4 := by rw [← wide_height n true x,Name.height,hx]; rfl
  have yh := wide_mid hy
  by_contra h
  have := (ear.near_touched z.plan.near (by omega) (by omega) hk tri).1
  omega

private theorem normalize_signal {x y z : Name} {m : ℕ}
    (hx : x.root < n) (hz : z.root < n)
    (left : x.kind = .tail → y.kind = .mid → Nat.dist x.root y.root = 7 → n = 15)
    (right : x.kind = .tail → z.kind = .mid → Nat.dist x.root z.root = 7 → n = 15)
    (h : (x = ⟨m,.tail⟩ ∧ y = ⟨m+7,.mid⟩ ∧ z = ⟨m+8,.mid⟩) ∨
         (x = ⟨m+8,.tail⟩ ∧ y = ⟨m,.mid⟩ ∧ z = ⟨m+1,.mid⟩)) :
    n = 15 ∧ x.kind = .tail ∧ y = ⟨(x.root+7) % 15,.mid⟩ ∧ z = ⟨(x.root+8) % 15,.mid⟩ := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have h15 := left rfl rfl (show Nat.dist m (m+7) = 7 by unfold Nat.dist; omega)
    change m+8 < n at hz
    refine ⟨h15,rfl,?_,?_⟩ <;> simp only [Name.mk.injEq,and_true] <;> omega
  have h15 := right rfl rfl (show Nat.dist (m+8) (m+1) = 7 by unfold Nat.dist; omega)
  change m+8 < n at hx
  refine ⟨h15,rfl,?_,?_⟩ <;> simp only [Name.mk.injEq,and_true] <;> omega

/-- A signal fixes the two Y coordinates relative to the long outside port.
Keep the physical leaf and its support to compare different triangles. -/
theorem signal_locations (z : Placed G n v s S f) (H : G.LongStage) (hn : 15 ≤ n)
    (tags : Tags s f a) (hb : B ⊆ G.verts \ S) (c : (G.restrict B).Circuit 3 u)
    (t : G.Tickets S B 2 u w g)
    (sig : Signal (Frame.Pane.extra u w) (Frame.capture (Origin n true a) g)) :
    n = 15 ∧ ∃ x, Fixed s x ∧ (wide n true x).kind = .tail ∧
      ∃ b ∈ B, (∃ r ∈ (range 3).image u, (G.restrict B).Contact r b) ∧
      ∀ k, k = 7 ∨ k = 8 → ∃ y ∈ G.nb b ∩ S,
        Origin n true a y = ⟨((wide n true x).root+k) % 15,.mid⟩ := by
  obtain ⟨i,hi,h0,h1,j,hj,m,pat⟩ := sig
  have start := z.signal_span H hn tags hb (signal_path c t hi h0 h1 hj)
  have finish := z.signal_span H hn tags hb (signal_path c t hi h0 h1
    (show 1-j < 2 by omega))
  have small (x : V) : (Origin n true a x).root < n := roll_lt (by omega) _
  obtain ⟨h15,tail,first,last⟩ := normalize_signal (small (g i 0))
    (small (g (1-i) (1-j))) start finish pat
  have hd := (mem_inter.mp (t.pane.w_mem hi)).2
  have hu : 1-i < 2 := by omega
  refine ⟨h15,a (g i 0),z.test_legal H tags hb _ hd _ (t.hit i hi 0 (Nat.zero_le _)),
    tail,w (1-i),(mem_inter.mp (t.pane.w_mem hu)).2,
    ⟨u (1-i),mem_image_of_mem _ (mem_range.mpr (by omega)),t.pane.contact _ hu⟩,?_⟩
  rintro k (rfl|rfl)
  · exact ⟨_,t.hit _ hu j (by omega),first⟩
  exact ⟨_,t.hit _ hu (1-j) (by omega),last⟩

/-- Two disjoint triangle ends cannot both carry a signal. Their X roots
agree, so both pairs of Y ports are the same two actual vertices. -/
theorem no_signal_pair (z : Placed G n v s S f) (H : G.LongStage)
    (E : G.NoEvenBelow 12) (T : Family G n v s true) (hn : 15 ≤ n)
    (tags : Tags s f a) (hb : B ⊆ G.verts \ S)
    (c : (G.restrict B).Circuit 3 u) (c' : (G.restrict B).Circuit 3 u')
    (dis : Disjoint ((range 3).image u) ((range 3).image u'))
    (t : G.Tickets S B 2 u w g) (t' : G.Tickets S B 2 u' w' g')
    (sig : Signal (Frame.Pane.extra u w) (Frame.capture (Origin n true a) g))
    (sig' : Signal (Frame.Pane.extra u' w') (Frame.capture (Origin n true a) g')) : False := by
  obtain ⟨_,x,hx,tx,b,bm,⟨r,rm,cr⟩,ys⟩ := z.signal_locations H hn tags hb c t sig
  obtain ⟨_,x',hx',tx',b',bm',⟨r',rm',cr'⟩,ys'⟩ := z.signal_locations H hn tags hb c' t' sig'
  have ne : b ≠ b' := by
    rintro rfl
    exact disjoint_left.mp dis rm ((cr.origin cr').symm ▸ rm')
  have eq : (wide n true x).root = (wide n true x').root :=
    congrArg (roll n) (wide_unique z.plan T hx hx' tx tx')
  have same (k : ℕ) (hk : k = 7 ∨ k = 8) : ∃ y ∈ G.nb b, y ∈ G.nb b' ∧
      (Origin n true a y).root = ((wide n true x).root+k) % 15 := by
    obtain ⟨y,hy,ey⟩ := ys k hk
    obtain ⟨y',hy',ey'⟩ := ys' k hk
    rw [← eq] at ey'
    have fixed := z.test_legal H tags hb
    have hr : (a y).root = (a y').root := by
      by_contra h
      exact wide_root_ne (b := true) z.plan (fixed _ bm _ hy) (fixed _ bm' _ hy') h
        (congrArg Name.root (ey.trans ey'.symm))
    have hh : (a y).height = 2 := wide_mid (n := n) (b := true) (congrArg Name.kind ey)
    rcases z.root_overlap H tags hb bm hy bm' hy' (.inl ne) hr with
      ⟨rfl,_⟩|⟨_,_,high,_⟩
    · exact ⟨_,(mem_inter.mp hy).1,(mem_inter.mp hy').1,congrArg Name.root ey⟩
    omega
  obtain ⟨y,hy,hy',ry⟩ := same 7 (.inl rfl)
  obtain ⟨d,hd,hd',rd⟩ := same 8 (.inr rfl)
  have dy : d ≠ y := by
    rintro rfl
    omega
  exact ne (Frame.Moore.unique (E 4 (by decide) rfl) dy (G.symm hy) (G.symm hy') hd hd')

end Chroma.TriWord.Placed
end

/- Oct58Path -/
section
/-! Interpret the short arc certificates at the four single exits of sheet 58.
Vertices 10 and 11 are the pendant neighbours of ports 3 and 7. -/
namespace Chroma.Oct.Twin
open Ten Ten.CagePlace Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S T : Finset V}
  {f : ℕ → V} {i j d n : ℕ} {v x y z : V}

theorem well : WellFormed R := by unfold WellFormed; decide +kernel

private theorem sound : P.Sound := by
  constructor
  · decide
  · unfold WellFormed
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem info : ∀ i ∈ singles, i ∈ ports ∧ i < R.length ∧
    (typed R i).card = 2 ∧ P.Port i := by
  unfold Core.Port
  decide +kernel

theorem valid : ∀ j ∈ ports, j < R.length ∧ P.Port (root j) ∧
    (10 ≤ j → root j ∈ typed R j) ∧ (∀ i ∈ singles, i ≠ j → i ≠ root j) := by
  unfold Core.Port
  decide +kernel

theorem from_tip : ∀ i ∈ tips, i ∈ singles := by decide
theorem from_side : ∀ i ∈ sides, i ∈ singles := by decide

private theorem core (m : (G.restrict S).Models R f) : G.Copy P.rows f := by
  have le : P.rows.length ≤ R.length := by decide
  have sub : ∀ i < P.rows.length, typed P.rows i ⊆ typed R i := by decide +kernel
  have cp := m.copy.lift_restrict
  exact ⟨(image_mono f (range_mono le)).trans cp.verts,cp.inj.mono (range_mono le),
    fun i hi => (image_mono f (sub i hi)).trans (cp.nb _ (hi.trans_le le))⟩

private theorem off (m : (G.restrict S).Models R f) (e : x ∉ S) : Outside P f x := by
  intro a ha eq
  exact e (eq.symm ▸ m.on_shore (ha.trans_le (by decide : P.rows.length ≤ R.length)))

/-- All vertices of a path except its initial point are recorded in T. -/
def Leads (G : Frame V) (v x : V) (T : Finset V) (n : ℕ) : Prop :=
  ∃ w, Path G v x n w ∧ ∀ k, 0 < k → k ≤ n → w k ∈ T

omit [DecidableEq V] in
private theorem start (e : x ∈ G.nb v) : Leads G v x {x} 1 := by
  let a : Path G v v 0 (fun _ => v) := ⟨rfl,rfl,by intros; omega,by intros; omega⟩
  refine ⟨_,a.append e (fun _ _ => G.ne e),?_⟩
  intro k hk _
  rw [ite_eq_right (not_le.mpr hk)]
  exact mem_singleton_self x

theorem Leads.step (p : Leads G v x T n) (e : y ∈ G.nb x) (neq : v ≠ y) (hn : y ∉ T) :
    Leads G v y (insert y T) (n+1) := by
  obtain ⟨w,q,h⟩ := p
  have fresh (k : ℕ) (hk : k ≤ n) : w k ≠ y := by
    rcases Nat.eq_zero_or_pos k with rfl|h₀
    · rw [q.first]
      exact neq
    exact fun eq => hn (eq ▸ h _ h₀ hk)
  refine ⟨_,q.append e fresh,?_⟩
  intro k hk _
  split
  · exact mem_insert_of_mem (h k hk (by assumption))
  exact mem_insert_self _ _

private theorem finish (m : (G.restrict S).Models R f)
    (hi : P.Port i) (hj : P.Port j) (ne : i ≠ j) (pos : 0 < n)
    (p : Leads G (f i) x T n) (out : ∀ a ∈ T, Outside P f a) (e : f j ∈ G.nb x) :
    ∃ w, Extra G P f i j (n+1) w := by
  obtain ⟨w,q,h⟩ := p
  have fresh (k : ℕ) (hk : k ≤ n) : w k ≠ f j := by
    rcases Nat.eq_zero_or_pos k with rfl|h₀
    · rw [q.first]
      exact fun eq => ne ((core m).inj (mem_range.mpr hi.1) (mem_range.mpr hj.1) eq)
    exact out _ (h _ h₀ hk) j hj.1
  have b := q.append e fresh
  refine ⟨fun k => if k ≤ n then w k else f j,hi,hj,ne,by omega,b.first,b.last,?_,b.edge,?_,fun hn => by omega⟩
  · intro a ha c hc
    exact b.inj _ (Nat.le_of_lt_succ (mem_range.mp ha)) _ (Nat.le_of_lt_succ (mem_range.mp hc))
  intro k hk hk'
  have le := Nat.le_of_lt_succ hk'
  rw [ite_eq_left le]
  exact out _ (h _ hk le)

private theorem denied (H : G.LongStage) (pr : Prior G 58) (m : (G.restrict S).Models R f)
    (hi : i ∈ singles) (hj : j ∈ ports) (ne : i ≠ j)
    (p : Leads G (f i) x T (d+1)) (out : ∀ a ∈ T, a ∉ S) (e : f j ∈ G.nb x)
    (no : ban i j d) : False := by
  obtain ⟨hjr,hjp,hadj,hne⟩ := valid j hj
  obtain ⟨_,hir,_,hip⟩ := info i hi
  have h : ∃ w, Extra G P f i (root j) (lengthTo j d) w := by
    unfold lengthTo
    split
    next lt =>
      apply finish m hip hjp (hne _ hi ne) (by omega) p (fun _ ha => off m (out _ ha))
      rwa [root,ite_eq_left lt]
    next hlt =>
      have fresh : f j ∉ T := fun he => out _ he (m.on_shore hjr)
      have step := p.step e (fun eq => ne (m.inj (mem_range.mpr hir) (mem_range.mpr hjr) eq)) fresh
      refine finish m hip hjp (hne _ hi ne) (by omega) step ?_ ?_
      · intro a ha
        rcases mem_insert.mp ha with rfl|ha
        · intro k hk eq
          have le : P.rows.length = 10 := by decide
          have ck : k < R.length := hk.trans_le (by decide : P.rows.length ≤ R.length)
          have := m.inj (mem_range.mpr hjr) (mem_range.mpr ck) eq
          omega
        exact off m (out _ ha)
      exact m.copy.lift_restrict.nb j hjr (mem_image_of_mem _ (hadj (not_lt.mp hlt)))
  obtain ⟨w,hw⟩ := h
  obtain ⟨u,hu⟩ := Growth.copyEar sound (core m) hw
  exact reject_sound H pr no u hu

theorem no_common (H : G.LongStage) (pr : Prior G 58) (m : (G.restrict S).Models R f)
    (hi : i ∈ singles) (hj : j ∈ ports) (ne : i ≠ j)
    (hx : x ∉ S) (ex : f i ∈ G.nb x) (ey : f j ∈ G.nb x) : False :=
  denied H pr m hi hj ne (start (G.symm ex)) (by simpa using hx) ey (zero _ hi _ hj ne)

theorem no_step (H : G.LongStage) (pr : Prior G 58) (m : (G.restrict S).Models R f)
    (hi : i ∈ singles) (hj : j ∈ ports) (ne : i ≠ j)
    (hx : x ∉ S) (hy : y ∉ S) (ex : f i ∈ G.nb x) (ey : f j ∈ G.nb y)
    (xy : y ∈ G.nb x) (no : ban i j 1) : False := by
  have p := (start (G.symm ex)).step xy
    (fun h => hy (h ▸ m.on_shore (info i hi).2.1)) (by simp [(G.ne xy).symm])
  exact denied H pr m hi hj ne p (by simp [hx,hy]) ey no

theorem no_two (H : G.LongStage) (pr : Prior G 58) (m : (G.restrict S).Models R f)
    (hi : i ∈ singles) (hj : j ∈ ports) (ne : i ≠ j)
    (hx : x ∉ S) (hy : y ∉ S) (hz : z ∉ S)
    (ex : f i ∈ G.nb x) (ey : f j ∈ G.nb y)
    (xz : z ∈ G.nb x) (zy : y ∈ G.nb z) (sep : x ≠ y) (no : ban i j 2) : False := by
  have p := (start (G.symm ex)).step xz
    (fun h => hz (h ▸ m.on_shore (info i hi).2.1)) (by simp [(G.ne xz).symm])
  have q := p.step zy (fun h => hy (h ▸ m.on_shore (info i hi).2.1))
    (by simp [(G.ne zy).symm,sep.symm])
  exact denied H pr m hi hj ne q (by simp [hx,hy,hz]) ey no

theorem no_triangle (H : G.LongStage) (pr : Prior G 58) (m : (G.restrict S).Models R f)
    (hi : i ∈ tips) (hx : x ∉ S) (hy : y ∉ S) (hz : z ∉ S)
    (ex : f i ∈ G.nb x) (xy : y ∈ G.nb x) (xz : z ∈ G.nb x) (yz : z ∈ G.nb y) :
    False := by
  obtain ⟨u,hu⟩ := Growth.copyTri sound (core m) (info i (from_tip _ hi)).2.2.2.1
    (G.symm ex) xy xz yz (off m hx) (off m hy) (off m hz)
  exact reject_sound H pr (triangle _ hi) u hu

end Chroma.Oct.Twin
end

/- Oct58 -/
section
/-! The exceptional row with eight exits. A connected unfilled exterior
would have four distinguished points with incompatible local geometry. -/
namespace Chroma.Oct
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}
    {W : Table} {f g : ℕ → V}

namespace Twin

structure Both (G : Frame V) (S : Finset V) (W : Table) (f g : ℕ → V) : Prop where
  stage : G.LongStage
  prior : Prior G 58
  sub : S ⊆ G.verts
  inside : (G.restrict S).Models R f
  outside : (G.restrict (G.verts \ S)).Models W g
  wf : WellFormed W

/-- The unique exterior neighbour of the specified single exit. -/
structure EndAt (G : Frame V) (W : Table) (f g : ℕ → V) (i x : ℕ) : Prop where
  idx : x < W.length
  adj : f i ∈ G.nb (g x)
  unique : ∀ y < W.length, f i ∈ G.nb (g y) → y = x

namespace Both
variable (c : Both G S W f g) {i j x y z a b : ℕ}
include c

private theorem off (hx : x < W.length) : g x ∉ S :=
  (mem_sdiff.mp (c.outside.on_shore hx)).2

private theorem step (hx : x < W.length) (hy : y ∈ typed W x) : g y ∈ G.nb (g x) :=
  c.outside.copy.lift_restrict.nb _ hx (mem_image_of_mem _ hy)

private theorem next (hx : x < W.length) (hy : y ∈ typed W x) : y < W.length :=
  mem_range.mp (c.wf _ hx hy)

private theorem cross (hx : x < W.length) :
    (G.nb (g x) ∩ S).card = 3 - (typed W x).card :=
  ((OS.Supply.initial c.stage.cubic c.outside c.wf).count x hx).symm.trans (OS.slot_count hx)

private theorem label (hx : x < W.length) {v : V} (hv : v ∈ G.nb (g x) ∩ S) :
    ∃ j ∈ ports, f j = v := by
  obtain ⟨he,hs⟩ := mem_inter.mp hv
  have eq := c.inside.verts
  rw [G.restrict_verts c.sub] at eq
  rw [eq] at hs
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
  have h := OS.outside_card c.stage.cubic c.inside well (mem_range.mp hj)
  have pos : 0 < (G.nb (f j) \ S).card :=
    card_pos.mpr ⟨g x,mem_sdiff.mpr ⟨G.symm he,c.off hx⟩⟩
  have good : ∀ k ∈ range R.length, (typed R k).card < 3 → k ∈ ports := by decide +kernel
  exact ⟨j,good _ hj (by omega),rfl⟩

private theorem marked (hx : x < W.length) (hd : (typed W x).card < 3) :
    ∃ j ∈ ports, f j ∈ G.nb (g x) := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (G.nb (g x) ∩ S).card by rw [c.cross hx]; omega)
  obtain ⟨j,hj,rfl⟩ := c.label hx hv
  exact ⟨j,hj,(mem_inter.mp hv).1⟩

private theorem single (hi : i ∈ singles) : ∃ x, EndAt G W f g i x := by
  obtain ⟨_,hir,hd,_⟩ := info i hi
  have h := OS.outside_card c.stage.cubic c.inside well hir
  rw [hd] at h
  obtain ⟨v,hv⟩ := card_eq_one.mp h
  have he : v ∈ G.nb (f i) \ S := by rw [hv]; exact mem_singleton_self _
  obtain ⟨he,ho⟩ := mem_sdiff.mp he
  have hm : v ∈ G.verts \ S := mem_sdiff.mpr ⟨G.sub he,ho⟩
  have eq := c.outside.verts
  rw [G.restrict_verts sdiff_subset] at eq
  rw [eq] at hm
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  refine ⟨x,mem_range.mp hx,G.symm he,?_⟩
  intro y hy e
  apply c.outside.inj (mem_range.mpr hy) hx
  apply mem_singleton.mp
  rw [← hv]
  exact mem_sdiff.mpr ⟨G.symm e,c.off hy⟩

private theorem separate (hi : i ∈ singles) (hj : j ∈ singles) (ne : i ≠ j)
    (ex : EndAt G W f g i x) (ey : EndAt G W f g j y) : x ≠ y := by
  rintro rfl
  exact no_common c.stage c.prior c.inside hi (info _ hj).1 ne (c.off ex.idx) ex.adj ey.adj

private theorem degree (hi : i ∈ singles) (e : EndAt G W f g i x) :
    (typed W x).card = 2 := by
  have eq : G.nb (g x) ∩ S = {f i} := by
    apply Subset.antisymm
    · intro v hv
      obtain ⟨j,hj,rfl⟩ := c.label e.idx hv
      by_cases h : i = j
      · rw [h]; exact mem_singleton_self _
      exact (no_common c.stage c.prior c.inside hi hj h (c.off e.idx) e.adj
        (mem_inter.mp hv).1).elim
    exact singleton_subset_iff.mpr (mem_inter.mpr ⟨e.adj,c.inside.on_shore (info _ hi).2.1⟩)
  have h := c.cross e.idx
  rw [eq,card_singleton] at h
  omega

private theorem tip_plain (hi : i ∈ tips) (e : EndAt G W f g i x) : plain W x := by
  refine ⟨c.degree (from_tip _ hi) e,?_⟩
  intro y hy z hz h
  have ly := c.next e.idx hy
  have lz := c.next e.idx hz
  exact no_triangle c.stage c.prior c.inside hi (c.off e.idx) (c.off ly) (c.off lz)
    e.adj (c.step e.idx hy) (c.step e.idx hz) (G.symm (c.step lz h))

private theorem tip_lone (ij : tips = [i,j] ∨ tips = [j,i])
    (ex : EndAt G W f g i x) (ey : EndAt G W f g j y) : lone W x y := by
  have pair : ∀ k, k ∈ tips ↔ k = i ∨ k = j := by
    intro k
    rcases ij with h|h <;> simp [h,or_comm]
  have hi := (pair i).mpr (Or.inl rfl)
  intro v hv hd
  have lv := c.next ex.idx hv
  obtain ⟨k,hk,ek⟩ := c.marked lv hd
  have ne : i ≠ k := by
    rintro rfl
    have eq := ex.unique _ lv ek
    exact G.ne (c.step ex.idx hv) (congrArg g eq.symm)
  by_cases h : k ∈ tips
  · have eq := ((pair _).mp h).resolve_left ne.symm
    exact ey.unique _ lv (eq ▸ ek)
  exact (no_step c.stage c.prior c.inside (from_tip _ hi) hk ne (c.off ex.idx) (c.off lv)
    ex.adj ek (c.step ex.idx hv) (one _ hi _ hk h)).elim

private theorem side_quiet (hi : i ∈ sides) (e : EndAt G W f g i x) : quiet W x := by
  have hi' := from_side _ hi
  refine ⟨c.degree hi' e,?_⟩
  intro y hy hd z hz h
  have ly := c.next e.idx hy
  have lz := c.next e.idx hz
  obtain ⟨k,hk,ek⟩ := c.marked ly hd
  have xy := c.step e.idx hy
  have ne : i ≠ k := by
    rintro rfl
    exact G.ne xy (congrArg g (e.unique _ ly ek).symm)
  have no := side _ hi _ hk ne
  unfold via at no
  split at no
  · exact no_two c.stage c.prior c.inside hi' hk ne (c.off e.idx) (c.off ly) (c.off lz)
      e.adj ek (c.step e.idx hz) (c.step lz h) (G.ne xy) no
  exact no_step c.stage c.prior c.inside hi' hk ne (c.off e.idx) (c.off ly) e.adj ek xy no

private theorem far (hi : i ∈ tips) (hj : j ∈ sides)
    (ex : EndAt G W f g i x) (ey : EndAt G W f g j y) :
    x ≠ y ∧ ∀ z ∈ typed W x, y ∉ typed W z := by
  have diff : ∀ u ∈ tips, ∀ v ∈ sides, u ≠ v := by decide
  have ne := diff _ hi _ hj
  have sep := c.separate (from_tip _ hi) (from_side _ hj) ne ex ey
  refine ⟨sep,?_⟩
  intro z hz h
  have lz := c.next ex.idx hz
  exact no_two c.stage c.prior c.inside (from_tip _ hi) (info _ (from_side _ hj)).1 ne
    (c.off ex.idx) (c.off ey.idx) (c.off lz) ex.adj ey.adj (c.step ex.idx hz)
    (c.step lz h) (fun eq => sep (c.outside.inj (mem_range.mpr ex.idx)
      (mem_range.mpr ey.idx) eq)) (two _ hi _ hj)

private theorem side_clear (ex : EndAt G W f g 8 x) (ey : EndAt G W f g 9 y)
    (hj : j ∈ sides) (ea : EndAt G W f g j a) : clear W x y a := by
  obtain ⟨h₁,h₂⟩ := c.far (by decide) hj ex ea
  obtain ⟨h₃,h₄⟩ := c.far (by decide) hj ey ea
  exact ⟨h₁,h₃,h₂,h₄⟩

theorem impossible (hw : W ∈ Short.forests true 8) : False := by
  obtain ⟨x,ex⟩ := c.single (i := 8) (by decide)
  obtain ⟨y,ey⟩ := c.single (i := 9) (by decide)
  obtain ⟨a,ea⟩ := c.single (i := 2) (by decide)
  obtain ⟨b,eb⟩ := c.single (i := 6) (by decide)
  exact c.separate (by decide) (by decide) (by decide) ea eb
    (checked _ hw x (List.mem_range.mpr ex.idx) (c.tip_plain (by decide) ex)
      y (List.mem_range.mpr ey.idx) (c.tip_plain (by decide) ey)
      (c.separate (by decide) (by decide) (by decide) ex ey)
      (c.tip_lone (.inl rfl) ex ey) (c.tip_lone (.inr rfl) ey ex)
      a (List.mem_range.mpr ea.idx) (c.side_quiet (by decide) ea) (c.side_clear ex ey (by decide) ea)
      b (List.mem_range.mpr eb.idx) (c.side_quiet (by decide) eb) (c.side_clear ex ey (by decide) eb))

end Both
end Twin

open Twin in
theorem out58 (H : G.LongStage) (pr : Prior G 58) (hs : S ⊆ G.verts)
    (m : (G.restrict S).Models (sheet 58).rows f)
    (hl : (G.restrict (G.verts \ S)).Linked 1)
    (hb : ¬ (G.restrict (G.verts \ S)).Filled) : False := by
  change (G.restrict S).Models R f at m
  have hp : G.verts \ S ⊂ G.verts := by
    have hv := m.on_shore (by decide : 0 < R.length)
    exact ⟨sdiff_subset,fun e => (mem_sdiff.mp (e (hs hv))).2 hv⟩
  have cut := (show (G.restrict S).Has R from ⟨f,m⟩).holes well
  rw [G.holes_restrict hs,H.cubic.boundary hs] at cut
  have hh : (G.restrict (G.verts \ S)).holes = 8 := by
    rw [G.holes_restrict hp.1,H.cubic.boundary hp.1,G.cross_compl hs,cut]
    decide +kernel
  obtain ⟨W,hw,g,mw⟩ := H.toHigh.forests (no4 := true) hp hl hb
    (by rw [hh]; decide) (fun _ => H.four_free)
  rw [hh] at hw
  exact Both.impossible ⟨H,pr,hs,m,mw,Short.forest_wf (by decide : 8 ≤ 10) hw⟩ hw

end Chroma.Oct
end

/- OctSpread -/
section
namespace Chroma.Oct.Hub
open Finset

variable {V : Type} [DecidableEq V] {W : Frame V} {a b : V} {q i : ℕ}
  {h : Bool} {v : ℕ → V}

private theorem spread_inj (p : Hub W a b q h v) :
    Set.InjOn v (↑(range (room q h)) : Set ℕ) := by
  rw [← hubRows_length]
  exact p.model.inj

private theorem spread_row (p : Hub W a b q h v) (hi : i < room q h) :
    W.nb (v i) ∩ hubSet q h v = (typed (hubRows q h) i).image v := by
  have hm : v i ∈ hubSet q h v := mem_image_of_mem v (mem_range.mpr hi)
  rw [← W.restrict_nb hm, p.model.nb i (by rwa [hubRows_length])]

private theorem spread_core (p : Hub W a b q h v) (hi : i < q) :
    (W.nb (v i) ∩ hubSet q h v).card = if h && i < 2 then 3 else 2 := by
  have hn := p.size
  have hq : q ≤ room q h := Nat.le_add_right _ _
  have hl : behind q i < q := by unfold behind; split <;> omega
  have hr : OS.roll q i < q := OS.roll_lt (by omega) _
  have hd : behind q i ≠ OS.roll q i := by
    unfold behind OS.roll
    split_ifs <;> omega
  have hm {j k : ℕ} (hj : j < room q h) (hk : k < room q h) (hne : j ≠ k) :
      v j ≠ v k := fun e => hne (p.spread_inj (mem_range.mpr hj) (mem_range.mpr hk) e)
  have hl' := hl.trans_le hq
  have hr' := hr.trans_le hq
  have ne := hm hl' hr' hd
  rw [p.spread_row (hi.trans_le hq),hubRows_core hi,image_insert,image_insert]
  split
  · next he =>
    have he' : q+i < room q h := by
      simp at he
      simp [room,he]
    have le := hm hl' he' (by omega)
    have re := hm hr' he' (by omega)
    simp [ne,le,re]
  · simp [ne]

private theorem spread_tip (p : Hub W a b q true v) (hi : i < 2) :
    (W.nb (v (q+i)) ∩ hubSet q true v).card = 1 := by
  rw [p.spread_row (show q+i < q+2 by omega),hubRows_tip hi,image_singleton,card_singleton]

private theorem spread_bound (p : Hub W a b q h v) (t : Two W a b)
    (hi : i < room q h) : (W.nb (v i) \ hubSet q h v).card ≤ 1 := by
  have := card_sdiff_add_card_inter (W.nb (v i)) (hubSet q h v)
  by_cases core : i < q
  · have hi' := p.spread_core core
    have := W.bound (v i)
    split at hi' <;> omega
  cases h
  · exact (core hi).elim
  change i < q+2 at hi
  have ht : (W.nb (v i)).card ≤ 2 := by
    rcases (show i = q ∨ i = q+1 by omega) with rfl | rfl
    · rw [show v i = a from p.left]
      exact t.2.2.1
    · rw [show v (q+1) = b from p.right]
      exact t.2.2.2.1
  have ht' := p.spread_tip (i := i-q) (by omega)
  rw [show q+(i-q) = i by omega] at ht'
  omega

private theorem spread_count (p : Hub W a b q h v) :
    ∑ i ∈ range (room q h), (3 - (W.nb (v i) ∩ hubSet q h v).card) = room q h := by
  have hq := p.size
  cases h
  · change ∑ i ∈ range q, (3 - (W.nb (v i) ∩ hubSet q false v).card) = q
    have e (i : ℕ) (hi : i ∈ range q) :
        3 - (W.nb (v i) ∩ hubSet q false v).card = 1 := by
      rw [p.spread_core (mem_range.mp hi)]
      rfl
    rw [sum_congr rfl e,sum_const,card_range,smul_eq_mul,mul_one]
  let f := fun i => 3 - (W.nb (v i) ∩ hubSet q true v).card
  change ∑ i ∈ range (q+2), f i = q+2
  have first : ∑ i ∈ range 2, f i = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have hi' := mem_range.mp hi
    unfold f
    rw [p.spread_core (by omega)]
    simp [hi']
  have tail (i : ℕ) (hi : i ∈ range (q-2)) : f (2+i) = 1 := by
    have := mem_range.mp hi
    unfold f
    rw [p.spread_core (by omega)]
    simp
    split <;> omega
  have core : ∑ i ∈ range q, f i = q-2 := by
    rw [show q = 2+(q-2) by omega,sum_range_add,first,sum_congr rfl tail,
      sum_const,card_range,smul_eq_mul,mul_one]
    omega
  have tips (i : ℕ) (hi : i ∈ range 2) : f (q+i) = 2 := by
    unfold f
    rw [p.spread_tip (mem_range.mp hi)]
  rw [sum_range_add,core,sum_congr rfl tips,sum_const,card_range,smul_eq_mul]
  omega

private def Spoke (W : Frame V) (Z : Finset V) (x r : V) (S : Finset V) : Prop :=
  Disjoint S Z ∧ ((S = ∅ ∧ W.nb x ⊆ Z) ∨ W.Bridge S r x)

private theorem choose_spokes (p : Hub W a b q h v) (i : ℕ) :
    ∃ r S, i < room q h → Spoke W (hubSet q h v) (v i) r S := by
  by_cases hi : i < room q h
  · by_cases hs : W.nb (v i) ⊆ hubSet q h v
    · exact ⟨v i,∅,fun _ => ⟨disjoint_empty_left _,.inl ⟨rfl,hs⟩⟩⟩
    obtain ⟨r,hr,ho⟩ := not_subset.mp hs
    obtain ⟨S,b,d⟩ := p.exit i hi r hr ho
    exact ⟨r,S,fun _ => ⟨d,.inr b⟩⟩
  exact ⟨v i,∅,fun hi' => (hi hi').elim⟩

namespace Spoke
variable {Z S T : Finset V} {x y r z : V}

private theorem sub (g : Spoke W Z x r S) : S ⊆ W.verts := by
  rcases g.2 with ⟨rfl,_⟩ | d
  · exact empty_subset _
  exact d.sub

private theorem separate (g : Spoke W Z x r S) (k : Spoke W Z y z T) (hl : W.Linked 1)
    (hx : x ∈ Z) (hy : y ∈ Z) (hne : x ≠ y) : Disjoint S T := by
  rcases g.2 with ⟨rfl,_⟩ | d
  · exact disjoint_empty_left _
  rcases k.2 with ⟨rfl,_⟩ | e
  · exact disjoint_empty_right _
  apply disjoint_left.mpr
  intro w hw hw'
  have hsub : S ⊆ T := by
    by_contra h
    have hs : S ∩ T ⊂ (W.restrict S).verts := by
      rw [W.restrict_verts d.sub]
      exact ⟨inter_subset_left,fun f => h (f.trans inter_subset_right)⟩
    obtain ⟨u,hu,t,ht,hn⟩ := (d.left_linked hl).exists_exit hs ⟨w,mem_inter.mpr ⟨hw,hw'⟩⟩
    obtain ⟨_,ht',htS⟩ := W.restrict_mem.mp ht
    have hT : t ∉ T := fun ht => hn (mem_inter.mpr ⟨htS,ht⟩)
    have eq := (e.only (mem_inter.mp hu).2 hT ht').2
    exact disjoint_left.mp g.1 htS (eq.symm ▸ hy)
  exact hne (e.only (hsub d.src) (disjoint_right.mp k.1 hx) d.edge).2

private theorem excess (g : Spoke W Z x r S) (d : W.Bridge S r x)
    (bound : (W.nb x \ Z).card ≤ 1) : W.nb x \ Z = {r} := by
  have hr := mem_sdiff.mpr ⟨W.symm d.edge,disjoint_left.mp g.1 d.src⟩
  ext u
  rw [mem_singleton]
  exact ⟨fun h => card_le_one_iff.mp bound h hr,fun e => e.symm ▸ hr⟩

private theorem enter (g : Spoke W Z x r S) (bound : (W.nb x \ Z).card ≤ 1)
    {u : V} (hu : u ∈ W.nb x) (ho : u ∉ Z) : u ∈ S := by
  rcases g.2 with ⟨_,hs⟩ | d
  · exact (ho (hs hu)).elim
  have he := mem_sdiff.mpr ⟨hu,ho⟩
  rw [g.excess d bound,mem_singleton] at he
  exact he.symm ▸ d.src

private theorem leave (g : Spoke W Z x r S)
    {u w : V} (hu : u ∈ S) (hw : w ∈ W.nb u) (ho : w ∉ S) : w = x := by
  rcases g.2 with ⟨rfl,_⟩ | d
  · exact (notMem_empty _ hu).elim
  exact (d.only hu ho hw).2

private theorem cost (g : Spoke W Z x r S) (s : W.Shade) (bound : (W.nb x \ Z).card ≤ 1) :
    3 - (W.nb x).card + (∑ u ∈ S, (3 - (W.nb u).card)) =
      3 - (W.nb x ∩ Z).card + ((W.restrict S).holes - 2) := by
  rw [W.holes_restrict g.sub]
  rcases g.2 with ⟨rfl,hs⟩ | d
  · rw [inter_eq_left.mpr hs]
    simp [Frame.boundary]
  have h := card_sdiff_add_card_inter (W.nb x) Z
  rw [g.excess d bound,card_singleton] at h
  have e := W.boundary_eq S
  rw [d.cross_eq_one] at e
  have := W.bound x
  have := s.boundary S d.sub ⟨r,d.src⟩
  omega

end Spoke

variable {r : ℕ → V} {U : ℕ → Finset V}

private theorem spread_cover (p : Hub W a b q h v) (hl : W.Linked 1) (t : Two W a b)
    (g : ∀ i < room q h, Spoke W (hubSet q h v) (v i) (r i) (U i)) :
    W.verts = hubSet q h v ∪ (range (room q h)).biUnion U := by
  have sub : hubSet q h v ∪ (range (room q h)).biUnion U ⊆ W.verts := by
    refine union_subset p.sub ?_
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact (g i (mem_range.mp hi)).sub hx
  apply Subset.antisymm _ sub
  by_contra hn
  have h0 : 0 < room q h := by
    have := p.size
    unfold room
    omega
  have hz : v 0 ∈ hubSet q h v := mem_image_of_mem v (mem_range.mpr h0)
  obtain ⟨x,hx,y,hy,ho⟩ := hl.exists_exit ⟨sub,hn⟩ ⟨v 0,mem_union_left _ hz⟩
  apply ho
  rcases mem_union.mp hx with hx | hx
  · by_cases he : y ∈ hubSet q h v
    · exact mem_union_left _ he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hi' := mem_range.mp hi
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,(g i hi').enter (p.spread_bound t hi') hy he⟩)
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  by_cases he : y ∈ U i
  · exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,he⟩)
  rw [(g i (mem_range.mp hi)).leave hx hy he]
  exact mem_union_left _ (mem_image_of_mem v hi)

private theorem spread_cost (p : Hub W a b q h v) (s : W.Shade) (t : Two W a b)
    (g : ∀ i < room q h, Spoke W (hubSet q h v) (v i) (r i) (U i))
    (d : (↑(range (room q h)) : Set ℕ).PairwiseDisjoint U)
    (cover : W.verts = hubSet q h v ∪ (range (room q h)).biUnion U) :
    W.holes = room q h + ∑ i ∈ range (room q h), ((W.restrict (U i)).holes - 2) := by
  have dis : Disjoint (hubSet q h v) ((range (room q h)).biUnion U) := by
    apply disjoint_left.mpr
    intro x hx hu
    obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hu
    exact disjoint_left.mp (g i (mem_range.mp hi)).1 hxi hx
  have hit (i : ℕ) (hi : i ∈ range (room q h)) :=
    (g i (mem_range.mp hi)).cost s (p.spread_bound t (mem_range.mp hi))
  rw [Frame.holes,cover,sum_union dis,sum_biUnion d,hubSet,sum_image p.spread_inj,
    ← sum_add_distrib,sum_congr rfl hit,sum_add_distrib,p.spread_count]

/-- The ring, with or without its two marked leaves, and all the shores
cut off by its outgoing bridges partition the frame. Each attached shore
uses one slot at either endpoint of the bridge. -/
theorem spread (p : Hub W a b q h v) (hl : W.Linked 1) (s : W.Shade) (t : Two W a b) :
    ∃ r U, Spread W a b q h v r U := by
  choose r U g using p.choose_spokes
  have d : (↑(range (room q h)) : Set ℕ).PairwiseDisjoint U := by
    intro i hi j hj ne
    exact (g i (mem_range.mp hi)).separate (g j (mem_range.mp hj)) hl
      (mem_image_of_mem v hi) (mem_image_of_mem v hj) (fun e => ne (p.spread_inj hi hj e))
  have cover := p.spread_cover hl t g
  exact ⟨r,U,p,fun i hi => (g i hi).1,
    fun _ hi _ hj ne => d (mem_range.mpr hi) (mem_range.mpr hj) ne,
    cover,fun i hi => (g i hi).2,p.spread_cost s t g d cover⟩

end Chroma.Oct.Hub
end

/- OctSocket -/
section
/-! A good two-root panel realises an exterior coat for the packet
obtained by deleting the common parent. The colour of the parent is
fixed, and its only neighbour in the packet can take either of the
remaining finite hues. -/

namespace Chroma.Oct
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {S W : Finset V}
    {H : Packet} {f : ℕ → V} {k : ℕ} {x y a b r : V} {q c : V → Hue}

namespace Socket

/-- All deleted neighbours other than the parent carry the same mark. -/
private theorem marked_image {A B : Finset V} (h : A ⊆ B)
    (keep : ∀ v ∈ A, c v = q v) (lost : ∀ v ∈ B, v ∉ A → c v = topHue) :
    B.image c = if A.card = B.card then A.image q else insert topHue (A.image q) := by
  have eq : A.image c = A.image q := image_congr keep
  split
  · rename_i e
    rw [← eq_of_subset_of_card_le h e.ge,eq]
  rename_i e
  have hn : (B \ A).Nonempty :=
    sdiff_nonempty.mpr (fun u => e ((card_le_card h).antisymm (card_le_card u)))
  have add : (B \ A).image c = {topHue} := by
    obtain ⟨w,hw⟩ := hn
    have ht (v : V) (hv : v ∈ B \ A) : c v = topHue :=
      lost v (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2
    ext t
    rw [mem_image,mem_singleton]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ht v hv
    rintro rfl
    exact ⟨w,hw,ht w hw⟩
  rw [← sdiff_union_of_subset h,image_union,add,eq,singleton_union]

/-- At a panel vertex, restore the actual parent if adjacent. -/
private theorem extend (hc : G.Cubic) (hx : x ∈ W) (hv : x ∈ G.verts) (hy : y ∉ W)
    (hp : (G.restrict W).Proper q) (ho : ∀ v ∈ W, c v = q v)
    (ht : ∀ v ∈ (G.nb x).erase y, v ∉ W → c v = topHue)
    (loc : if y ∈ G.nb x then (G.restrict W).Front q x (c y)
           else (G.restrict W).Local q x) :
    c x ∉ (G.nb x).image c ∧ ((G.nb x).image c).card = 2 := by
  have sub : (G.restrict W).nb x ⊆ (G.nb x).erase y := by
    intro v h
    obtain ⟨_,e,hw⟩ := G.restrict_mem.mp h
    exact mem_erase.mpr ⟨fun eq => hy (eq ▸ hw),e⟩
  have img := marked_image sub (fun v h => ho v (G.restrict_mem.mp h).2.2)
    (fun v h hn => ht v h (fun hw => hn (G.restrict_mem.mpr ⟨hx,mem_of_mem_erase h,hw⟩)))
  rw [ho x hx]
  split at loc
  · rename_i he
    rw [← insert_erase he,image_insert,img,card_erase_of_mem he,hc x hv]
    by_cases hd : ((G.restrict W).nb x).card = 2 <;>
      simpa [Frame.Front,hd,hp.notMem_image x,and_assoc] using loc
  rename_i he
  rw [erase_eq_of_notMem he,hc x hv] at img
  rw [img]
  by_cases hd : ((G.restrict W).nb x).card = 3 <;>
    simpa [Frame.Local,hd,hp.notMem_image x] using loc

private theorem sights : ∀ t d e : Hue, t ≠ topHue → d ≠ t → e ≠ t →
    ((d = topHue ∧ e = topHue) ∨ (d ≠ topHue ∧ e ≠ topHue ∧ d ≠ e)) →
    ∀ u : Hue, u ≠ t → u ≠ topHue → ({u,d,e} : Finset Hue).card = 2 := by decide

private theorem paint (hc : G.Cubic) (hr : r ∈ S)
    (far : ∀ x ∈ G.nb r \ S, x = y) (e : y ∈ G.nb r \ S)
    (ha : a ∈ G.nb y \ S) (hb : b ∈ G.nb y \ S) (ne : a ≠ b)
    (p : Good (Panel (G.restrict (G.verts \ insert y S)) a b)) :
    ∃ c, Coat G S c ∧ (∀ v ∈ S, v ≠ r → c v = topHue) ∧ Repaint G S c r y 6 := by
  obtain ⟨A,B,⟨q,va,vb,hp,loc,fr⟩,parent,tf,special⟩ := p
  rw [ite_eq_right ne,← parent] at fr
  rw [← va,← vb] at special
  obtain ⟨u,uf,ud,_⟩ := sight_avoid A.2 A.2
  obtain ⟨ey,ys⟩ := mem_sdiff.mp e
  obtain ⟨ea,sa⟩ := mem_sdiff.mp ha
  obtain ⟨eb,sb⟩ := mem_sdiff.mp hb
  have na : a ≠ r := fun h => sa (h.symm ▸ hr)
  have nb : b ≠ r := fun h => sb (h.symm ▸ hr)
  have pair : (G.nb y).erase r = {a,b} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_erase.mpr ⟨na,ea⟩)
      (singleton_subset_iff.mpr (mem_erase.mpr ⟨nb,eb⟩))) ?_
    rw [card_erase_of_mem (G.symm ey),hc y (G.sub ey),card_pair ne]
  let W := G.verts \ insert y S
  let c (v : V) := if v = y then A.2 else if v ∈ S then
    (if v = r then u else topHue) else q v
  have cy : c y = A.2 := ite_eq_left rfl
  have cr : c r = u := by simp [c,hr,G.ne ey]
  have out (v : V) (hv : v ∈ W) : c v = q v := by
    have hn := mem_sdiff.mp hv
    simp only [mem_insert,not_or] at hn
    simp [c,hn.2.1,hn.2.2]
  have fixed (v : V) (h : v ∈ S) (d : v ≠ r) : c v = topHue := by
    have n : v ≠ y := fun eq => ys (eq ▸ h)
    simp [c,h,d,n]
  have aw : a ∈ W := mem_sdiff.mpr ⟨G.sub ea,by simp [(G.ne ea).symm,sa]⟩
  have bw : b ∈ W := mem_sdiff.mpr ⟨G.sub eb,by simp [(G.ne eb).symm,sb]⟩
  have seen : ∀ t : Hue, t ≠ c y → t ≠ topHue →
      (insert t (((G.nb y).erase r).image c)).card = 2 := by
    rw [cy,pair,image_insert,image_singleton,out a aw,out b bw]
    exact sights _ _ _ tf fr.1.1 fr.2.1 special
  refine ⟨c,?_,fixed,topHue,⟨by rwa [cy],rfl⟩,seen⟩
  intro x hx
  by_cases xy : x = y
  · subst x
    rw [← insert_erase (G.symm ey),image_insert,cr]
    refine ⟨?_,seen u (by rwa [cy]) uf⟩
    rw [pair,image_insert,image_singleton,cy,out a aw,out b bw]
    simp [ud.symm,fr.1.1.symm,fr.2.1.symm]
  obtain ⟨xv,xs⟩ := mem_sdiff.mp hx
  have xw : x ∈ W := mem_sdiff.mpr ⟨xv,by simp [xy,xs]⟩
  apply extend hc xw xv (show y ∉ W by simp [W]) hp out
  · intro v hv h
    obtain ⟨n,ev⟩ := mem_erase.mp hv
    have vs : v ∈ S := by_contra fun hs => h (mem_sdiff.mpr ⟨G.sub ev,by simp [n,hs]⟩)
    apply fixed v vs
    rintro rfl
    exact xy (far x (mem_sdiff.mpr ⟨G.symm ev,xs⟩))
  split
  · rename_i he
    have xr : x ≠ r := fun h => xs (h.symm ▸ hr)
    have h : x ∈ ({a,b} : Finset V) := pair ▸ mem_erase.mpr ⟨xr,G.symm he⟩
    rw [cy]
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact fr.1
    exact fr.2
  rename_i he
  exact loc x (mem_inter.mpr ⟨xv,xw⟩) (fun h => he (h.symm ▸ G.symm ea))
    (fun h => he (h.symm ▸ G.symm eb))

end Socket

theorem socket (z : G.LongStage) (hs : S ⊆ G.verts)
    (m : (G.restrict S).Models H.rows f) (form : H.Sound) (win : H.Wins)
    (hk : k < H.rows.length) (mode : H.mode k = 6)
    (other : ∀ i < H.rows.length, i ≠ k → H.mode i ∈ [0,3])
    (e : y ∈ G.nb (f k) \ S) (ha : a ∈ G.nb y \ S) (hb : b ∈ G.nb y \ S)
    (ne : a ≠ b) (p : Good (Panel (G.restrict (G.verts \ insert y S)) a b)) : False := by
  have hd : (typed H.rows k).card = 2 := by
    have h := form.sizes k hk
    dsimp only at h
    omega
  have hn := m.far_count z.cubic form.wf hk
  obtain ⟨w,hw⟩ := card_eq_one.mp (show (G.nb (f k) \ S).card = 1 by omega)
  have far (x : V) (hx : x ∈ G.nb (f k) \ S) : x = y :=
    (mem_singleton.mp (hw ▸ hx)).trans (mem_singleton.mp (hw ▸ e)).symm
  obtain ⟨c,coat,fix,rep⟩ := Socket.paint z.cubic (m.on_shore hk) far e ha hb ne p
  have only (i : ℕ) (hi : H.Moves i) : i = k := by
    by_contra h
    have t := other i hi.1 h
    simp [hi.2.1,hi.2.2] at t
  have ready : Ready G H S f c := by
    refine ⟨coat,?_,?_⟩
    · intro i hi h0
      apply fix _ (m.on_shore hi)
      intro he
      have h := m.inj (mem_range.mpr hi) (mem_range.mpr hk) he
      subst i
      omega
    intro i hi x hx
    obtain rfl := only i hi
    rw [far x hx,mode]
    exact rep
  have sep : Separate G H f S :=
    fun i hi j hj _ _ _ => (only i hi).trans (only j hj).symm
  exact z.least.bad (ready.fill z.cubic hs m form sep win).paint

end Chroma.Oct
end

/- OctFront -/
section
namespace Chroma.Oct
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V} {H : Packet}
    {R : Table} {f : ℕ → V} {k i y : ℕ} {a b : V}

theorem out_calm (z : G.LongStage) (hs : S ⊆ G.verts)
    (m : (G.restrict S).Models H.rows f) (form : H.Sound) (ok : Calm H)
    (sep : Separate G H f S) (win : H.Wins) : ¬ (G.restrict (G.verts \ S)).Filled := by
  intro he
  obtain ⟨c,h⟩ := ready_calm z hs m form ok he
  exact z.least.bad (h.fill z.cubic hs m form sep win).paint

theorem out_focus (z : G.LongStage) (hs : S ⊆ G.verts)
    (m : (G.restrict S).Models H.rows f) (form : H.Sound) (hk : Focus H k)
    (sep : Separate G H f S) (win : H.Wins) (hl : (G.restrict (G.verts \ S)).Linked 1)
    (hb : ¬ (G.restrict (G.verts \ S)).Filled) : False := by
  obtain ⟨c,h⟩ := ready_focus z hs m form hk hl hb
  exact z.least.bad (h.fill z.cubic hs m form sep win).paint

theorem out_dual (z : G.LongStage) (hs : S ⊆ G.verts) (hk : k < 84)
    (m : (G.restrict S).Models (sheet k).rows f)
    (hn : planY k = none) (h0 : k ≠ 0) (h58 : k ≠ 58) (h83 : k ≠ 83)
    (hl : (G.restrict (G.verts \ S)).Linked 1)
    (hb : ¬ (G.restrict (G.verts \ S)).Filled) : False := by
  obtain ⟨q,hr,hp,hw,u,hu,others⟩ := dual_table k hk hn h0 h58 h83
  rw [← hr] at m
  apply out_focus z hs m hp hu _ hw hl hb
  have only {x} (h : q.Moves x) : x = u := by
    by_contra ne
    have o := others x h.1 ne
    simp only [List.mem_cons,List.not_mem_nil,or_false] at o
    exact o.elim h.2.1 h.2.2
  exact fun _ h _ h' _ _ _ => (only h).trans (only h').symm

private theorem port_defect {x p : V} (h : x ∈ G.nb p \ S) (inside : p ∈ S) :
    x ∈ (G.restrict (G.verts \ S)).verts ∧
    ((G.restrict (G.verts \ S)).nb x).card ≤ 2 := by
  obtain ⟨he,no⟩ := mem_sdiff.mp h
  have hx := mem_sdiff.mpr ⟨G.sub he,no⟩
  refine ⟨mem_inter.mpr ⟨G.sub he,hx⟩,?_⟩
  have lt : ((G.restrict (G.verts \ S)).nb x).card < (G.nb x).card :=
    card_lt_card ⟨G.restrict_sub _ _,fun sub =>
      (mem_sdiff.mp (G.restrict_mem.mp (sub (G.symm he))).2.2).2 inside⟩
  have := G.bound x
  omega

theorem unequal_exit (z : G.LongStage) {x : V} (hx : x ∈ S) (ha : a ∈ G.nb x \ S)
    (hb : b ∈ G.nb x \ S) (ne : a ≠ b) :
    Two (G.restrict (G.verts \ S)) a b ∧
      Disjoint ((G.restrict (G.verts \ S)).nb a) ((G.restrict (G.verts \ S)).nb b) := by
  obtain ⟨va,da⟩ := port_defect ha hx
  obtain ⟨vb,db⟩ := port_defect hb hx
  refine ⟨⟨va,vb,da,db,fun e => (ne e).elim⟩,disjoint_left.mpr ?_⟩
  intro c ac bc
  have xa := (mem_sdiff.mp ha).1
  have xb := (mem_sdiff.mp hb).1
  have na := G.restrict_sub _ _ ac
  have nb := G.restrict_sub _ _ bc
  have diff : x ≠ c := fun e => (mem_sdiff.mp (G.restrict_mem.mp ac).2.2).2 (e ▸ hx)
  let u (i : ℕ) := if i = 0 then x else if i = 1 then a else if i = 2 then c else b
  apply z.four_free
  refine ⟨u,by decide,?_,?_⟩
  · intro i hi j hj e
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have nd : [x,a,c,b].Nodup := by simp [diff,G.ne xa,G.ne xb,ne,G.ne na,(G.ne nb).symm]
    interval_cases i <;> interval_cases j <;> simp [u] at e ⊢ <;> simp at nd <;> grind
  intro i hi
  interval_cases i
  · exact xa
  · exact na
  · exact G.symm nb
  exact G.symm xb

end Chroma.Oct
end

/- OctBranchEnd -/
section
namespace Chroma.Oct.Kept
open Ten Ink Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {A : Packet} {v : ℕ → V}
  {S : Finset V} {k : ℕ}

theorem separated (h : (flat A).Sound) (no : Excluded G A)
    (c : G.Copy A.rows v) (m : (G.restrict S).Models A.rows v) :
    Separate G A v S := by
  have block (i j) (hi : A.Moves i) (hj : A.Moves j) (lt : i < j)
      (x) (hx : x ∉ S) (ei : x ∈ G.nb (v i)) (ej : x ∈ G.nb (v j)) : False := by
    let w (a : ℕ) := if a = 0 then v i else if a = 1 then x else v j
    have e : Extra G (flat A) v i j 2 w := by
      refine ⟨port.mpr (mem_ports.mpr ⟨hi.1,hi.2.2⟩),port.mpr (mem_ports.mpr ⟨hj.1,hj.2.2⟩),
        lt.ne,by decide,rfl,rfl,?_,?_,?_,by simp⟩
      · have ne : v i ≠ v j := fun he =>
          lt.ne (c.inj (mem_range.mpr hi.1) (mem_range.mpr hj.1) he)
        intro a ha b hb eq
        have ha' := mem_range.mp ha
        have hb' := mem_range.mp hb
        interval_cases a <;> interval_cases b <;>
          simp [w,ne,ne.symm,G.ne ei,G.ne ej,(G.ne ei).symm,(G.ne ej).symm] at eq ⊢
      · intro a ha
        interval_cases a
        · exact ei
        exact G.symm ej
      intro a ha hb t ht he
      rw [show a = 1 by omega] at he
      change x = v t at he
      exact hx (he.symm ▸ m.on_shore ht)
    obtain ⟨u,q⟩ := Growth.copyEar h c e
    exact no _ (common hi hj lt) u q
  intro i hi j hj x hx ej
  obtain ⟨ei,hx⟩ := mem_sdiff.mp hx
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact block i j hi hj lt x hx ei ej
  exact block j i hj hi gt x hx ej ei

theorem step (H : G.LongStage) (hc : shape A = true) (hs : A.Sound) (hw : A.Wins)
    (no : Excluded G A) : ∀ v, ¬ G.Copy A.rows v := by
  intro v c
  obtain ⟨lo,hi,ok,⟨i,f⟩,h⟩ := formed hc hs
  have m := induced H.cubic h no c
  have sep := separated h no c m
  have bad := out_calm H c.verts m hs ok sep hw
  apply out_focus H c.verts m hs f sep hw _ bad
  by_contra fail
  have eq := cut H.cubic h c.verts m
  obtain ⟨sz,i,j,t,hi,hj,ht,lt,lt',b,u,q⟩ :=
    grow_split H c.verts m h lo (eq.le.trans hi) fail
  exact no _ (plug hi hj ht lt lt' (sz.trans eq.le) b) u q

theorem verify_ok {p : Table → ℕ → Bool} {T : List Table} {Z : List ℕ}
    (h : verify p T Z = true) : ∀ R ∈ T, ∃ z, p R z = true := by
  induction T generalizing Z with
  | nil => simp
  | cons R T ih =>
    cases Z with
    | nil => contradiction
    | cons z Z =>
      rw [verify,Bool.and_eq_true] at h
      intro Q hQ
      rcases List.mem_cons.mp hQ with rfl | hQ
      · exact ⟨z,h.1⟩
      exact ih h.2 _ hQ

theorem follow_ok {R : Table} {a : ℕ} (h : follow R a = true)
    (no : ∀ u, ¬ G.Copy (load a).rows u) : ∀ v, ¬ G.Copy R v :=
  fun _ c => no _ (Reject.fits_sound c h)

theorem tree_ok (H : G.LongStage) (pr : Prior G k) {codes : ℕ → List ℕ} {d a : ℕ}
    (h : tree codes k d a = true) : ∀ v, ¬ G.Copy (load a).rows v := by
  induction d generalizing a with
  | zero => contradiction
  | succ d ih =>
    rw [tree,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨form,win⟩ := packets a h.1.1
    apply step H h.1.2 form win
    intro R hR
    obtain ⟨z,hz⟩ := verify_ok h.2 R hR
    rw [test] at hz
    split at hz
    · rw [Bool.and_eq_true] at hz
      exact follow_ok hz.1 (ih hz.2)
    exact reject_sound H pr hz

end Chroma.Oct.Kept
end

/- OctKept -/
section
namespace Chroma.Oct
open Kept
variable {V : Type} [DecidableEq V] {G : Frame V} {k : ℕ}

/-- The surviving first extensions also contradict the induction hypothesis. -/
theorem remove_kept (H : G.LongStage) (pr : Prior G k) (i : ℕ) (hi : i < keepN)
    (eq : keepK i = k) : ∀ v, ¬ G.Copy (keepR i) v := by
  subst k
  obtain ⟨codes,idx,h⟩ := covered i hi
  rw [root,Bool.and_eq_true] at h
  exact follow_ok h.1 (tree_ok H pr h.2)

end Chroma.Oct
end

/- OctPlace84 -/
section
namespace Chroma.Oct
open Ten
variable {V : Type} [DecidableEq V] {G : Frame V} {k : ℕ} {v : ℕ → V}

theorem peace84 (H : G.LongStage) (hk : k < 84) (pr : Prior G k)
    (c : G.Copy (sheet k).core.rows v) : Peace G (sheet k).core v :=
  (extra84 H hk pr (remove_kept H pr)).1.peace (models k hk).1 c

/-- Preserve the chosen embedding. Only the last row needs a restriction
on the chosen root outside the cycle. -/
theorem place84 (H : G.LongStage) (hk : k < 84) (pr : Prior G k)
    (c : G.Copy (sheet k).core.rows v)
    (last : k = 83 → Straight G (sheet k).core v) :
    ∃ S f, Cage G (sheet k).core S f ∧
      ∀ i < (sheet k).core.rows.length, f (i,0) = v i := by
  have h := (models k hk).1
  have p := peace84 H hk pr c
  apply place H.cubic h c p
  by_cases e : k = 83
  · exact last e
  intro i hi d x hx miss tri
  obtain ⟨u,cu⟩ := Growth.attached H.cubic h c p hi d hx miss tri
  exact (extra84 H hk pr (remove_kept H pr)).2 e i hi d u cu

end Chroma.Oct
end

/- T5Pair -/
section
namespace Chroma.Ten
open Finset OS
variable {V : Type} [DecidableEq V] {G : Frame V}
    {S : Finset V} {v u w : ℕ → V} {f : ℕ × ℕ → V}

namespace T5Pair

private def appendTwo (v : ℕ → V) (n : ℕ) (a b : V) (i : ℕ) : V :=
  if i < n then v i else if i = n then a else b

omit [DecidableEq V] in
private theorem append_inj {n : ℕ} {a b : V}
    (h : Set.InjOn v (↑(range n) : Set ℕ))
    (ha : ∀ i < n, a ≠ v i) (hb : ∀ i < n, b ≠ v i) (hab : a ≠ b) :
    Set.InjOn (appendTwo v n a b) (↑(range (n+2)) : Set ℕ) := by
  intro i hi j hj e
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  unfold appendTwo at e
  split_ifs at e with h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  · exact h (mem_range.mpr h₁) (mem_range.mpr h₂) e
  · exact (ha _ h₁ e.symm).elim
  · exact (hb _ h₁ e.symm).elim
  · exact (ha _ (by omega) e).elim
  · omega
  · exact (hab e).elim
  · exact (hb _ (by omega) e).elim
  · exact (hab e.symm).elim
  omega

private theorem copy_of_edges {s : Table} {p : ℕ → ℕ → Prop}
    (h : Set.InjOn v (↑(range s.length) : Set ℕ))
    (full : ∀ i < s.length, (typed s i).Nonempty)
    (cover : ∀ i < s.length, ∀ j ∈ typed s i, p i j ∨ p j i)
    (edges : ∀ i j, p i j → v j ∈ G.nb (v i)) : G.Copy s v := by
  have adj (i : ℕ) (hi : i < s.length) (j : ℕ) (hj : j ∈ typed s i) :
      v j ∈ G.nb (v i) := (cover i hi j hj).elim (edges i j) (fun e => G.symm (edges j i e))
  refine ⟨?_,h,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj⟩ := full i (mem_range.mp hi)
    exact G.src (adj i (mem_range.mp hi) j hj)
  intro i hi x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact adj i hi j hj

private theorem align_prefix {P : Core} (h : G.Near 10 v) (t : (G.turns 10 v).card = 2)
    (copy : G.Copy P.rows u) (eq : ∀ i < 10, u i = v i) : Align G P 10 u := by
  have ht : G.turns 10 u = G.turns 10 v := by
    ext i
    rw [Frame.mem_turns,Frame.mem_turns]
    by_cases hi : i < 10
    · rw [eq i hi,eq _ (roll_lt h.pos i)]
    simp only [hi,false_and]
  refine ⟨copy,⟨⟨h.size,?_,?_⟩,h.big,?_,h.least,?_⟩,by rw [ht,t]⟩
  · intro i hi j hj e
    rw [eq i (mem_range.mp hi),eq j (mem_range.mp hj)] at e
    exact h.inj hi hj e
  · intro i hi
    rw [eq i hi,eq _ (roll_lt h.pos i)]
    exact h.edge i hi
  · obtain ⟨i,hi,hh⟩ := h.hit
    exact ⟨i,hi,by rw [eq i hi]; exact hh⟩
  rw [ht]
  exact h.best

private def tipEdge (i j : ℕ) : Prop :=
  (i < 10 ∧ j = roll 10 i) ∨ (i = 0 ∧ j = 10) ∨ (i = 1 ∧ j = 10) ∨
    (i = 5 ∧ j = 11) ∨ (i = 6 ∧ j = 11)

private theorem tips (H : G.LongStage) (h : G.Near 10 v) (t : G.turns 10 v = {0,5})
    {a b : V} (ha : a ∈ G.nb (v 0)) (ha' : a ∈ G.nb (v 1))
    (hb : b ∈ G.nb (v 5)) (hb' : b ∈ G.nb (v 6)) :
    Align G T5 10 (appendTwo v 10 a b) := by
  have h0 : 0 ∈ G.turns 10 v := by rw [t]; decide
  have h5 : 5 ∈ G.turns 10 v := by rw [t]; decide
  have hh := append_inj h.inj (h.turn_out H (by decide : 0 < 10) ha ha')
    (h.turn_out H (by decide : 5 < 10) hb hb')
    (h.turn_distinct H h0 h5 (by decide) ha ha' hb hb')
  refine align_prefix h (by rw [t]; decide) ?_ (fun i hi => ite_eq_left hi)
  refine copy_of_edges (p := tipEdge) hh (by decide +kernel)
    (by unfold tipEdge; decide +kernel) ?_
  rintro i j (⟨hi,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · simp only [appendTwo,roll_lt h.pos i,hi,↓reduceIte]
    exact h.edge i hi
  · exact ha
  · exact ha'
  · exact hb
  exact hb'

/-- Reflection fixing the two triangular edges as sets.  The tips keep
their labels, while the new path goes from old position 9 to old position 7. -/
private theorem reflect (H : G.LongStage) (h : G.Near 10 v) (t : G.turns 10 v = {0,5})
    (ht : ∀ b, Align G T5 10 b → T5.issue G b) :
    ∃ b, Align G T5 10 b ∧ T5.issue G b ∧ ∃ w, Extra G T5 b 9 7 3 w := by
  obtain ⟨a,⟨ha,ha',_⟩,_⟩ := h.turn_third H (show 0 ∈ G.turns 10 v by rw [t]; decide)
  obtain ⟨b,⟨hb,hb',_⟩,_⟩ := h.turn_third H (show 5 ∈ G.turns 10 v by rw [t]; decide)
  have d := tips H h t ha ha' hb hb'
  refine ⟨_,d,ht _ d,?_⟩
  obtain ⟨hr,tr,_⟩ := h.reindex (r := 0) (by decide) true
  have e := tips H hr (by rw [tr,t]; decide +kernel) ha' ha hb' hb
  obtain ⟨z,p⟩ := ht _ e
  refine ⟨z,⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide,p.pos,p.first,p.last,
    p.inj,p.edge,?_,by omega⟩
  intro k hk hk' i hi
  change i < 12 at hi
  have inv : ∀ i < 10, Frame.turnPoint 10 0 true i < 10 ∧
      Frame.turnPoint 10 0 true (Frame.turnPoint 10 0 true i) = i := by decide +kernel
  by_cases he : i < 10
  · obtain ⟨hi',hi''⟩ := inv i he
    have hp := p.outside k hk hk' _ (show Frame.turnPoint 10 0 true i < 12 by omega)
    simpa only [appendTwo,hi',hi'',he,↓reduceIte] using hp
  simpa only [appendTwo,he,↓reduceIte] using p.outside k hk hk' i hi

omit [DecidableEq V] in
private theorem as_ear {i j : ℕ} (hi : i < 10) (hj : j < 10) (p : Extra G T5 v i j 3 w) :
    G.Ear 10 v i j 3 w :=
  ⟨hi,hj,p.ne,p.pos,p.first,p.last,p.inj,p.edge,
    fun k hk hl a ha => p.outside k hk hl a (show a < 12 by omega),by omega⟩

/-- An intersection gives a common edge by the degree bound.  The pentagons
are distinct since only the first one contains the old vertex 2. -/
private theorem disjoint (hf : G.NoEvenBelow 10) (h : G.Circuit 10 v)
    (p : Extra G T5 v 2 4 3 u) (q : Extra G T5 v 9 7 3 w) :
    ∀ i ≤ 3, ∀ j ≤ 3, u i ≠ w j := by
  obtain ⟨x,hx,ux,vx⟩ := (as_ear (by decide) (by decide) p).gap_circuit h (by decide)
  obtain ⟨y,hy,wy,vy⟩ := (as_ear (by decide) (by decide) q).gap_circuit h (by decide)
  have hn : (range 5).image x ≠ (range 5).image y := by
    intro eq
    have vs : v 2 ∈ (range 5).image x := (vx _ (by decide : 2 < 10)).mpr (OnGap.left (by decide))
    rw [eq] at vs
    have := (vy _ (by decide : 2 < 10)).mp vs
    exact (show ¬ OnGap 10 9 7 2 by unfold OnGap; decide) this
  intro i hi j hj e
  have hs : ((range 5).image x ∩ (range 5).image y).Nonempty :=
    ⟨_,mem_inter.mpr ⟨ux i hi,e.symm ▸ wy j hj⟩⟩
  change G.Circuit 5 x at hx
  change G.Circuit 5 y at hy
  obtain ⟨a,ha,ha'⟩ := hx.shared_step hy hs
  have hc := card_le_card ha'
  rw [card_pair (G.ne (hx.edge _ ha))] at hc
  have := hx.odd_inter hy hf (by decide) (by decide) hc hn
  omega

private def pairEdge (i j : ℕ) : Prop :=
  (i < 12 ∧ j < 12 ∧ j ∈ typed T5.rows i) ∨
  (i = 2 ∧ j = 12) ∨ (i = 12 ∧ j = 13) ∨ (i = 13 ∧ j = 4) ∨
  (i = 9 ∧ j = 15) ∨ (i = 15 ∧ j = 14) ∨ (i = 14 ∧ j = 7)

private instance decPairEdge (i j : ℕ) : Decidable (pairEdge i j) := by
  unfold pairEdge
  infer_instance

private theorem combine (hf : G.NoEvenBelow 10) (h : Align G T5 10 v)
    (p : Extra G T5 v 2 4 3 u) (q : Extra G T5 v 9 7 3 w) : ∃ b, Align G A27 10 b := by
  let c := appendTwo v 12 (u 1) (u 2)
  let b := appendTwo c 14 (w 2) (w 1)
  have hc : Set.InjOn c (↑(range 14) : Set ℕ) :=
    append_inj (n := 12) h.1.inj (p.outside 1 (by decide) (by decide))
      (p.outside 2 (by decide) (by decide)) (fun e => (by decide : (1:ℕ) ≠ 2)
        (p.inj (mem_range.mpr (by decide)) (mem_range.mpr (by decide)) e))
  have hw (k : ℕ) (hk : 0 < k) (hk' : k < 3) : ∀ i < 14, w k ≠ c i := by
    intro i hi
    have hs := disjoint hf h.2.1.toCircuit p q
    by_cases he : i < 12
    · rw [show c i = v i from ite_eq_left he]
      exact q.outside _ hk hk' i he
    rcases (show i = 12 ∨ i = 13 by omega) with rfl|rfl
    · exact (hs 1 (by decide) k hk'.le).symm
    exact (hs 2 (by decide) k hk'.le).symm
  have hb : Set.InjOn b (↑(range 16) : Set ℕ) :=
    append_inj (n := 14) hc (hw 2 (by decide) (by decide)) (hw 1 (by decide) (by decide))
      (fun e => (by decide : (2:ℕ) ≠ 1) (q.inj (mem_range.mpr (by decide))
        (mem_range.mpr (by decide)) e))
  have eq (i : ℕ) (hi : i < 12) : b i = v i := by
    simp only [b,c,appendTwo,hi,show i < 14 by omega,↓reduceIte]
  refine ⟨b,align_prefix h.2.1 h.2.2 ?_ (fun i hi => eq i (by omega))⟩
  refine copy_of_edges (p := pairEdge) hb (by decide +kernel)
    (by decide +kernel) ?_
  rintro i j (⟨hi,hj,e⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · rw [eq i hi,eq j hj]
    exact h.1.nb i hi (mem_image_of_mem v e)
  · rw [eq 2 (by decide),← p.first]; exact p.edge 0 (by decide)
  · exact p.edge 1 (by decide)
  · rw [eq 4 (by decide),← p.last]; exact p.edge 2 (by decide)
  · rw [eq 9 (by decide),← q.first]; exact q.edge 0 (by decide)
  · exact q.edge 1 (by decide)
  rw [eq 7 (by decide),← q.last]; exact q.edge 2 (by decide)

end T5Pair

/-- For the opposite pair of triangle edges, any obstruction to both
orientations of T5 realizes the larger configuration A27. -/
theorem opposite (H : G.LongStage) (hf : G.NoEvenBelow 10)
    (z : TriWord.Placed G 10 v [.yy,.tip,.yy,.tip] S f)
    (ht : ∀ b, Align G T5 10 b → T5.issue G b) : ∃ b, Align G A27 10 b := by
  obtain ⟨d,t,_⟩ := z.plan.near.reindex (r := 3) (by decide) false
  obtain ⟨_,h,⟨_,p⟩,_,q⟩ := T5Pair.reflect H d
    (by rw [t,← z.plan.corners_turns]; decide +kernel) ht
  exact T5Pair.combine hf h p q

end Chroma.Ten
end

/- AuxDist -/
section
namespace Chroma.Ten

namespace AuxArc

/-- One entry per unordered pair of port indices i < j, with j outermost.
The lists are simple core paths from the root at j back to the root at i. -/
def bookE9 : Book :=
  [[[5,4,3,2],[5,4,19,16,18,3,2]],
   [[9,0,1,2],[9,1,2]],
   [[9,0,8,7,6,5]],
   [[12,10,18,3,2]],
   [[12,10,18,3,4,5]],
   [[12,10,18,3,2,1,9]],
   [[15,13,16,18,3,2]],
   [[15,13,16,19,4,5]],
   [[15,14,17,8,0,9]],
   [[15,13,16,18,10,12]],
   [[19,4,3,2],[19,16,18,3,2]],
   [[19,4,5],[19,16,18,3,4,5]],
   [[19,4,3,2,1,9]],
   [[19,16,18,10,12]],
   [[19,16,13,15]],
   [[20,17,8,0,1,2]],
   [[20,6,5],[20,17,8,7,6,5]],
   [[20,17,8,0,9]],
   [[20,6,7,21,11,12]],
   [[20,17,14,15]],
   [[20,6,5,4,19],[20,17,14,13,16,19]],
   [[21,7,8,0,1,2]],
   [[21,7,6,5],[21,7,8,17,20,6,5]],
   [[21,7,8,0,9]],
   [[21,11,10,12],[21,11,12]],
   [[21,7,8,17,14,15]],
   [[21,11,10,18,16,19]],
   [[21,7,6,20],[21,7,8,17,20]]]

theorem reviewedE9 : review E9 9 (auxTable E9) bookE9 = true :=
  by decide +kernel

def bookT5 : Book :=
  [[[3,2]],
   [[4,3,2],[4,5,6,7,8,9,0,1,2]],
   [[4,3]],
   [[7,6,5,4,3,2]],
   [[7,6,5,4,3]],
   [[7,6,5,4]],
   [[8,9,0,1,2]],
   [[8,7,6,5,4,3]],
   [[8,7,6,5,4]],
   [[8,7]],
   [[9,0,1,2]],
   [[9,0,1,2,3]],
   [[9,0,1,2,3,4]],
   [[9,0,1,2,3,4,5,6,7],[9,8,7]],
   [[9,8]],
   [[10,0,1,2],[10,1,2]],
   [[10,1,2,3]],
   [[10,1,2,3,4]],
   [[10,0,9,8,7]],
   [[10,0,9,8]],
   [[10,0,9],[10,1,0,9]],
   [[11,5,4,3,2]],
   [[11,5,4,3]],
   [[11,5,4],[11,6,5,4]],
   [[11,5,6,7],[11,6,7]],
   [[11,6,7,8]],
   [[11,6,7,8,9]],
   [[11,5,4,3,2,1,10]]]

theorem reviewedT5 : review T5 10 (auxTable T5) bookT5 = true :=
  by decide +kernel

def bookA27 : Book :=
  [[[8,7,6,5,4,3]],
   [[10,1,2,3]],
   [[10,0,9,8]],
   [[11,5,4,3]],
   [[11,6,7,8]],
   [[11,5,4,3,2,1,10]],
   [[12,2,3],[12,13,4,3]],
   [[12,2,1,0,9,8]],
   [[12,2,1,10]],
   [[12,13,4,5,11]],
   [[13,4,3],[13,12,2,3]],
   [[13,4,5,6,7,8]],
   [[13,12,2,1,10]],
   [[13,4,5,11]],
   [[13,4,3,2,12],[13,12]],
   [[14,7,6,5,4,3]],
   [[14,7,8],[14,15,9,8]],
   [[14,15,9,0,10]],
   [[14,7,6,11]],
   [[14,7,6,5,4,13,12]],
   [[14,7,6,5,4,13]],
   [[15,9,0,1,2,3]],
   [[15,9,8],[15,14,7,8]],
   [[15,9,0,10]],
   [[15,14,7,6,11]],
   [[15,9,0,1,2,12]],
   [[15,9,0,1,2,12,13]],
   [[15,9,8,7,14],[15,14]]]

theorem reviewedA27 : review A27 10 (auxTable A27) bookA27 = true :=
  by decide +kernel

end AuxArc

theorem aux_dist {V : Type} [DecidableEq V] {G : Frame V}
    {P : Core} {n : ℕ} {v : ℕ → V}
    (H : G.LongStage) (hf : G.NoEvenBelow 10) (a : Aux P n) (z : Align G P n v) :
    Matched G P v ∧ RowsFit G P v (auxTable P) := by
  have step := @AuxArc.complete V _ G P (auxTable P) n v H hf a z (aux_desk a)
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact step AuxArc.reviewedE9
  · exact step AuxArc.reviewedT5
  exact step AuxArc.reviewedA27

end Chroma.Ten
end

/- FarClamp -/
section
namespace Chroma.Ten
open Finset Survey Frame.Pane
variable {V : Type} [DecidableEq V] {G : Frame V} {P : Core} {S B : Finset V}
  {f : ℕ × ℕ → V} {a : V → Name} {k q m i j l r d : ℕ}
  {u w : ℕ → V} {g : ℕ → ℕ → V}

namespace FarPane

private theorem distinct (t : G.Tickets S B k u w g) (hl : l < k) (hi : i < k)
    {b s : ℕ} (hb : b ≤ extra u w l) (hs : s ≤ extra u w i) (ne : l = i → b ≠ s) :
    g l b ≠ g i s ∨ w l ≠ w i := by
  by_cases e : l = i
  · subst l
    have := ne rfl
    have := width u w i
    have hd := t.ne i hi (by omega)
    rcases (show b = 0 ∧ s = 1 ∨ b = 1 ∧ s = 0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl hd
    exact .inl hd.symm
  exact .inr fun h => e (t.pane.w_inj (mem_range.mpr hl) (mem_range.mpr hi) h)

/-- A path using one arc between the contacts leaves the entire other
arc as an ear of the resulting ten-cycle. -/
private theorem remaining (sb : Disjoint S B) (slow : Slow G m)
    (p : (G.restrict B).Pane k u w) (hi : i < k) (hj : j < k)
    (hij : i < j) (c : (G.restrict B).Circuit q u)
    {A D : ℕ → Prop} {s t : ℕ → ℕ}
    (main : WheelArc q i j r A s) (alt : WheelArc q i j d D t)
    (meet : ∀ n, A n → D n → n = i ∨ n = j) (sum : r+d = q)
    {x y : V} {n : ℕ} (xu : x ∈ G.nb (w i)) (yv : y ∈ G.nb (w j))
    (path : G.TrailIn S x y n) (ten : n+(r + extra u w i + extra u w j)+2=10) :
    m ≤ d := by
  obtain ⟨z,o,full,other,apart⟩ := opposite p hi hj hij c main alt meet
  obtain ⟨v,line⟩ := path
  have := main.pos
  have := c.size
  exact arc_bound sb line full xu yv ten slow (by omega) (by omega) other apart (by omega)

/-- The two contacts u and z share x and are adjacent. A short cycle
through x touches this triangle. If it is itself triangular, the two
different triangles supply a four-cycle. -/
private theorem twin_short (sb : Disjoint S B) (hf : G.NoEvenBelow 10) (no : NoTouch G)
    {x y u v z : V} {n : ℕ}
    (xu : x ∈ G.nb u) (yv : y ∈ G.nb v) (xz : x ∈ G.nb z) (zu : u ∈ G.nb z)
    (zv : z ≠ v) (path : G.TrailIn S x y n) (out : G.TrailIn B u v r)
    (hr : 0 < r) (short : n+r+2 ≤ 10) : False := by
  obtain ⟨a,pa⟩ := path
  obtain ⟨b,pb⟩ := out
  by_cases h : 2 ≤ n+r
  · exact no_touch_bound sb pa pb xu yv short h no ⟨z,G.symm xz,u,G.symm xu,zu⟩
  have hn : n = 0 := by omega
  have he : r = 1 := by omega
  subst n r
  have eq : x = y := pa.1.symm.trans pa.2.1
  have uv : v ∈ G.nb u := by
    rw [← pb.1,← pb.2.1]
    exact pb.2.2.2.2 0 (by decide)
  rw [← eq] at yv
  exact hf 4 (by decide) (by decide) (Frame.Moore.four zu uv yv (G.symm xz) zv (G.ne xu))

end FarPane
open FarPane

/-- Realize the extra restrictions on ticket scans using paths in the
complement, a pair of complementary arcs, and the minimum ear length. -/
theorem Cage.far_extra (z : Cage G P S f) (H : G.LongStage) (hf : G.NoEvenBelow 10)
    (no : NoTouch G) (slow : Slow G m) (tags : Labeled P f a) (hb : B ⊆ G.verts \ S)
    (t : G.Tickets S B k u w g) (hq : q = 0 ∨ (k ≤ q ∧ (G.restrict B).Circuit q u)) :
    Far.Extra (traffic G S f m) k q (extra u w) (Frame.capture a g) := by
  have sb : Disjoint S B := disjoint_left.mpr fun _ hs h => (mem_sdiff.mp (hb h)).2 hs
  have edge (i : ℕ) (hi : i < k) (s : ℕ) (hs : s ≤ extra u w i) :
      g i s ∈ G.nb (w i) := (mem_inter.mp (t.hit i hi s hs)).1
  have read (i : ℕ) (hi : i < k) (s : ℕ) (hs : s ≤ extra u w i) :
      terminal f (Frame.capture a g i s) = g i s :=
    (z.portname H.cubic tags hb (mem_inter.mp (t.pane.w_mem hi)).2 (t.hit _ hi _ hs)).2
  have same {i j s b : ℕ} (hi : i < k) (hj : j < k)
      (hs : s ≤ extra u w i) (hb' : b ≤ extra u w j)
      (eq : Frame.capture a g i s = Frame.capture a g j b) : g i s = g j b :=
    (read i hi s hs).symm.trans ((congrArg (terminal f) eq).trans (read j hj b hb'))
  have different {i j : ℕ} (hi : i < k) (hj : j < k) (ne : i ≠ j) : w i ≠ w j :=
    fun e => ne (t.pane.w_inj (mem_range.mpr hi) (mem_range.mpr hj) e)
  have twin {i : ℕ} (hi : i+1 < k) (tw : Far.Twin (extra u w) (Frame.capture a g) i (i+1)) :
      g i 0 = g (i+1) 0 ∧ w (i+1) ∈ G.nb (w i) := by
    refine ⟨same (by omega) hi (Nat.zero_le _) (Nat.zero_le _) tw.2.2,?_⟩
    have ei : w i = u i := by simpa [extra] using tw.1
    have ej : w (i+1) = u (i+1) := by simpa [extra] using tw.2.1
    rw [ei,ej]
    exact G.restrict_sub B _ (t.pane.edge i hi)
  constructor
  · intro i hi j hj hij ei ej eq
    have atj {s b : ℕ} (hs : s ≤ extra u w i) (hb' : b ≤ extra u w j)
        (eq : Frame.capture a g i s = Frame.capture a g j b) : g i s ∈ G.nb (w j) := by
      rw [same hi hj hs hb' eq]
      exact edge j hj b hb'
    obtain ⟨e0,e1⟩ : g i 0 ∈ G.nb (w j) ∧ g i 1 ∈ G.nb (w j) := by
      rcases eq with ⟨a,b⟩|⟨a,b⟩
      · exact ⟨atj (Nat.zero_le _) (Nat.zero_le _) a,atj ei.ge ej.ge b⟩
      exact ⟨atj (Nat.zero_le _) ej.ge a,atj ei.ge (Nat.zero_le _) b⟩
    exact hf 4 (by decide) (by decide) (Frame.Moore.four (edge i hi 0 (Nat.zero_le _))
      (G.symm e0) e1 (G.symm (edge i hi 1 ei.ge)) (different hi hj hij.ne) (t.ne i hi ei))
  · intro h i hi j hj hij s hs b hb'
    obtain ⟨hk,c⟩ := hq.resolve_left h
    have main := WheelArc.line hij (hj.trans_le hk)
    have alt := (WheelArc.wrap hij (hj.trans_le hk)).rev
    constructor
    · rintro ⟨n,path,ten⟩
      rw [read _ hi _ hs,read _ hj _ hb'] at path
      exact remaining sb slow t.pane hi hj hij c main alt (by intros; omega) (by omega)
        (edge _ hi _ hs) (edge _ hj _ hb') path ten
    rintro ⟨n,path,ten⟩
    rw [read _ hi _ hs,read _ hj _ hb'] at path
    exact remaining sb slow t.pane hi hj hij c alt main (by intros; omega) (by omega)
      (edge _ hi _ hs) (edge _ hj _ hb') path ten
  · intro i hi j hj hij s hs b hb' l hl c hc li lj
    rintro ⟨n,v,line,ten,r,hr,d,arm,short⟩
    rw [read _ hi _ hs,read _ hj _ hb'] at line
    rw [read _ hl _ hc] at arm
    obtain ⟨o,out,y,hy,access⟩ := straight t.pane hi hj hij hl
    exact short.not_ge (third_bound sb line out (edge _ hi _ hs) (edge _ hj _ hb') ten slow
      (edge _ hl _ hc) (distinct t hl hi hc hs li) (distinct t hl hj hc hb' lj) hr hy arm access)
  · intro _ i hi j hj hij tw b hb'
    rintro ⟨n,path,short⟩
    have hi' := hij.trans hj
    rw [read _ hi' _ (Nat.zero_le _),read _ hj _ hb'] at path
    obtain ⟨eq,adj⟩ := twin hi' tw
    have other := edge i hi 0 (Nat.zero_le _)
    rw [eq] at other
    have out := t.pane.trail_line hi' hj hij
    rw [tw.2.1,Nat.add_zero] at out
    exact twin_short sb hf no (edge _ hi' _ (Nat.zero_le _)) (edge _ hj _ hb') other adj
      (different hi hj (by omega)) path out (by omega) short
  intro _ i hi j hj hij tw s hs
  rintro ⟨n,path,short⟩
  have hj' : j < k := by omega
  rw [read _ hi _ hs,read _ hj' _ (Nat.zero_le _)] at path
  obtain ⟨eq,adj⟩ := twin hj tw
  have other := edge _ hj 0 (Nat.zero_le _)
  rw [← eq] at other
  have out := t.pane.trail_line hi hj' hij
  rw [tw.1,Nat.add_zero] at out
  exact twin_short sb hf no (edge _ hj' _ (Nat.zero_le _)) (edge _ hi _ hs) other (G.symm adj)
    (different hj hi (by omega)) path.turn out.turn (by omega) short

end Chroma.Ten
end

/- Far23 -/
section
namespace Chroma.Ten
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {P : Core} {v w : ℕ → V}

namespace Far23

/-- Reflection of the underlying subgraph. The auxiliary port depths need not
be preserved, since the next application of Push uses the new labelling. -/
def Mirror (P : Core) (r : ℕ → ℕ) : Prop :=
  ∀ i < P.rows.length, r i < P.rows.length ∧ r (r i) = i ∧
    ∀ j ∈ typed P.rows i, r j ∈ typed P.rows (r i)

theorem reflect {r : ℕ → ℕ} {i j : ℕ} (h : Mirror P r) (c : G.Copy P.rows v)
    (e : Extra G P v i j 3 w) (hi : P.Port (r i)) (hj : P.Port (r j)) :
    G.Copy P.rows (v ∘ r) ∧ Extra G P (v ∘ r) (r i) (r j) 3 w := by
  have back (a : ℕ) (ha : a < P.rows.length) : r (r a) = a := (h a ha).2.1
  have inj {a b : ℕ} (ha : a < P.rows.length) (hb : b < P.rows.length)
      (he : r a = r b) : a = b :=
    (back a ha).symm.trans ((congrArg r he).trans (back b hb))
  constructor
  · refine ⟨?_,?_,?_⟩
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      exact c.verts (mem_image_of_mem v (mem_range.mpr (h a (mem_range.mp ha)).1))
    · intro a ha b hb he
      apply inj (mem_range.mp ha) (mem_range.mp hb)
      exact c.inj (mem_range.mpr (h a (mem_range.mp ha)).1)
        (mem_range.mpr (h b (mem_range.mp hb)).1) he
    intro a ha x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    exact c.nb _ (h a ha).1 (mem_image_of_mem v ((h a ha).2.2 b hb))
  refine ⟨hi,hj,fun eq => e.ne (inj e.left.1 e.right.1 eq),e.pos,?_,?_,e.inj,e.edge,
    fun k hk hk' a ha => e.outside k hk hk' _ (h a ha).1,by omega⟩
  · rw [Function.comp_apply,back _ e.left.1,e.first]
  rw [Function.comp_apply,back _ e.right.1,e.last]

def r2 (i : ℕ) := [3,2,1,0,9,8,7,6,5,4,10].getD i 0
def r3 (i : ℕ) := [5,4,3,2,1,0,9,8,7,6,10].getD i 0
def r5 (i : ℕ) := [4,3,2,1,0,9,8,7,6,5,11,10].getD i 0

theorem m2 : Mirror F2 r2 := by unfold Mirror; decide +kernel
theorem m3 : Mirror F3 r3 := by unfold Mirror; decide +kernel
theorem m5 : Mirror F5 r5 := by unfold Mirror; decide +kernel

theorem rows4 : ∀ a < F4.rows.length, ∀ b ∈ typed F4.rows a,
    (a < 12 ∧ b < 12 ∧ b ∈ typed F5.rows a) ∨
    (a = 1 ∧ b = 12) ∨ (a = 12 ∧ b = 1) ∨
    (a = 12 ∧ b = 13) ∨ (a = 13 ∧ b = 12) ∨
    (a = 13 ∧ b = 7) ∨ (a = 7 ∧ b = 13) := by decide +kernel

/-- Adjoin the second three-edge path as positions 12 and 13. -/
theorem enlarge (c : G.Copy F5.rows v) (e : Extra G F5 v 1 7 3 w) :
    ∃ u, G.Copy F4.rows u := by
  let u (a : ℕ) := if a < 12 then v a else w (a-12+1)
  have old {a : ℕ} (ha : a < 12) : u a = v a := ite_eq_left ha
  have new {a : ℕ} (ha : ¬ a < 12) : u a = w (a-12+1) := ite_eq_right ha
  have left := e.edge 0 (by decide)
  have right := e.edge 2 (by decide)
  rw [e.first] at left
  change w 3 ∈ G.nb (w 2) at right
  rw [e.last] at right
  refine ⟨u,?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have lt : a < 14 := mem_range.mp ha
    by_cases h : a < 12
    · rw [old h]
      exact c.verts (mem_image_of_mem v (mem_range.mpr h))
    rcases show a = 12 ∨ a = 13 by omega with rfl | rfl
    · exact G.sub left
    exact G.src right
  · intro a ha b hb eq
    have la : a < 14 := mem_range.mp ha
    have lb : b < 14 := mem_range.mp hb
    by_cases ha' : a < 12 <;> by_cases hb' : b < 12
    · rw [old ha',old hb'] at eq
      exact c.inj (mem_range.mpr ha') (mem_range.mpr hb') eq
    · rw [old ha',new hb'] at eq
      exact (e.outside _ (by omega) (by omega) a ha' eq.symm).elim
    · rw [new ha',old hb'] at eq
      exact (e.outside _ (by omega) (by omega) b hb' eq).elim
    rw [new ha',new hb'] at eq
    have := e.inj (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) eq
    omega
  intro a ha x hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
  rcases rows4 a ha b hb with ⟨h,k,adj⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [old h,old k]
    exact c.nb a h (mem_image_of_mem v adj)
  · exact left
  · exact G.symm left
  · exact e.edge 1 (by decide)
  · exact G.symm (e.edge 1 (by decide))
  · exact right
  exact G.symm right

end Far23

theorem strike5 (h4 : Absent G F4) (p : Push G F5) : Absent G F5 := by
  intro v c
  obtain ⟨i,j,t,w,e,h⟩ := p v c
  simp [FarArc.Remains,show F5 ≠ F2 by decide,show F5 ≠ F3 by decide,
    show F5 ≠ F7 by decide] at h
  rcases h with ⟨rfl | rfl,rfl,rfl⟩
  · obtain ⟨u,d⟩ := Far23.enlarge c e
    exact h4 u d
  obtain ⟨c',e'⟩ := Far23.reflect Far23.m5 c e (by unfold Core.Port; decide)
    (by unfold Core.Port; decide)
  obtain ⟨u,d⟩ := Far23.enlarge c' e'
  exact h4 u d

namespace Far23

variable {a b c d i j : ℕ} {x y z t : V}

theorem rim (cp : G.Copy P.rows v) (hl : 10 ≤ P.rows.length)
    (he : ∀ i < 10, OS.roll 10 i ∈ typed P.rows i) : G.Circuit 10 v :=
  ⟨by decide,cp.inj.mono (range_mono hl),fun k hk =>
    cp.nb _ (hk.trans_le hl) (mem_image_of_mem v (he k hk))⟩

/-- The two interior vertices of a three-edge path outside the ten-cycle. -/
structure Link (G : Frame V) (v : ℕ → V) (i j : ℕ) (x y : V) : Prop where
  first : x ∈ G.nb (v i)
  mid : y ∈ G.nb x
  last : v j ∈ G.nb y
  ox : ∀ k < 10, x ≠ v k
  oy : ∀ k < 10, y ≠ v k

omit [DecidableEq V] in
theorem link (e : Extra G P v i j 3 w) (hl : 10 ≤ P.rows.length) :
    Link G v i j (w 1) (w 2) := by
  refine ⟨?_,e.edge 1 (by decide),?_,
    fun k hk => e.outside 1 (by decide) (by decide) k (hk.trans_le hl),
    fun k hk => e.outside 2 (by decide) (by decide) k (hk.trans_le hl)⟩
  · rw [← e.first]
    exact e.edge 0 (by decide)
  rw [← e.last]
  exact e.edge 2 (by decide)

omit [DecidableEq V] in
theorem Link.flip (h : Link G v i j x y) : Link G v j i y x :=
  ⟨G.symm h.last,G.symm h.mid,G.symm h.first,h.oy,h.ox⟩

omit [DecidableEq V] in
theorem separate (C : G.Circuit 10 v) (hi : i < 10) (hj : j < 10) (he : i ≠ j) :
    v i ≠ v j :=
  fun h => he (C.inj (mem_range.mpr hi) (mem_range.mpr hj) h)

omit [DecidableEq V] in
/-- A path made from the two ears cannot have its ends an odd distance apart. -/
theorem odd (hf : G.NoEvenBelow 10) (C : G.Circuit 10 v)
    (hi : i < 10) (hj : j < 10) (hne : i ≠ j) (hg : arcGap 10 i j % 2 = 1)
    (h : Link G v i j x y) : False := by
  let l := [v i,x,y,v j]
  have nd : l.Nodup := by
    simp [l,G.ne h.first,(h.oy i hi).symm,separate C hi hj hne,G.ne h.mid,
      h.ox j hj,G.ne h.last]
  have e : G.Ear 10 v i j 3 (fun k => l.getD k x) := by
    refine ⟨hi,hj,hne,by decide,rfl,rfl,?_,?_,?_,by omega⟩
    · intro a ha b hb he
      have ah : a < l.length := mem_range.mp ha
      have bh : b < l.length := mem_range.mp hb
      dsimp only at he
      rw [List.getD_eq_getElem _ _ ah,List.getD_eq_getElem _ _ bh] at he
      exact nd.getElem_inj_iff.mp he
    · intro a ha
      interval_cases a
      · exact h.first
      · exact h.mid
      exact h.last
    intro a ha hb
    interval_cases a
    · exact h.ox
    exact h.oy
  exact hf (3 + arcGap 10 i j) (by unfold arcGap; omega) (by omega) (e.circuits C).1

/-- Two pairs of adjacent vertices, one at either end of the paths.
Only the parity of the distance from b to c matters. -/
def Match (a b c d : ℕ) : Prop :=
  a < 10 ∧ b < 10 ∧ c < 10 ∧ d < 10 ∧
    a ≠ c ∧ a ≠ d ∧ c ≠ b ∧ d ≠ b ∧
    OS.roll 10 a = b ∧ (OS.roll 10 c = d ∨ OS.roll 10 d = c) ∧
    arcGap 10 b c % 2 = 1

omit [DecidableEq V] in
theorem conflict (hf : G.NoEvenBelow 10) (C : G.Circuit 10 v) (hm : Match a b c d)
    (e : Link G v a c x y) (f : Link G v b d z t) : False := by
  obtain ⟨ha,hb,hc,hd,ac,ad,cb,db,ab,cd,hg⟩ := hm
  have left : v b ∈ G.nb (v a) := ab ▸ C.edge a ha
  have right : v d ∈ G.nb (v c) := by
    rcases cd with h | h
    · exact h ▸ C.edge c hc
    exact h ▸ G.symm (C.edge d hd)
  have xz : x ≠ z := by
    intro h
    exact odd hf C hb hc cb.symm hg (x := x) (y := y)
      ⟨h.symm ▸ f.first,e.mid,e.last,e.ox,e.oy⟩
  have yt : y ≠ t := by
    intro h
    exact odd hf C hb hc cb.symm hg (x := z) (y := t)
      ⟨f.first,f.mid,h ▸ e.last,f.ox,f.oy⟩
  have xt : x ≠ t := by
    intro h
    exact hf 4 (by decide) (by decide) (Frame.Moore.four e.first
      (show z ∈ G.nb x from h.symm ▸ G.symm f.mid) (G.symm f.first) (G.symm left)
      (f.ox a ha).symm (e.ox b hb))
  have yz : y ≠ z := by
    intro h
    exact hf 4 (by decide) (by decide) (Frame.Moore.four e.first e.mid
      (show v b ∈ G.nb y from h.symm ▸ G.symm f.first) (G.symm left)
      (e.oy a ha).symm (e.ox b hb))
  apply hf 8 (by decide) (by decide)
  refine Frame.Moore.ofList [v a,x,y,v c,v d,t,z,v b] x (by simp) ?_ ?_
  · simp [G.ne e.first,(e.oy a ha).symm,separate C ha hc ac,separate C ha hd ad,
      (f.oy a ha).symm,(f.ox a ha).symm,G.ne left,G.ne e.mid,e.ox c hc,e.ox d hd,
      xt,xz,e.ox b hb,G.ne e.last,e.oy d hd,yt,yz,e.oy b hb,G.ne right,
      (f.oy c hc).symm,(f.ox c hc).symm,separate C hc hb cb,(G.ne f.last).symm,
      (f.ox d hd).symm,separate C hd hb db,(G.ne f.mid).symm,f.oy b hb,(G.ne f.first).symm]
  intro k hk
  change k < 8 at hk
  interval_cases k
  · exact e.first
  · exact e.mid
  · exact e.last
  · exact right
  · exact G.symm f.last
  · exact G.symm f.mid
  · exact G.symm f.first
  exact G.symm left

theorem offer2 (p : Push G F2) (c : G.Copy F2.rows v) : ∃ w, Extra G F2 v 5 7 3 w := by
  obtain ⟨i,j,t,w,e,h⟩ := p v c
  simp [FarArc.Remains,show F2 ≠ F3 by decide,show F2 ≠ F5 by decide,
    show F2 ≠ F7 by decide] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  exact ⟨w,e⟩

theorem offer3 (p : Push G F3) (c : G.Copy F3.rows v) : ∃ w, Extra G F3 v 2 8 3 w := by
  obtain ⟨i,j,t,w,e,h⟩ := p v c
  simp [FarArc.Remains,show F3 ≠ F2 by decide,show F3 ≠ F5 by decide,
    show F3 ≠ F7 by decide] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  exact ⟨w,e⟩

end Far23

theorem strike2 (hf : G.NoEvenBelow 10) (p : Push G F2) : Absent G F2 := by
  intro v c
  obtain ⟨w,e⟩ := Far23.offer2 p c
  obtain ⟨c',e'⟩ := Far23.reflect Far23.m2 c e (by unfold Core.Port; decide)
    (by unfold Core.Port; decide)
  obtain ⟨u,f⟩ := Far23.offer2 p c'
  have C := Far23.rim c' (by decide) (by decide +kernel)
  exact Far23.conflict hf C (a := 5) (b := 6) (c := 7) (d := 8) (by unfold Far23.Match; decide)
    (Far23.link f (by decide)) (Far23.link e' (by decide)).flip

theorem strike3 (hf : G.NoEvenBelow 10) (p : Push G F3) : Absent G F3 := by
  intro v c
  obtain ⟨w,e⟩ := Far23.offer3 p c
  obtain ⟨c',e'⟩ := Far23.reflect Far23.m3 c e (by unfold Core.Port; decide)
    (by unfold Core.Port; decide)
  obtain ⟨u,f⟩ := Far23.offer3 p c'
  have C := Far23.rim c' (by decide) (by decide +kernel)
  exact Far23.conflict hf C (a := 2) (b := 3) (c := 8) (d := 7) (by unfold Far23.Match; decide)
    (Far23.link f (by decide)) (Far23.link e' (by decide))

end Chroma.Ten
end

/- OctCentroid -/
section
/-! A centroid of the bridge tree for the number of original missing incidences. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {W : Frame V} {S D : Finset V} {a b x y : V}

/-- A connected shore avoiding the inside endpoint of a bridge cannot straddle it. -/
theorem Bridge.ssub_or_disjoint (h : W.Bridge S a b) (hl : W.Linked 1)
    (d : W.Bridge D x y) (ha : a ∉ D) : D ⊂ S ∨ Disjoint D S := by
  by_cases sub : D ⊆ S
  · exact .inl ⟨sub, fun e => ha (e h.src)⟩
  right
  apply disjoint_left.mpr
  intro v hv hw
  have ss : D ∩ S ⊂ (W.restrict D).verts := by
    rw [W.restrict_verts d.sub]
    exact ⟨inter_subset_left, fun e => sub (e.trans inter_subset_right)⟩
  obtain ⟨i, hi, j, hj, hn⟩ := (d.left_linked hl).exists_exit ss ⟨v, mem_inter.mpr ⟨hv, hw⟩⟩
  obtain ⟨iD, iS⟩ := mem_inter.mp hi
  obtain ⟨_, edge, jD⟩ := W.restrict_mem.mp hj
  have jS : j ∉ S := fun e => hn (mem_inter.mpr ⟨jD, e⟩)
  exact ha ((h.only iS jS edge).1 ▸ iD)

/-- The two cut edges used as parent incidences do not count as original holes. -/
theorem Bridge.disjoint_holes_le (h : W.Bridge S a b) (d : W.Bridge D x y)
    (sep : Disjoint D S) :
    ((W.restrict D).holes - 1) + ((W.restrict S).holes - 1) ≤ W.holes := by
  rw [W.holes_restrict d.sub, W.holes_restrict h.sub, W.boundary_eq D, W.boundary_eq S,
    d.cross_eq_one, h.cross_eq_one, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
    ← sum_union sep]
  exact sum_le_sum_of_subset (union_subset d.sub h.sub)

/-- Use a minimum shore carrying strictly more than half the original holes,
and take the block of the bridge endpoint on that shore. -/
theorem Linked.centroid (hl : W.Linked 1) (hne : W.verts.Nonempty) :
    ∃ T, W.Block T ∧ ∀ D x y, W.Bridge D x y → y ∈ T →
      2 * ((W.restrict D).holes - 1) ≤ W.holes := by
  let heavy := fun S => W.holes < 2 * ((W.restrict S).holes - 1)
  by_cases big : ∃ S, (∃ a b, W.Bridge S a b) ∧ heavy S
  · obtain ⟨S, ⟨a, b, h⟩, mass, minimal⟩ := W.min_bridge heavy big
    obtain ⟨T, ⟨block, root⟩, _⟩ := W.unique_block (h.sub h.src)
    refine ⟨T, block, fun D x y d hy => ?_⟩
    have ha := (mem_sdiff.mp (d.swap.block_subset block hy d.dst root)).2
    rcases h.ssub_or_disjoint hl d ha with sub | sep
    · exact le_of_not_gt (minimal D sub ⟨x, y, d⟩)
    have := h.disjoint_holes_le d sep
    unfold heavy at mass
    omega
  obtain ⟨v, hv⟩ := hne
  obtain ⟨T, ⟨block, _⟩, _⟩ := W.unique_block hv
  exact ⟨T, block, fun D x y d _ => le_of_not_gt fun e => big ⟨D, ⟨x, y, d⟩, e⟩⟩

end Chroma.Frame
end

/- GrowArms -/
section
/-! Attach the branches outside a prescribed set, one bridge at a time. -/
namespace Chroma.Oct
open Finset

variable {V : Type} [DecidableEq V] {W : Frame V} {A D S : Finset V} {a b y z : V}

/-- A cut witnessed by a bridge restricts to every induced graph
containing both endpoints. -/
private theorem arm_inter (d : W.Bridge D y z) (e : y ∈ (W.restrict S).nb z) :
    (W.restrict S).Bridge (D ∩ S) y z := by
  refine ⟨inter_subset_inter d.sub (Subset.refl _),
    mem_inter.mpr ⟨d.src,(W.restrict_mem.mp e).2.2⟩,
    mem_sdiff.mpr ⟨(W.restrict S).src e,fun h => (mem_sdiff.mp d.dst).2 (mem_inter.mp h).1⟩,
    (W.restrict S).symm e,?_⟩
  intro u v hu hv he
  obtain ⟨_,h,hvS⟩ := W.restrict_mem.mp he
  exact d.only (mem_inter.mp hu).1 (fun m => hv (mem_inter.mpr ⟨m,hvS⟩)) h

private theorem lift_arms (hl : W.Linked 1) (hs : W.Shade) (hA : A ⊆ W.verts)
    (ne : A.Nonempty)
    (out : ∀ x ∈ A, ∀ y ∈ W.nb x, y ∉ A → ∃ D, W.Bridge D y x ∧ Disjoint D A)
    {P : Frame V → Prop} (start : P (W.restrict A))
    (step : ∀ (H : Frame V) (T : Finset V) (x y : V), H.Bridge T x y → A ⊆ T →
      P (H.restrict T) → (H.restrict (H.verts \ T)).Live y → P H) : P W := by
  induction n : W.verts.card using Nat.strong_induction_on generalizing W with
  | ind n ih =>
    by_cases he : A = W.verts
    · rwa [he,W.restrict_self] at start
    obtain ⟨x,hx,y,hy,hn⟩ := hl.exists_exit
      ⟨hA,fun e => he (Subset.antisymm hA e)⟩ ne
    obtain ⟨T,d,dis⟩ := out x hx y hy hn
    have hT : A ⊆ W.verts \ T := fun _ h => mem_sdiff.mpr ⟨hA h,disjoint_right.mp dis h⟩
    refine step W _ x y d.swap hT ?_ (d.swap.swap.live_of_blocks hl hs.live)
    subst n
    refine ih _ d.swap.left_lt (d.swap.left_linked hl) (hs.restrict d.swap.sub)
      (by rwa [W.restrict_verts d.swap.sub]) ?_ (by rwa [W.restrict_restrict hT]) rfl
    intro u hu v hv hn
    obtain ⟨B,b,sep⟩ := out u hu v (W.restrict_sub _ _ hv) hn
    exact ⟨_,arm_inter b hv,sep.mono_left inter_subset_left⟩

theorem lift_panel (hl : W.Linked 1) (hs : W.Shade) (hA : A ⊆ W.verts)
    (ha : a ∈ A) (hb : b ∈ A) (t : Two W a b)
    (out : ∀ x ∈ A, ∀ y ∈ W.nb x, y ∉ A → ∃ D, W.Bridge D y x ∧ Disjoint D A) :
    Includes (Panel W a b) (Panel (W.restrict A) a b) := by
  let P := fun H => Two H a b → Includes (Panel H a b) (Panel (W.restrict A) a b)
  refine lift_arms hl hs hA ⟨a,ha⟩ out (P := P) (fun _ => Includes.refl _) ?_ t
  intro H T x y d sub ih live pair
  exact (bridge_keep d pair (sub ha) (sub hb) live).trans
    (ih (keep_two d pair (sub ha) (sub hb)))

theorem lift_fill (hl : W.Linked 1) (hs : W.Shade) (hA : A ⊆ W.verts)
    (ne : A.Nonempty)
    (out : ∀ x ∈ A, ∀ y ∈ W.nb x, y ∉ A → ∃ D, W.Bridge D y x ∧ Disjoint D A) :
    (W.restrict A).Filled → W.Filled :=
  fun hf => lift_arms hl hs hA ne out (P := Frame.Filled) hf fun _ _ _ _ d _ => d.filled_live

/-- Two successive bridges have nested outer shores. -/
private theorem nested_arms (hl : W.Linked 1) (d : W.Bridge D z a) (e : W.Bridge S y z)
    (hy : y ∈ D) : S ⊆ D := by
  by_contra hn
  have sub : S ∩ D ⊂ (W.restrict S).verts := by
    rw [W.restrict_verts e.sub]
    exact ⟨inter_subset_left,fun h => hn (h.trans inter_subset_right)⟩
  obtain ⟨u,hu,v,hv,ho⟩ := (e.left_linked hl).exists_exit sub
    ⟨y,mem_inter.mpr ⟨e.src,hy⟩⟩
  obtain ⟨_,adj,hvS⟩ := W.restrict_mem.mp hv
  have hvD : v ∉ D := fun h => ho (mem_inter.mpr ⟨hvS,h⟩)
  exact (mem_sdiff.mp e.dst).2 ((d.only (mem_inter.mp hu).2 hvD adj).1 ▸ (mem_inter.mp hu).1)

theorem insert_out (hl : W.Linked 1)
    (out : ∀ x ∈ A, ∀ y ∈ W.nb x, y ∉ A → ∃ D, W.Bridge D y x ∧ Disjoint D A)
    (hz : W.Block {z}) (hza : z ∉ A) (ha : a ∈ A) (he : z ∈ W.nb a) :
    ∀ x ∈ insert z A, ∀ y ∈ W.nb x, y ∉ insert z A →
      ∃ D, W.Bridge D y x ∧ Disjoint D (insert z A) := by
  intro x hx y hy hn
  obtain ⟨hne,hyo⟩ := not_or.mp (mt mem_insert.mpr hn)
  rcases mem_insert.mp hx with rfl | h
  · obtain ⟨D,d,dis⟩ := out a ha x he hza
    have hyD : y ∈ D := by
      by_contra h
      exact hyo ((d.only d.src h hy).2.symm ▸ ha)
    obtain ⟨T,e⟩ := hl.bridge_of_exit hz (mem_singleton_self _) hy (mt mem_singleton.mp hne)
    have sub := nested_arms hl d e.swap hyD
    exact ⟨_,e.swap,disjoint_left.mpr fun _ hu hm => (mem_insert.mp hm).elim
      (fun eq => (mem_sdiff.mp hu).2 (eq.symm ▸ e.src)) (disjoint_left.mp dis (sub hu))⟩
  obtain ⟨D,d,dis⟩ := out x h y hy hyo
  have hzD : z ∉ D := fun hz' => hne (d.only hz' (disjoint_right.mp dis ha) (W.symm he)).1.symm
  exact ⟨_,d,disjoint_left.mpr fun _ hu hm => (mem_insert.mp hm).elim
    (fun eq => hzD (eq ▸ hu)) (disjoint_left.mp dis hu)⟩

end Chroma.Oct
end

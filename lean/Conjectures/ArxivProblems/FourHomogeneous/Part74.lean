import Conjectures.ArxivProblems.FourHomogeneous.Part38
import Conjectures.ArxivProblems.FourHomogeneous.Part48
import Conjectures.ArxivProblems.FourHomogeneous.Part61
import Conjectures.ArxivProblems.FourHomogeneous.Part64
import Conjectures.ArxivProblems.FourHomogeneous.Part65
import Conjectures.ArxivProblems.FourHomogeneous.Part66
import Conjectures.ArxivProblems.FourHomogeneous.Part68
import Conjectures.ArxivProblems.FourHomogeneous.Part69

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- HighShape -/
section
namespace Chroma.HighMark
open Finset

namespace LargeShape

/-- Neighbours that the residual cut forces us to keep. -/
private def stays (R : Table) (U : Finset ℕ) (i : ℕ) : Prop :=
  ∀ j ∈ typed R i, 16 ≤ j ∨ j = 11 ∨ j = 12 →
    j ∉ typed R 1 → j ∉ typed R 7 → j ∈ U

private instance (R : Table) (U : Finset ℕ) (i : ℕ) : Decidable (stays R U i) := by
  unfold stays
  infer_instance

/-- Remove the two tips first, then discard vertices that would force us
to keep a vertex already ruled out. -/
private def peel (R : Table) : ℕ → Finset ℕ
  | 0 => (range R.length).filter fun i => 16 ≤ i ∧ i ∉ typed R 1 ∧ i ∉ typed R 7
  | n+1 => let U := peel R n
           U.filter (stays R U)

private theorem survives {R : Table} {U : Finset ℕ}
    (hs : U ⊆ range R.length)
    (hh : ∀ i ∈ U, 16 ≤ i ∧ i ∉ typed R 1 ∧ i ∉ typed R 7)
    (hc : ∀ i ∈ U, stays R U i) (n : ℕ) : U ⊆ peel R n := by
  induction n with
  | zero =>
    intro i hi
    exact mem_filter.mpr ⟨hs hi, hh i hi⟩
  | succ n ih =>
    intro i hi
    refine mem_filter.mpr ⟨ih hi, ?_⟩
    intro j hj h h1 h7
    exact ih (hc i hi j hj h h1 h7)

private def passes (e : Entry) : Bool :=
  let R := grid 79 e.form
  decide (8 ≤ e.weight → 16 ≤ R.length ∧ (∀ i < R.length, typed R i ⊆ range R.length) ∧
    (typed R 1).card = 3 ∧ (typed R 7).card = 3 ∧
    ((typed R 11).card < 3 ∨ (typed R 12).card < 3) ∧
    ∀ U ∈ (peel R 6).powerset, U.Nonempty → (∀ i ∈ U, stays R U i) →
      14 < e.weight + ∑ i ∈ U, (3 - (typed R i ∩ U).card))

/-- Six rounds leave only two rows with nonempty survivors.  Even there
the remaining set has just four vertices, so all subsets can be checked. -/
private theorem checked : (mainBook 79).all passes = true := by decide +kernel

end LargeShape

theorem largeShape {e : Entry} (he : e ∈ mainBook 79) (hw : 8 ≤ e.weight) : LargeShape e := by
  have h := List.all_eq_true.mp LargeShape.checked e he
  unfold LargeShape.passes at h
  obtain ⟨hl, hf, h1, h7, ht, hr⟩ := of_decide_eq_true h hw
  refine ⟨hl, hf, h1, h7, ht, ?_⟩
  intro R U hu hs hh hc
  exact hr U (mem_powerset.mpr (LargeShape.survives hs hh hc 6)) hu hc

end Chroma.HighMark
end

/- WoodMarginal -/
section
/-! Projection onto a chart slot touched by a branch. A single contact can
be prescribed. With two contacts a common nonzero translation changes the
sum, since both contacts have finite colour. -/
namespace Chroma.Oct.Coarse
open Finset Chroma.Oct.Fiber

variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}
    {k y i q : ℕ} {R : Table} {f v r x : ℕ → V} {a b : V} {h : Bool}
    {U : ℕ → Finset V} {N : List ℕ} {B : ℕ × V → Finset V} {e : ℕ × V}
    {c g : V → Hue}

theorem face_on (m : (G.restrict S).Models R f) (hi : i < (slots R y).length) :
    face R y f i ∈ S := by
  apply m.on_shore
  rw [List.getD_eq_getElem _ _ hi]
  exact List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hi)).1

/-- The root uses all three neighbours outside the chart. Every contact
with the chart is therefore a deficient non-root inside its branch. -/
theorem Wood.contact (w : Wood (G.restrict (G.verts \ S)) a b q h N x B)
    (co : Coloring (G.restrict (G.verts \ S)) q h N x B c)
    (he : e ∈ foliage (G.restrict (G.verts \ S)) q h N x)
    {u z : V} (hu : u ∈ S) (hz : z ∈ G.nb u ∩ B e) :
    z ≠ e.2 ∧ (((G.restrict (G.verts \ S)).restrict (B e)).nb z).card ≤ 2 ∧
      c z ≠ topHue := by
  let W := G.restrict (G.verts \ S)
  obtain ⟨hadj,hB⟩ := mem_inter.mp hz
  have br := w.branch e he
  have hc := co.2 e he
  have root : (W.restrict (B e)).TopRoot e.2 :=
    ⟨c,_,w.parent e he,hc.2,hc.1⟩
  have hd : (W.nb z).card ≤ 2 := by
    have hn : (W.nb z).card ≠ 3 := by
      intro eq
      have edge : u ∈ W.nb z := by
        rw [show W.nb z = G.nb z from G.restrict_full eq]
        exact G.symm hadj
      exact (mem_sdiff.mp (G.restrict_mem.mp edge).2.2).2 hu
    have := W.bound z
    omega
  have hn : z ≠ e.2 := by
    intro eq
    have full : (W.nb e.2).card = 3 := br.nb_card.trans (congrArg (· + 1) root.degree)
    rw [eq,full] at hd
    omega
  have hb := (card_le_card (W.restrict_sub (B e) z)).trans hd
  have hl := hc.1.2.2 z (mem_inter.mpr ⟨br.sub hB,hB⟩) hn
  rw [Frame.Local,ite_eq_right (show ((W.restrict (B e)).nb z).card ≠ 3 by omega)] at hl
  exact ⟨hn,hb,hl.1⟩

theorem record_bumps (p : Central G k S f y a b q h v r U)
    (w : Wood (G.restrict (G.verts \ S)) a b q h N x B)
    (he : e ∈ foliage (G.restrict (G.verts \ S)) q h N x)
    (hi : i < (slots (sheet k).rows y).length) :
    val (record G (sheet k).rows y f (B e)) i =
      (bumps G (sheet k).rows y f (B e) i).card :=
  digit_record ((w.branch e he).sub.trans inter_subset_right) hi
    ((port_count p hi).1.le.trans (port_count p hi).2)

/-- Recolouring one branch leaves all untouched slots fixed. -/
theorem stable (p : Central G k S f y a b q h v r U)
    (w : Wood (G.restrict (G.verts \ S)) a b q h N x B)
    (he : e ∈ foliage (G.restrict (G.verts \ S)) q h N x)
    (ho : ∀ z ∉ B e, g z = c z) :
    Fixed (slots (sheet k).rows y).length (record G (sheet k).rows y f (B e))
      (tones G S (sheet k).rows y f c) (tones G S (sheet k).rows y f g) := by
  intro i hi hz
  rw [record_bumps p w he hi,card_eq_zero] at hz
  rw [digit_tones hi,digit_tones hi]
  refine congrArg (· % 3) (sum_congr rfl fun z ha => congrArg Fin.val (ho z ?_))
  intro hb
  have hm : z ∈ bumps G (sheet k).rows y f (B e) i :=
    mem_inter.mpr ⟨(mem_sdiff.mp ha).1,hb⟩
  rw [hz] at hm
  exact notMem_empty _ hm

private theorem marginal_target {u : ℕ} (hu : u < 3) (n : ℕ) :
    ∃ d : Hue, d ≠ topHue ∧ (d.val + n) % 3 = u := by
  refine ⟨⟨(u + 3 - n % 3) % 3,by omega⟩,?_,?_⟩
  · intro eq
    have : (u + 3 - n % 3) % 3 = 3 := congrArg Fin.val eq
    omega
  · dsimp only
    omega

private theorem marginal_shift (d j : ℕ) :
    ∃ t < 3, t ≠ 0 ∧ (1*d+t) % 3 ≠ j := by
  by_cases he : (1*d+1) % 3 = j
  · exact ⟨2,by decide,by decide,by omega⟩
  exact ⟨1,by decide,by decide,he⟩

private theorem marginal_change {i j : Hue} {t : ℕ} (hi : i ≠ topHue) (hj : j ≠ topHue)
    (ht : t < 3) (hn : t ≠ 0) :
    ((adjusts 1 t i).val + (adjusts 1 t j).val) % 3 ≠ (i.val + j.val) % 3 := by
  rw [adjusts,ite_eq_right hi,adjusts,ite_eq_right hj]
  dsimp only [one_mul]
  omega

theorem marginal (p : Central G k S f y a b q h v r U)
    (w : Wood (G.restrict (G.verts \ S)) a b q h N x B)
    (he : e ∈ foliage (G.restrict (G.verts \ S)) q h N x) :
    Fiber.Local (slots (sheet k).rows y).length (record G (sheet k).rows y f (B e))
      (actual G S (sheet k).rows y f q h N x B) := by
  rintro _ ⟨c,co,rfl⟩ i hi
  let u := face (sheet k).rows y f i
  let A := G.nb u \ S
  have hu : u ∈ S := face_on p.chart hi
  have sub : G.nb u ∩ B e ⊆ A := by
    intro z hz
    obtain ⟨hadj,hB⟩ := mem_inter.mp hz
    exact mem_sdiff.mpr ⟨hadj,(mem_sdiff.mp (mem_inter.mp ((w.branch e he).sub hB)).2).2⟩
  rw [record_bumps p w he hi]
  constructor
  · intro h1 m hm
    obtain ⟨z,hz⟩ := card_eq_one.mp h1
    have hz' : z ∈ G.nb u ∩ B e := by
      change z ∈ bumps G (sheet k).rows y f (B e) i
      rw [hz]
      exact mem_singleton_self _
    obtain ⟨ne,deg,_⟩ := w.contact co he hu hz'
    obtain ⟨d,hd,goal⟩ := marginal_target hm (∑ t ∈ A.erase z, (c t).val)
    obtain ⟨g,hg,hgz,ho⟩ := w.repaint (fun _ hf => (w.tuned p hf).1) co he
      (mem_inter.mp hz').2 ne deg d hd
    refine ⟨_,⟨g,hg,rfl⟩,stable p w he ho,?_⟩
    have rest : ∑ t ∈ A.erase z, (g t).val = ∑ t ∈ A.erase z, (c t).val := by
      refine sum_congr rfl fun t ht => congrArg Fin.val (ho t ?_)
      intro hb
      have hmem : t ∈ bumps G (sheet k).rows y f (B e) i :=
        mem_inter.mpr ⟨(mem_sdiff.mp (mem_erase.mp ht).2).1,hb⟩
      rw [hz] at hmem
      exact (mem_erase.mp ht).1 (mem_singleton.mp hmem)
    rw [digit_tones hi,← add_sum_erase A (fun t => (g t).val) (sub hz'),hgz,rest]
    exact goal
  · intro h2
    have eq : A = bumps G (sheet k).rows y f (B e) i :=
      (eq_of_subset_of_card_le sub (((port_count p hi).1.le.trans (port_count p hi).2).trans
        h2.ge)).symm
    obtain ⟨z,t,ne,pair⟩ := card_eq_two.mp h2
    have hz : z ∈ G.nb u ∩ B e := by
      change z ∈ bumps G (sheet k).rows y f (B e) i
      rw [pair]
      simp
    have ht : t ∈ G.nb u ∩ B e := by
      change t ∈ bumps G (sheet k).rows y f (B e) i
      rw [pair]
      simp
    obtain ⟨d,_,_,act⟩ := w.permute co he
    obtain ⟨s,hs,hn,ok⟩ := marginal_shift d (column q h e.1)
    obtain ⟨g,hg,inside,ho⟩ := act 1 (.inl rfl) s hs ok
    refine ⟨_,⟨g,hg,rfl⟩,stable p w he ho,?_⟩
    rw [digit_tones hi,digit_tones hi]
    change (∑ v ∈ A, (g v).val) % 3 ≠ (∑ v ∈ A, (c v).val) % 3
    rw [eq,pair,sum_insert (by simp [ne]),sum_singleton,sum_insert (by simp [ne]),
      sum_singleton,inside z (mem_inter.mp hz).2,inside t (mem_inter.mp ht).2]
    exact marginal_change (w.contact co he hu hz).2.2 (w.contact co he hu ht).2.2 hs hn

end Chroma.Oct.Coarse
end

/- RootDraw -/
section
/-! Gluing rooted drawings along the original fifteen vertices.  The supports
of the new positions need only be disjoint.  In particular, two drawings may
both use the same terminal of the original board. -/

namespace Chroma.Bare.Root
open Finset

variable {s t : Shape} {i n q : ℕ}

theorem move_lt (d : ℕ) (hi : i < 15+n) : move d i < 15+(d+n) := by
  unfold move
  split <;> omega

theorem valid.together (hs : valid s) (ht : valid t) : valid (together s t) := by
  have m : 15+s.count ≤ 15+(s.count+t.count) := by omega
  refine ⟨hs.1.trans_le m,?_⟩
  intro e he
  rcases List.mem_append.mp he with a | b
  · exact ⟨(hs.2 e a).1.trans_le m,(hs.2 e a).2.trans_le m⟩
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp b
  exact ⟨move_lt _ (ht.2 d hd).1,move_lt _ (ht.2 d hd).2⟩

theorem valid.put (hs : valid s) (ht : valid t) (hi : i < s.count) :
    valid (put s i t) := by
  have h := hs.together ht
  refine ⟨h.1,?_⟩
  intro e he
  rcases List.mem_append.mp he with a | b
  · exact h.2 e a
  obtain rfl := List.mem_singleton.mp b
  exact ⟨show 15+i < 15+(s.count+t.count) by omega,move_lt _ ht.1⟩

theorem valid.cut (hs : valid s) : valid (cut s) := by
  refine ⟨hs.1,?_⟩
  intro e he
  rcases List.mem_append.mp he with a | b
  · exact hs.2 e a
  obtain rfl := List.mem_singleton.mp b
  exact ⟨hs.1,show 13 < 15+s.count by omega⟩

theorem valid.start (hq : 1 ≤ q) : valid (start q) := by
  refine ⟨show 15 < 15+q by omega,?_⟩
  intro e he
  change e ∈ (if q = 1 then [] else
    (List.range q).map fun i => (15+i,15+OS.roll q i)) at he
  split at he
  · contradiction
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
  exact ⟨Nat.add_lt_add_left (List.mem_range.mp hj) _,Nat.add_lt_add_left (OS.roll_lt hq j) _⟩

variable {V : Type} [DecidableEq V] {G : Frame V}
  {B S T D : Finset V} {f c y g h : ℕ → V} {x w : V}

/-- A drawing with a specified labelling function.  This allows the induction
on children to keep track of the positions of the central circuit. -/
structure Plot (G : Frame V) (f : ℕ → V) (T : Finset V) (x : V)
    (s : Shape) (g : ℕ → V) : Prop where
  base : ∀ i < 15, g i = f i
  inj : ∀ i < 15+s.count, ∀ j < 15+s.count, g i = g j → i = j
  tail : ∀ i < s.count, g (15+i) ∈ T
  pin : g s.pin = x
  edge : ∀ e ∈ s.edges, g e.2 ∈ G.nb (g e.1)

omit [DecidableEq V] in
theorem Lives.plot (lv : Lives G f T x s) : ∃ g, Plot G f T x s g := by
  obtain ⟨g,b,j,m,r,e⟩ := lv
  exact ⟨g,b,fun _ hi _ hk => j (mem_range.mpr hi) (mem_range.mpr hk),m,r,e⟩

omit [DecidableEq V] in
theorem Plot.lives (u : Plot G f T x s g) : Lives G f T x s :=
  ⟨g,u.base,fun i hi j hj => u.inj i (mem_range.mp hi) j (mem_range.mp hj),
    u.tail,u.pin,u.edge⟩

omit [DecidableEq V] in
theorem Lives.mono (lv : Lives G f T x s) (sub : T ⊆ D) : Lives G f D x s := by
  obtain ⟨g,b,j,m,r,e⟩ := lv
  exact ⟨g,b,j,fun i hi => sub (m i hi),r,e⟩

omit [DecidableEq V] in
theorem Plot.mem (u : Plot G f T x s g) (lo : 15 ≤ i) (hi : i < 15+s.count) :
    g i ∈ T := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
  exact u.tail _ (by omega)

omit [DecidableEq V] in
private theorem layEdges (R : Table) (u : Draw.Layout G R g) (es : List (ℕ × ℕ))
    (bd : ∀ e ∈ es, e.1 < R.length ∧ e.2 < R.length)
    (edge : ∀ e ∈ es, g e.2 ∈ G.nb (g e.1)) :
    Draw.Layout G (es.foldl (fun l e => Draw.join l e.1 e.2) R) g := by
  induction es generalizing R with
  | nil => exact u
  | cons e es ih =>
    have he : e ∈ e :: es := List.mem_cons_self
    exact ih _ (u.join (bd e he).1 (bd e he).2 (edge e he))
      (by rw [Draw.join_length]; exact fun d h => bd d (List.mem_cons_of_mem _ h))
      (fun d h => edge d (List.mem_cons_of_mem _ h))

theorem Plot.layout (p : Fault G c y S f B) (u : Plot G f T x s g)
    (vs : valid s) (sub : T ⊆ B) : Draw.Layout G (grid s) g := by
  let R : Table := board ++ List.replicate s.count []
  have b : board.length = 15 := rfl
  have len : R.length = 15+s.count := by simp [R,b]
  have d : Draw.Layout G R g := by
    constructor
    · intro i hi
      rw [len] at hi
      rcases lt_or_ge i 15 with hi' | lo
      · rw [u.base _ hi']
        exact p.layout.mem _ hi'
      exact (mem_sdiff.mp (p.off (sub (u.mem lo hi)))).1
    · rw [len]
      exact u.inj
    intro i hi j hj
    rw [len] at hi ⊢
    change j ∈ (board ++ List.replicate s.count [])[i]?.getD [] at hj
    rcases lt_or_ge i board.length with bi | ge
    · rw [List.getElem?_append_left bi] at hj
      obtain ⟨bj,e⟩ := p.layout.edge _ bi j hj
      rw [u.base _ bi,u.base _ bj]
      exact ⟨by omega,e⟩
    rw [List.getElem?_append_right ge,
      List.getElem?_eq_getElem (by rw [List.length_replicate]; omega),
      List.getElem_replicate] at hj
    contradiction
  exact layEdges R d s.edges (by rw [len]; exact vs.2) u.edge

theorem Lives.copy (p : Fault G c y S f B) (lv : Lives G f T x s)
    (vs : valid s) (sub : T ⊆ B) : ∃ g, G.Copy (grid s) g := by
  obtain ⟨g,u⟩ := lv.plot
  exact ⟨g,(u.layout p vs sub).copy⟩

theorem Lives.copyB (p : Fault G c y S f B) (lv : Lives G f B x s)
    (vs : valid s) : ∃ g, G.Copy (grid s) g := lv.copy p vs (fun _ h => h)

omit [DecidableEq V] in
theorem Lives.cut (lv : Lives G f T x s) (edge : f 13 ∈ G.nb x) :
    Lives G f T x (cut s) := by
  obtain ⟨g,b,j,m,r,e⟩ := lv
  refine ⟨g,b,j,m,r,?_⟩
  intro d hd
  rcases List.mem_append.mp hd with a | k
  · exact e d a
  obtain rfl := List.mem_singleton.mp k
  change g 13 ∈ G.nb (g s.pin)
  rw [b 13 (by decide), r]
  exact edge

/-- Keep all positions of the left drawing and shift only the new positions
of the right drawing. -/
def splice (n : ℕ) (g h : ℕ → V) (i : ℕ) : V :=
  if i < 15+n then g i else h (i-n)

omit [DecidableEq V] in
theorem splice_old (g h : ℕ → V) (hi : i < 15+n) : splice n g h i = g i :=
  ite_eq_left hi

omit [DecidableEq V] in
theorem splice_move (n : ℕ) (same : ∀ i < 15, g i = h i) (i : ℕ) :
    splice n g h (move n i) = h i := by
  by_cases hi : i < 15
  · rw [move,ite_eq_left hi,splice_old _ _ (by omega),same i hi]
  rw [move,ite_eq_right hi,splice,ite_eq_right (by omega),Nat.add_sub_cancel]

omit [DecidableEq V] in
theorem Plot.same (u : Plot G f T x s g) (r : Plot G f D w t h) :
    ∀ i < 15, g i = h i :=
  fun i hi => (u.base i hi).trans (r.base i hi).symm

omit [DecidableEq V] in
theorem Plot.apart (u : Plot G f T x s g) (r : Plot G f D w t h)
    (sep : Disjoint T D) (i : ℕ) (hi : i < 15+s.count)
    (j : ℕ) (lo : 15 ≤ j) (hj : j < 15+t.count) : g i ≠ h j := by
  intro e
  rcases lt_or_ge i 15 with bi | ge
  · have := r.inj i (by omega) j hj ((u.same r i bi).symm.trans e)
    omega
  have m := u.mem ge hi
  rw [e] at m
  exact disjoint_left.mp sep m (r.mem lo hj)

theorem Plot.pair (u : Plot G f T x s g) (r : Plot G f D w t h)
    (vs : valid s) (_vt : valid t) (sep : Disjoint T D) :
    Plot G f (T ∪ D) x (together s t) (splice s.count g h) := by
  refine ⟨fun i hi => (splice_old _ _ (by omega)).trans (u.base i hi),?_,?_,
    (splice_old _ _ vs.1).trans u.pin,?_⟩
  · intro i hi j hj e
    change i < 15+(s.count+t.count) at hi
    change j < 15+(s.count+t.count) at hj
    unfold splice at e
    split_ifs at e with bi bj bj
    · exact u.inj i bi j bj e
    · exact (u.apart r sep i bi _ (by omega) (by omega) e).elim
    · exact (u.apart r sep j bj _ (by omega) (by omega) e.symm).elim
    have := r.inj _ (by omega) _ (by omega) e
    omega
  · intro i hi
    change i < s.count+t.count at hi
    unfold splice
    split
    · exact mem_union_left _ (u.tail i (by omega))
    exact mem_union_right _ (r.mem (by omega) (by omega))
  intro e he
  rcases List.mem_append.mp he with a | b
  · rw [splice_old _ _ (vs.2 e a).1,splice_old _ _ (vs.2 e a).2]
    exact u.edge e a
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp b
  change splice s.count g h (move s.count d.2) ∈ G.nb (splice s.count g h (move s.count d.1))
  rw [splice_move _ (u.same r),splice_move _ (u.same r)]
  exact r.edge d hd

theorem Plot.put (u : Plot G f T x s g) (r : Plot G f D w t h)
    (vs : valid s) (vt : valid t) (sep : Disjoint T D)
    (hi : i < s.count) (edge : w ∈ G.nb (g (15+i))) :
    Plot G f (T ∪ D) x (put s i t) (splice s.count g h) := by
  have b := u.pair r vs vt sep
  refine ⟨b.base,b.inj,b.tail,b.pin,?_⟩
  intro e he
  rcases List.mem_append.mp he with a | b'
  · exact b.edge e a
  obtain rfl := List.mem_singleton.mp b'
  change splice s.count g h (move s.count t.pin) ∈ G.nb (splice s.count g h (15+i))
  rw [splice_move _ (u.same r),r.pin,splice_old _ _ (by omega)]
  exact edge

theorem Lives.pair (ls : Lives G f T x s) (lt : Lives G f D w t)
    (vs : valid s) (vt : valid t) (sep : Disjoint T D) :
    Lives G f (T ∪ D) x (together s t) := by
  obtain ⟨g,u⟩ := ls.plot
  obtain ⟨h,r⟩ := lt.plot
  exact (u.pair r vs vt sep).lives

variable {a prev : V} {v z : ℕ → V} {U : ℕ → Finset V}

theorem Plot.initial (p : Fault G c y S f B) (sub : (range s.count).image v ⊆ B)
    (inj : Set.InjOn v (↑(range s.count) : Set ℕ))
    (pin : Draw.extend 15 f v s.pin = x)
    (edge : ∀ e ∈ s.edges, Draw.extend 15 f v e.2 ∈ G.nb (Draw.extend 15 f v e.1)) :
    Plot G f ((range s.count).image v) x s (Draw.extend 15 f v) := by
  refine ⟨fun _ h => Draw.old h,?_,?_,pin,edge⟩
  · have fresh (i : ℕ) (hi : i < s.count) (j : ℕ) (hj : j < 15) : v i ≠ f j :=
      p.fresh_board (sub (mem_image_of_mem v (mem_range.mpr hi))) j hj
    intro i hi j hj e
    unfold Draw.extend at e
    split_ifs at e with bi bj bj
    · exact p.model.inj (mem_range.mpr bi) (mem_range.mpr bj) e
    · exact (fresh _ (by omega) _ bi e.symm).elim
    · exact (fresh _ (by omega) _ bj e).elim
    have := inj (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) e
    omega
  intro i hi
  rw [Draw.new]
  exact mem_image_of_mem v (mem_range.mpr hi)

theorem Fork.plot (p : Fault G c y S f B) (d : Fork G B f a T x prev q v z U)
    (sub : T ⊆ B) : Plot G f ((range q).image v) x (start q) (Draw.extend 15 f v) := by
  refine Plot.initial (s := start q) (v := v) p (fun _ h => sub (d.inside h)) ?_
    ((Draw.new 15 0).trans d.center) ?_
  · rcases d.cycle with e | h
    · intro i hi j hj _
      have hi' : i < q := mem_range.mp hi
      have hj' : j < q := mem_range.mp hj
      omega
    exact h.inj
  intro e he
  change e ∈ (if q = 1 then [] else
    (List.range q).map fun i => (15+i,15+OS.roll q i)) at he
  split at he
  · contradiction
  rename_i nq
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
  change Draw.extend 15 f v (15+OS.roll q j) ∈ G.nb (Draw.extend 15 f v (15+j))
  rw [Draw.new,Draw.new]
  exact G.restrict_sub B _ ((d.cycle.resolve_left nq).edge j (List.mem_range.mp hj))

theorem rootAt_lt (hq : 1 ≤ q) (hi : i < degree q) : rootAt q i < q := by
  unfold rootAt
  unfold degree at hi
  split <;> split at hi <;> omega

/-- A list of selected children, numbered at the parent block.  Children can
be omitted or attached in a different order, without changing their slots. -/
def selected (q : ℕ) (l : List (Shape × ℕ)) : Shape :=
  l.foldl (fun s r => put s (rootAt q r.2) r.1) (start q)

private theorem Fork.finish (d : Fork G B f a T x prev q v z U)
    (l : List (Shape × ℕ)) (nd : (l.map Prod.snd).Nodup)
    (kids : ∀ r ∈ l, r.2 < degree q ∧ valid r.1 ∧ Lives G f (U r.2) (z r.2) r.1)
    (u : Plot G f D x s g) (vs : valid s) (sub : D ⊆ T) (size : q ≤ s.count)
    (core : ∀ j < q, g (15+j) = v j) (free : ∀ r ∈ l, Disjoint D (U r.2)) :
    let t := l.foldl (fun s r => put s (rootAt q r.2) r.1) s
    valid t ∧ Lives G f T x t := by
  induction l generalizing s D g with
  | nil => exact ⟨vs,u.lives.mono sub⟩
  | cons r l ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    have hr : r ∈ r :: l := List.mem_cons_self
    obtain ⟨lt,vt,lv⟩ := kids r hr
    obtain ⟨h,b⟩ := lv.plot
    have ri := rootAt_lt d.size lt
    have edge : z r.2 ∈ G.nb (g (15+rootAt q r.2)) := by
      rw [core _ ri]
      exact d.attach _ lt
    have at' := ri.trans_le size
    apply ih nd.2 (fun k hk => kids k (List.mem_cons_of_mem _ hk))
      (u.put b vs vt (free _ hr) at' edge) (vs.put vt at')
      (union_subset sub (d.sub _ lt).1) (size.trans (Nat.le_add_right _ _))
    · intro j hj
      rw [splice_old _ _ (by omega),core j hj]
    intro k hk
    have hk' := List.mem_cons_of_mem r hk
    have ne : r.2 ≠ k.2 := fun e => nd.1 (List.mem_map.mpr ⟨k,hk,e.symm⟩)
    exact disjoint_union_left.mpr ⟨free k hk',d.sep _ lt _ (kids k hk').1 ne⟩

theorem Fork.draw (p : Fault G c y S f B) (d : Fork G B f a T x prev q v z U)
    (sub : T ⊆ B) (l : List (Shape × ℕ)) (nd : (l.map Prod.snd).Nodup)
    (kids : ∀ r ∈ l, r.2 < degree q ∧ valid r.1 ∧ Lives G f (U r.2) (z r.2) r.1) :
    valid (selected q l) ∧ Lives G f T x (selected q l) :=
  d.finish l nd kids (d.plot p sub) (valid.start d.size) d.inside le_rfl
    (fun j _ => Draw.new 15 j) (fun r h => (d.away _ (kids r h).1).symm)

theorem branch_eq (q n : ℕ) (kids : ℕ → Shape) :
    branch q ((List.range n).map kids) =
      selected q ((List.range n).map (fun j => (kids j,j))) := by
  have e : ((List.range n).map kids).zipIdx =
      (List.range n).map (fun j => (kids j,j)) := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp
  rw [branch,e,selected]

theorem Fork.grow (p : Fault G c y S f B) (d : Fork G B f a T x prev q v z U)
    (sub : T ⊆ B) (kids : ℕ → Shape)
    (h : ∀ i < degree q, valid (kids i) ∧ Lives G f (U i) (z i) (kids i)) :
    Lives G f T x (branch q ((List.range (degree q)).map kids)) := by
  rw [branch_eq]
  apply (d.draw p sub _ ?_ ?_).2
  · simpa [List.map_map,Function.comp_def] using List.nodup_range (n := degree q)
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  exact ⟨List.mem_range.mp hi,h i (List.mem_range.mp hi)⟩

/-- Reversing a circuit fixes its zeroth vertex.  The children themselves
are reversed without a fixed initial slot, including the singleton case. -/
def turn (q i : ℕ) : ℕ := if i = 0 then 0 else q-i

def back (q i : ℕ) : ℕ := degree q - (i+1)

theorem turn_lt (hi : i < q) : turn q i < q := by
  unfold turn
  split <;> omega

theorem turn_turn (hi : i < q) : turn q (turn q i) = i := by
  unfold turn
  split_ifs <;> omega

theorem back_lt (hi : i < degree q) : back q i < degree q := by
  unfold back
  omega

theorem back_back (hi : i < degree q) : back q (back q i) = i := by
  unfold back
  omega

theorem turn_roll (hi : i < q) : OS.roll q (turn q (OS.roll q i)) = turn q i := by
  by_cases h : i+1 < q
  · rw [show OS.roll q i = i+1 from ite_eq_left h,
      show turn q (i+1) = q-(i+1) from ite_eq_right (by omega)]
    unfold OS.roll turn
    split_ifs <;> omega
  rw [show OS.roll q i = 0 from ite_eq_right h,show turn q 0 = 0 from rfl]
  unfold OS.roll turn
  split_ifs <;> omega

theorem turn_root (hi : i < degree q) : turn q (rootAt q i) = rootAt q (back q i) := by
  by_cases h : q = 1
  · subst q
    rfl
  simp only [turn,rootAt,back,degree,h,ite_false] at hi ⊢
  split <;> omega

theorem turn_image :
    (range q).image (fun i => v (turn q i)) = (range q).image v := by
  ext w
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact mem_image_of_mem v (mem_range.mpr (turn_lt (mem_range.mp hj)))
  intro h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact mem_image.mpr ⟨turn q j,mem_range.mpr (turn_lt (mem_range.mp hj)),
    congrArg v (turn_turn (mem_range.mp hj))⟩

omit [DecidableEq V] in
theorem turn_circuit (d : G.Circuit q v) : G.Circuit q (fun i => v (turn q i)) := by
  refine ⟨d.size,?_,?_⟩
  · intro i hi j hj e
    have a := mem_range.mp hi
    have b := mem_range.mp hj
    have k := d.inj (mem_range.mpr (turn_lt a)) (mem_range.mpr (turn_lt b)) e
    exact (turn_turn a).symm.trans ((congrArg (turn q) k).trans (turn_turn b))
  intro i hi
  have e := d.edge _ (turn_lt (OS.roll_lt d.pos i))
  rw [turn_roll hi] at e
  exact G.symm e

theorem Fork.exchange (d : Fork G B f a T x prev q v z U) :
    Fork G B f a T x prev q (fun i => v (turn q i))
      (fun i => z (back q i)) (fun i => U (back q i)) where
  size := d.size
  odd := d.odd
  small := d.small
  block := by rw [turn_image]; exact d.block
  center := d.center
  inside := by rw [turn_image]; exact d.inside
  cycle := d.cycle.imp_right turn_circuit
  attach := by
    intro i hi
    rw [turn_root hi]
    exact d.attach _ (back_lt hi)
  fresh := by
    intro i hi
    rw [turn_image]
    exact d.fresh _ (back_lt hi)
  distinct := by
    rintro rfl
    exact (d.distinct rfl).symm
  before := by
    rintro rfl
    exact (d.before rfl).symm
  next := by
    intro i hi
    rw [turn_root hi]
    exact d.next _ (back_lt hi)
  sub := fun _ hi => d.sub _ (back_lt hi)
  away := by
    intro i hi
    rw [turn_image]
    exact d.away _ (back_lt hi)
  sep := by
    intro i hi j hj ne
    apply d.sep _ (back_lt hi) _ (back_lt hj)
    intro e
    exact ne ((back_back hi).symm.trans ((congrArg (back q) e).trans (back_back hj)))
  twins := by
    rcases d.twins with h | ⟨hq,i,hi,h⟩
    · exact .inl (fun _ hi => h _ (back_lt hi))
    refine .inr ⟨hq,degree q - (i+2),by omega,?_⟩
    intro j hj
    rw [h _ (back_lt hj)]
    unfold back
    omega

end Chroma.Bare.Root
end

/- RootClear -/
section
namespace Chroma.Bare
open Root

variable {V : Type} [DecidableEq V] {G : Frame V} {c y f : ℕ → V}
  {B S T : Finset V} {x : V} {s : Shape}

/-- Any actual drawing on the final board survives the rejection tests. -/
theorem Fault.clear (F : Fault G c y S f B) (cp : ∃ g, G.Copy (grid s) g) :
    Root.clear s := by
  obtain ⟨g,hg⟩ := cp
  rintro ⟨w,hw⟩
  exact Oct.reject_sound F.final.toLongStage F.final.prior hw g hg

namespace Root

theorem Lives.clear (F : Fault G c y S f B) (lv : Lives G f T x s)
    (vs : valid s) (sub : T ⊆ B) : clear s :=
  F.clear (lv.copy F vs sub)

end Root
end Chroma.Bare
end

/- RootTrace -/
section
/-! Draw any nonempty interval of the nonparent sites of a cyclic fork.
For a full circuit one extra site is retained for the parent. A skipped
child consumes a site but contributes neither new positions nor edges. -/

namespace Chroma.Bare.Root
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {c y f v z g : ℕ → V}
  {B S T C : Finset V} {U : ℕ → Finset V} {a x p w : V} {q : ℕ} {s : Shape}

private def addSite (d : ℕ) (t : Shape) (e : ℕ × ℕ) : Shape :=
  if e.1 = 97 then t else put t (d+e.2) (item e.1)

private theorem indexed (k : ℕ) (m : ℕ → ℕ) :
    ((List.range k).map m).zipIdx = (List.range k).map (fun i => (m i,i)) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

/-- At every remaining site the attachment vertex stays fixed and all
positions allocated so far are disjoint from the child's support. -/
private theorem Fork.fold_sites (D : Fork G B f a T x p q v z U)
    (m : ℕ → ℕ) (hm : ∀ i < degree q, m i = 97 ∨
      m i < 97 ∧ Lives G f (U i) (z i) (item (m i)))
    (b d : ℕ) (l : List ℕ) (nd : l.Nodup)
    (u : Plot G f C w s g) (hs : valid s) (sub : C ⊆ T)
    (fit : ∀ i ∈ l, b+i < degree q ∧ d+i < s.count ∧
      g (15+(d+i)) = v (rootAt q (b+i)) ∧ Disjoint C (U (b+i))) :
    let t := (l.map (fun i => (m (b+i),i))).foldl (addSite d) s
    valid t ∧ Lives G f T w t := by
  induction l generalizing C s g with
  | nil => exact ⟨hs,u.lives.mono sub⟩
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp nd
    obtain ⟨bi,di,gi,sep⟩ := fit i List.mem_cons_self
    have rest := fun j hj => fit j (List.mem_cons_of_mem i hj)
    rw [List.map_cons,List.foldl_cons]
    have add : addSite d s (m (b+i),i) =
        (if m (b+i) = 97 then s else put s (d+i) (item (m (b+i)))) := rfl
    rw [add]
    by_cases skip : m (b+i) = 97
    · rw [ite_eq_left skip]
      exact ih hl u hs sub rest
    rw [ite_eq_right skip]
    obtain ⟨h,ph⟩ := ((hm _ bi).resolve_left skip).2.plot
    have vs := item_valid (m (b+i))
    have edge : z (b+i) ∈ G.nb (g (15+(d+i))) := by rw [gi]; exact D.attach _ bi
    refine ih hl (u.put ph hs vs sep di edge) (hs.put vs di)
      (union_subset sub (D.sub _ bi).1) ?_
    intro j hj
    obtain ⟨bj,dj,gj,sj⟩ := rest j hj
    have ne : b+i ≠ b+j := fun e => hi ((Nat.add_left_cancel e).symm ▸ hj)
    exact ⟨bj,dj.trans_le (Nat.le_add_right _ _),
      (splice_old _ _ (Nat.add_lt_add_left dj _)).trans gj,
      disjoint_union_left.mpr ⟨sj,D.sep _ bi _ bj ne⟩⟩

private def strip (k : ℕ) : Shape :=
  ⟨k,15,(List.range (k-1)).map fun i => (15+i,15+(i+1))⟩

private theorem strip_valid {k : ℕ} (hk : 0 < k) : valid (strip k) := by
  refine ⟨show 15 < 15+k by omega,?_⟩
  intro e he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  have := List.mem_range.mp hi
  exact ⟨show 15+i < 15+k by omega,show 15+(i+1) < 15+k by omega⟩

/-- Draw the chain that begins at site b+1. -/
private theorem Fork.strip_plot (F : Fault G c y S f B)
    (P : Piece G B f a T x p) (D : Fork G B f a T x p q v z U)
    (hq : 5 ≤ q) (b k : ℕ) (h : b+k ≤ q-1) :
    let r := fun i => v (b+i+1)
    (range k).image r ⊆ (range q).image v ∧
      Plot G f ((range k).image r) (r 0) (strip k) (Draw.extend 15 f r) := by
  let r := fun i => v (b+i+1)
  have rc := D.cycle.resolve_left (show q ≠ 1 by omega)
  have lt : ∀ i ∈ range k, b+i+1 < q := by
    intro i hi
    have := mem_range.mp hi
    omega
  have sub : (range k).image r ⊆ (range q).image v := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact mem_image_of_mem v (mem_range.mpr (lt i hi))
  refine ⟨sub,Plot.initial (s := strip k) (v := r) (x := r 0) F (sub.trans (D.inside.trans P.sub)) ?_ (Draw.new 15 0) ?_⟩
  · intro i hi j hj e
    have := rc.inj (mem_range.mpr (lt i hi)) (mem_range.mpr (lt j hj)) e
    omega
  intro e he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  have := List.mem_range.mp hi
  change Draw.extend 15 f r (15+(i+1)) ∈ G.nb (Draw.extend 15 f r (15+i))
  rw [Draw.new, Draw.new]
  have adj := G.restrict_sub B _ (rc.edge (b+i+1) (by omega))
  rw [OS.roll,ite_eq_left (by omega)] at adj
  exact adj

theorem Fork.trace_path (F : Fault G c y S f B)
    (P : Piece G B f a T x p) (D : Fork G B f a T x p q v z U)
    (hq : 5 ≤ q) (m : ℕ → ℕ)
    (hm : ∀ i < degree q, m i = 97 ∨ m i < 97 ∧ Lives G f (U i) (z i) (item (m i)))
    (b k : ℕ) (hk : 0 < k) (h : b+k ≤ q-1) :
    let t := wind false ((List.range k).map fun i => m (b+i))
    valid t ∧ Lives G f T (v (b+1)) t := by
  obtain ⟨sub,u⟩ := D.strip_plot F P hq b k h
  rw [wind,indexed,List.length_map,List.length_range]
  refine D.fold_sites m hm b 0 (List.range k) List.nodup_range u
    (strip_valid hk) (sub.trans D.inside) ?_
  intro i hi
  have ik := List.mem_range.mp hi
  have ne : q ≠ 1 := by omega
  have bi : b+i < degree q := by rw [degree,ite_eq_right ne]; omega
  refine ⟨bi,by rw [Nat.zero_add]; exact ik,?_,(D.away _ bi).symm.mono_left sub⟩
  rw [Draw.new,Nat.zero_add,rootAt,ite_eq_right ne]

theorem Fork.trace_ring (F : Fault G c y S f B)
    (P : Piece G B f a T x p) (D : Fork G B f a T x p q v z U)
    (hq : 5 ≤ q) (m : ℕ → ℕ)
    (hm : ∀ i < degree q, m i = 97 ∨ m i < 97 ∧ Lives G f (U i) (z i) (item (m i))) :
    let t := wind true ((List.range (q-1)).map m)
    valid t ∧ Lives G f T x t := by
  have ne : q ≠ 1 := by omega
  have data : ∀ i ∈ List.range (q-1), 0+i < degree q ∧ 1+i < (start q).count ∧
      Draw.extend 15 f v (15+(1+i)) = v (rootAt q (0+i)) ∧
        Disjoint ((range q).image v) (U (0+i)) := by
    intro i hi
    have iq := List.mem_range.mp hi
    have deg : 0+i < degree q := by rw [degree,ite_eq_right ne]; omega
    refine ⟨deg,show 1+i < q by omega,?_,(D.away _ deg).symm⟩
    rw [Draw.new,Nat.zero_add,rootAt,ite_eq_right ne,Nat.add_comm 1]
  rw [wind,indexed,List.length_map,List.length_range,show q-1+1 = q by omega]
  have done := D.fold_sites m hm 0 1 _ List.nodup_range
    (D.plot F P.sub) (valid.start D.size) D.inside data
  simp only [Nat.zero_add] at done
  exact done

/-- A word obtained by omitting any subset of children passes both
the linear and the circular tests. -/
theorem Fork.windows (F : Fault G c y S f B)
    (P : Piece G B f a T x p) (D : Fork G B f a T x p q v z U)
    (hq : 5 ≤ q) (m : ℕ → ℕ)
    (hm : ∀ i < degree q, m i = 97 ∨ m i < 97 ∧ Lives G f (U i) (z i) (item (m i))) :
    (∀ b k, 0 < k → b+k ≤ q-1 → clear (wind false ((List.range k).map fun i => m (b+i)))) ∧
      clear (wind true ((List.range (q-1)).map m)) := by
  constructor
  · intro b k hk h
    obtain ⟨vs,lv⟩ := D.trace_path F P hq m hm b k hk h
    exact lv.clear F vs P.sub
  obtain ⟨vs,lv⟩ := D.trace_ring F P hq m hm
  exact lv.clear F vs P.sub

end Chroma.Bare.Root
end

/- RootReady -/
section
namespace Chroma.Bare.Root

variable {V : Type} [DecidableEq V] {G : Frame V} {c y f v z : ℕ → V}
  {B S T : Finset V} {U : ℕ → Finset V} {a x p : V} {q j : ℕ}

/-- Three facts about the projected catalogue. In particular replacing
the marked entries by 97 does not conceal any contact with port 14. -/
private theorem projection (hj : j < 97) :
    (if active j then 97 else j) ∈ letters ∧
      ((if active j then 97 else j) = 97 ↔ active j = true) ∧
      ((if active j then 97 else j) = 96 ↔ (item j).pin = 14) := by
  have all : ∀ k : Fin 97, (if active k then 97 else k.val) ∈ letters ∧
      ((if active k then 97 else k.val) = 97 ↔ active k = true) ∧
      ((if active k then 97 else k.val) = 96 ↔ (item k).pin = 14) := by
    decide +kernel
  exact all ⟨j,hj⟩

omit [DecidableEq V] in
private theorem port14 (lv : Lives G f T x (item j)) : (item j).pin = 14 ↔ x = f 14 := by
  obtain ⟨g,u⟩ := lv.plot
  have h := u.base 14 (by decide)
  constructor
  · intro e
    rw [← u.pin,e,h]
  intro e
  exact u.inj _ (item_valid j).1 14 (by omega) (u.pin.trans (e.trans h.symm))

/-- All hypotheses needed for the window enumeration follow from actual
child drawings and uniqueness of the child marked at port 13. -/
theorem Fork.windows_ready (F : Fault G c y S f B)
    (P : Piece G B f a T x p) (D : Fork G B f a T x p q v z U)
    (hq : 5 ≤ q) (m : ℕ → ℕ)
    (hm : ∀ i < degree q, m i < 97 ∧ Lives G f (U i) (z i) (item (m i)))
    (ha : ∀ i < degree q, ∀ j < degree q, active (m i) = true → active (m j) = true → i = j) :
    Window.Ready q (fun i => if active (m i) then 97 else m i) := by
  let w := fun i => if active (m i) then 97 else m i
  have hdeg : degree q = q-1 := ite_eq_right (by omega : q ≠ 1)
  obtain ⟨path,ring⟩ := D.windows F P hq w (by
    intro i hi
    unfold w
    split
    · exact .inl rfl
    exact .inr (hm i hi))
  have twins := D.twins
  rw [hdeg] at hm ha twins
  have equiv : ∀ i < q-1, w i = 96 ↔ z i = f 14 :=
    fun i hi => (projection (hm i hi).1).2.2.trans (port14 (hm i hi).2)
  refine ⟨fun i hi => (projection (hm i hi).1).1,?_,?_,path,ring⟩
  · intro i hi j hj ei ej
    exact ha i hi j hj ((projection (hm i hi).1).2.1.mp ei) ((projection (hm j hj).1).2.1.mp ej)
  rcases twins with nt | ⟨n,i,hi,h⟩
  · exact .inl (fun i hi e => nt i hi ((equiv i hi).mp e))
  exact .inr ⟨n,i,hi,fun j hj => (equiv j hj).trans (h j hj)⟩

end Chroma.Bare.Root
end

/- RootValid -/
section
namespace Chroma.Bare.Root

variable {q : ℕ} {ps : List Shape} {l : List (Shape × ℕ)}

/-- The range check for the fold uses the original circuit size.  Each
extension keeps the earlier positions fixed, even when another child is a bare port. -/
private theorem valid_fold (hq : 1 ≤ q) (ok : ∀ r ∈ l, r.2 < degree q ∧ valid r.1)
    (s : Shape) (hs : valid s) (room : q ≤ s.count) :
    valid (l.foldl (fun t r => put t (rootAt q r.2) r.1) s) := by
  induction l generalizing s with
  | nil => exact hs
  | cons r l ih =>
    obtain ⟨hr,vr⟩ := ok r List.mem_cons_self
    exact ih (fun z hz => ok z (List.mem_cons_of_mem _ hz)) _
      (hs.put vr ((rootAt_lt hq hr).trans_le room)) (room.trans (Nat.le_add_right _ _))

theorem valid.selected (hq : 1 ≤ q) (ok : ∀ r ∈ l, r.2 < degree q ∧ valid r.1) :
    valid (selected q l) :=
  valid_fold hq ok (Root.start q) (valid.start hq) le_rfl

theorem valid.branch (hq : 1 ≤ q) (len : ps.length ≤ degree q)
    (good : ∀ s ∈ ps, valid s) : valid (branch q ps) := by
  apply valid.selected (l := ps.zipIdx) hq
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have hi' : i < ps.length := by simpa using hi
  simpa using And.intro (hi'.trans_le len) (good ps[i] (List.getElem_mem _))

end Chroma.Bare.Root
end

/- RootMark -/
section
namespace Chroma.Bare.Root
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {c y f v z : ℕ → V}
  {B S T : Finset V} {U : ℕ → Finset V} {a x p : V} {q i j : ℕ}

/-- Each marked child accounts for a contact different from the chosen
parent contact. A direct port uses a vertex of the central block, while
a nontrivial drawing uses a vertex in the child's own support. -/
private theorem Fork.active_touch (P : Piece G B f a T x p)
    (D : Fork G B f a T x p q v z U) (hi : i < degree q)
    (hj : j < 97) (lv : Lives G f (U i) (z i) (item j)) (act : active j = true) :
    ∃ b ∈ B, f 13 ∈ G.nb b ∧ b ≠ a ∧
      ((b = v (rootAt q i) ∧ z i = f 13) ∨ b ∈ U i) := by
  obtain ⟨g,u⟩ := lv.plot
  have base := u.base 13 (by decide)
  rcases active_edge hj act with rfl|⟨k,lo,hi',e⟩
  · have zi : z i = f 13 := u.pin.symm.trans base
    have lt := rootAt_lt D.size hi
    have mem := D.inside (mem_image_of_mem v (mem_range.mpr lt))
    refine ⟨_,P.sub mem,zi ▸ D.attach i hi,?_,.inl ⟨rfl,zi⟩⟩
    intro eq
    rcases P.form with ⟨_,xa,ep⟩|⟨_,off⟩
    · by_cases one : q = 1
      · have ne := D.before one
        have zip : z i = p := zi.trans ep.symm
        rw [degree,ite_eq_left one] at hi
        interval_cases i
        · exact ne.1 zip
        exact ne.2 zip
      have same := (D.cycle.resolve_left one).inj (mem_range.mpr lt)
        (mem_range.mpr D.size) (eq.trans (D.center.trans xa).symm)
      rw [rootAt,ite_eq_right one] at same
      omega
    exact off (eq ▸ mem)
  have mem := u.mem lo hi'
  have edge : g 13 ∈ G.nb (g k) := u.edge _ e
  rw [base] at edge
  have sub := (D.sub i hi).1 mem
  refine ⟨_,P.sub sub,edge,?_,.inr mem⟩
  intro eq
  rcases P.form with ⟨_,xa,_⟩|⟨_,off⟩
  · have hit : g k ∈ (range q).image v :=
      mem_image.mpr ⟨0,mem_range.mpr D.size,(D.center.trans xa).trans eq.symm⟩
    exact disjoint_left.mp (D.away i hi) mem hit
  exact off (eq ▸ sub)

/-- The parent has already used one of the two free incidences of port
13. Every active child must therefore account for the same remaining
contact. The disjoint supports identify which child it is. -/
theorem Fork.unique_active (F : Fault G c y S f B)
    (P : Piece G B f a T x p) (D : Fork G B f a T x p q v z U)
    (ha : a ∈ B) (ae : f 13 ∈ G.nb a) (m : ℕ → ℕ)
    (hm : ∀ i < degree q, m i < 97 ∧ Lives G f (U i) (z i) (item (m i))) :
    ∀ i < degree q, ∀ j < degree q, active (m i) = true → active (m j) = true → i = j := by
  intro i hi j hj ai aj
  obtain ⟨b,hb,eb,ne,ib⟩ := D.active_touch P hi (hm i hi).1 (hm i hi).2 ai
  obtain ⟨d,hd,ed,nd,jd⟩ := D.active_touch P hj (hm j hj).1 (hm j hj).2 aj
  obtain rfl := F.other_active ha ae hb eb ne hd ed nd
  have lt := rootAt_lt D.size hi
  have rt := rootAt_lt D.size hj
  rcases ib with ⟨ib,zi⟩|ib <;> rcases jd with ⟨jd,zj⟩|jd
  · by_cases one : q = 1
    · have ne := D.distinct one
      have eq := zi.trans zj.symm
      rw [degree,ite_eq_left one] at hi hj
      interval_cases i <;> interval_cases j
      · rfl
      · exact (ne eq).elim
      · exact (ne eq.symm).elim
      rfl
    have eq := (D.cycle.resolve_left one).inj (mem_range.mpr lt)
      (mem_range.mpr rt) (ib.symm.trans jd)
    rw [rootAt,rootAt,ite_eq_right one,ite_eq_right one] at eq
    omega
  · exact (disjoint_left.mp (D.away j hj) jd
      (mem_image.mpr ⟨_,mem_range.mpr lt,ib.symm⟩)).elim
  · exact (disjoint_left.mp (D.away i hi) ib
      (mem_image.mpr ⟨_,mem_range.mpr rt,jd.symm⟩)).elim
  by_contra ne
  exact disjoint_left.mp (D.sep i hi j hj ne) ib jd

end Chroma.Bare.Root
end

/- DivideLeaf -/
section
/-! At a leaf whose two exterior neighbours lie in the same bad component,
both missing edges can be given the common parent colour zero. Test the
two contacts together, retaining the earlier core that forces mode T. -/
namespace Chroma.Divide
open Finset Oct Short

namespace LeafProof

/-- Read a colouring with one zero parent at each contact. Any remaining
missing edges at those or other vertices carry the ordinary mark. -/
private def legal (W : Table) (i j : ℕ) (c : ℕ → Hue) : Prop :=
  ∀ u < W.length, let r := typed W u
    c u ∉ r.image c ∧
    if u = i ∨ u = j then c u ≠ 0 ∧
      if r.card = 2 then (insert 0 (r.image c)).card = 2
      else c u ≠ topHue ∧ (insert 0 (insert topHue (r.image c))).card = 2
    else if r.card = 3 then (r.image c).card = 2
    else c u ≠ topHue ∧ (insert topHue (r.image c)).card = 2

private instance (W : Table) (i j : ℕ) (c : ℕ → Hue) : Decidable (legal W i j c) := by
  unfold legal
  infer_instance

private def attached (W : Table) (i j : ℕ) : Table := joinRows W [[]] [(i,0),(j,0)]

/-- The first number encodes a colouring. The rest, if present, is a
geometric obstruction after adjoining the parent. With mode H we must
certify both a colouring and an obstruction valid from row 57 onward. -/
private def valid (b : ℕ) (W : Table) (i j : ℕ) (data : List ℕ) : Prop :=
  let c := Graft.hue (data.headD 0)
  (legal W i j c ∧ Hues 2 {c i,c j}) ∨
  reject (attached W i j) 0 data.tail = true ∨
  (6 < b ∧ reject (attached W i j) 57 data.tail = true ∧
    legal W i j c ∧ Hues 3 {c i,c j})

private instance (b : ℕ) (W : Table) (i j : ℕ) (data : List ℕ) :
    Decidable (valid b W i j data) := by
  simp only [valid,Hues]
  infer_instance

private def covered (b : ℕ) (W : Table) (p : List Table) : Prop :=
  ∀ j < W.length, (typed W j).card ≠ 3 →
    ∀ i < j, (typed W i).card ≠ 3 → valid b W i j ((p.getD j []).getD i [])

private instance (b : ℕ) (W : Table) (p : List Table) : Decidable (covered b W p) := by
  unfold covered
  infer_instance

private def book : ℕ → List (List Table)
  | 4 =>
    [[[],[[0,0,0,3,1,4]],[[0,0,0,3,2,4],[37]]]]
  | 5 =>
    [[[],[[0,1,0,2,4,3,1,5]],[[0,1,0,1,3,4,2,5],[0,0,0,1,5,2]],[[0,0,0,1,3,5],[0,1,0,1,5,3,4,2],[0,0,2,4,3,5]],[[0,0,0,2,4,5],[0,0,1,3,4,5],[0,1,0,1,3,4,5,2],[0,1,0,1,3,5,4,2]]],
     [[],[[12617]],[[5171],[5180]],[[5315],[5324],[3476]],[[0,0,0,5,4,7],[0,0,1,5,4,7],[0,0,2,6,4,7],[0,0,3,6,4,7]]],
     [[],[[0,1,0,3,2,4,1,5]],[[289],[100]]]]
  | 6 =>
    [[[],[[0,1,0,2,6,3,1,8]],[[0,1,0,1,3,6,2,8],[0,0,0,1,8,2]],[[0,0,0,1,3,8],[0,1,0,1,8,3,6,2],[0,0,2,6,3,8]],[[33619],[33628],[5940],[6081]],[[35923],[35932],[7476],[7617],[0,0,4,7,5,8]]],
     [[],[[509001]],[[218163],[218172]],[[218307],[218316],[472212]],[[119619],[119628],[95028],[95172]],[[121923],[121932],[97332],[97476],[325956]]],
     [[],[[3657]],[[3489],[0,1,1,3,5,4,2,6]],[[0,0,0,5,3,6],[389],[0,0,1,2,6,3]],[[0,0,0,5,4,6],[0,0,1,2,4,6],[593],[997]]],
     [[],[[31753]],[[31777],[50468]],[[28817],[20685],[20721]],[[0,1,0,5,3,7,4,8],[0,0,1,6,4,8],[0,0,2,6,4,8],[14944]]]]
  | 7 =>
    [[[],[[1293,3,35,0,7,1,3,5,6,4,2]],[[4209,3,35,0,7,2,4,6,5,3,1],[0,0,0,1,7,2]],[[0,0,0,1,3,7],[4308,3,35,1,7,3,5,6,4,2,0],[1524]],[[0,0,0,2,4,7],[4956],[1812,3,35,2,7,4,6,5,3,1,0],[10177]],[[7251],[0,0,1,3,5,7],[11572],[3393,3,35,3,7,5,6,4,2,0,1],[0,0,4,6,5,7]],[[12883],[14428],[0,0,2,4,6,7],[0,0,3,5,6,7],[12609,3,35,4,7,6,5,3,1,0,2],[13332,3,35,5,7,6,4,2,0,1,3]]],
     [[],[[0,1,0,2,7,3,1,9]],[[201825],[0,0,0,1,9,2]],[[0,0,0,1,3,9],[201876],[201977]],[[11091],[11100],[82740],[82881]],[[11859],[11868],[85044],[85185],[55617]],[[256097],[256148],[0,0,2,7,6,9],[0,0,3,7,6,9],[0,0,4,8,6,9],[0,0,5,8,6,9]]],
     [[],[[0,1,0,2,10,9,1,11]],[[0,1,0,1,9,10,2,11],[0,0,0,1,11,2]],[[2564563],[463324],[2318580]],[[2564947],[463708],[2319156],[0,0,3,7,4,11]],[[642579],[642588],[1105204],[3230932],[3231508]],[[651795],[651804],[1111348],[3240148],[3240724],[0,0,5,8,6,11]]],
     [[],[[0,0,0,7,1,11]],[[3232307],[3232316]],[[3232451],[3232460],[0,0,2,8,3,11]],[[218947],[218956],[124724],[124868]],[[224579],[224588],[122164],[122308],[0,1,4,9,6,10,5,11]],[[1274179],[1274188],[390196],[390340],[0,0,4,9,6,11],[0,0,5,10,6,11]]],
     [[],[[2031945]],[[3489843],[3489852]],[[3489987],[3489996],[3458196]],[[0,0,0,7,4,11],[0,0,1,7,4,11],[3129880],[3129928]],[[3917953],[3917956],[0,0,2,8,5,11],[0,0,3,8,5,11],[0,1,4,9,6,10,5,11]],[[488515],[488524],[1175860],[1176004],[1302852],[517188]]],
     [[],[[12938,3,56,5,0,7,1,6,4,2,3]],[[11361],[14628]],[[4753],[1668],[4249]],[[4737],[1684],[1558],[0,0,2,3,7,4]]],
     [[],[[12825]],[[11553],[13348]],[[7297],[14724],[661]],[[4625],[1604],[9077],[3029]]],
     [[],[[192537]],[[217121],[213093]],[[114837],[115844],[82165]],[[0,1,0,5,2,7,4,9],[0,1,1,6,3,8,4,9],[207376],[59968]]],
     [[],[[127561]],[[127393],[0,1,1,3,7,4,2,9]],[[62625],[0,1,1,2,4,7,3,9],[0,0,1,2,9,3]],[[62985],[0,0,1,2,4,9],[0,1,1,2,9,4,7,3],[0,0,3,7,4,9]],[[0,0,0,6,5,9],[134478],[134514],[23760],[24324]]],
     [[],[[194585]],[[0,0,0,6,2,9],[115749]],[[128161],[0,1,1,2,6,8,3,9],[0,0,1,2,9,3]],[[62033],[25421],[25456],[67538]],[[63569],[27725],[27760],[69074],[0,0,4,7,5,9]]],
     [[],[[0,0,0,6,1,9]],[[63781],[51493]],[[62609],[72142],[70130]],[[62993],[72526],[70514],[0,0,3,7,4,9]],[[0,0,0,6,5,9],[183837],[0,0,2,8,5,9],[23760],[24336]]],
     [[],[[520457]],[[520481],[2036004]],[[520337],[872652],[872688]],[[520721],[873228],[873264],[1888848]],[[510225],[478477],[478513],[380113],[380689]]]]
  | 8 =>
    [[[],[[804109,3,35,0,10,1,3,5,8,4,2]],[[868465,3,35,0,10,2,4,8,5,3,1],[0,0,0,1,10,2]],[[0,0,0,1,3,10],[868564,3,35,1,10,3,5,8,4,2,0],[804340]],[[0,0,0,2,4,10],[869212],[804628,3,35,2,10,4,8,5,3,1,0],[952257]],[[871507],[0,0,1,3,5,10],[953652],[806209,3,35,3,10,5,8,4,2,0,1],[0,0,4,8,5,10]],[[471123],[471132],[537908],[538049],[95041],[97300]],[[507987],[507996],[574772],[574913],[119617],[121876],[0,0,6,9,7,10]]],
     [[],[[0,1,0,2,8,3,1,12]],[[8143969],[0,0,0,1,12,2]],[[0,0,0,1,3,12],[8144020],[8144121]],[[11570003],[11570012],[3490612],[3490753]],[[11570771],[11570780],[3492916],[3493057],[7555393]],[[9222227],[9222236],[1913908],[1914049],[1520449],[1522753]],[[9234515],[9234524],[1950772],[1950913],[1557313],[1559617],[5215297]]],
     [[],[[0,1,0,2,9,3,1,12]],[[0,1,0,1,3,9,2,12],[0,0,0,1,12,2]],[[0,0,0,1,3,12],[0,1,0,1,12,3,9,2],[0,0,2,9,3,12]],[[13697875],[13697884],[13959988],[13960129]],[[13700179],[13700188],[13962292],[13962433],[8132929]],[[8366177],[8366228],[4171796],[4171841],[0,0,4,8,6,12],[0,0,5,8,6,12]],[[8644691],[8644700],[1557556],[1557697],[1950529],[1952833],[0,0,6,10,7,12]]],
     [[],[[5198089]],[[0,1,0,1,10,11,2,12],[0,0,0,1,12,2]],[[10297555],[1904860],[9200116]],[[10298131],[1905436],[9200500],[8147521]],[[2575635],[2559260],[4431412],[13962433],[13963009]],[[2584851],[2568476],[4437556],[13971649],[13972225],[0,0,5,9,6,12]],[[8360457],[0,0,1,10,7,12],[12558868],[0,0,3,8,7,12],[0,0,4,8,7,12],[4163112],[4166184]]],
     [[],[[0,1,0,4,8,5,1,10]],[[297331],[297340]],[[272851],[272860],[0,1,2,6,9,7,3,10]],[[0,1,0,1,5,8,4,10],[0,0,0,1,10,4],[103220],[103364]],[[0,0,0,1,5,10],[0,1,0,1,10,5,8,4],[105521],[105665],[0,0,4,8,5,10]],[[276803],[276812],[0,1,2,3,7,9,6,10],[0,0,2,3,10,6],[94996],[97297]],[[313619],[313628],[0,0,2,3,7,10],[0,1,2,3,10,7,9,6],[119620],[121921],[0,0,6,9,7,10]]],
     [[],[[0,0,0,8,1,14]],[[120923187],[120923196]],[[120923331],[120923340],[0,0,2,9,3,14]],[[220009283],[220009292],[207045428],[207045572]],[[220011587],[220011596],[207047732],[207047876],[0,0,4,10,5,14]],[[71136323],[71136332],[137852980],[137853124],[39793540],[39795844]],[[138270787],[138270796],[70767668],[70767812],[39830404],[39832708],[0,1,6,11,13,12,7,14]]],
     [[],[[33297481]],[[58000435],[58000444]],[[58000579],[58000588],[124978324]],[[56427331],[56427340],[56034100],[56034244]],[[56429635],[56429644],[56036404],[56036548],[122620228]],[[0,0,0,8,6,14],[0,0,1,8,6,14],[50275352],[50275400],[50274632],[50275400]],[[75351107],[75351116],[20436020],[20436164],[18862916],[18865220],[20943940]]],
     [[],[[0,0,0,8,1,14]],[[53842995],[53843004]],[[53843139],[53843148],[0,0,2,9,3,14]],[[203252547],[203252556],[202855220],[202855364]],[[203254851],[203254860],[202857524],[202857668],[0,0,4,10,5,14]],[[20804675],[20804684],[74921012],[74921156],[35615620],[35617924]],[[71160899],[71160908],[137877556],[137877700],[23053124],[23055428],[0,0,6,11,7,14]]],
     [[],[[3953737]],[[7668787],[7668796]],[[7701699],[7701708],[3380372]],[[13992771],[13992780],[4695864],[4663240]],[[13995075],[13995084],[4697400],[4664776],[0,0,4,10,5,12]],[[0,0,0,8,6,12],[0,0,1,8,6,12],[0,0,2,9,6,12],[4154472],[4170120],[4170888]],[[3523651],[3523660],[11786356],[0,0,3,11,7,12],[1557316],[1559620],[0,0,6,9,7,12]]],
     [[],[[808207]],[[608421],[271996]],[[297427],[594597],[546288]],[[793217],[952092],[0,0,0,2,10,4],[592868]],[[929091],[805412],[548532],[0,0,1,3,10,5],[548773]],[[0,0,0,2,6,10],[618637],[237848],[505025],[94996],[622245]],[[189771],[0,0,1,3,7,10],[516404],[238658],[646053],[121921],[193882]]],
     [[],[[12697]],[[49765],[49765]],[[4513],[17572],[4753]],[[16969],[17029],[5656],[37849]]],
     [[],[[0,1,0,6,9,7,1,10]],[[473381],[510245]],[[472709],[509573],[0,1,2,4,8,5,3,10]],[[225921],[250500],[296465],[0,0,2,3,10,4]],[[227361],[251940],[0,0,2,3,5,10],[297281],[298897]]],
     [[],[[248137]],[[962657],[516388]],[[0,0,0,6,3,10],[316036],[868497]],[[881281],[116357],[0,1,2,3,6,8,4,10],[0,0,2,3,10,4]],[[96273],[0,0,1,7,5,10],[531770],[531912],[85826]]],
     [[],[[772121]],[[504865],[250916]],[[226433],[517252],[723093]],[[225817],[250438],[103220],[103362]],[[227353],[251974],[105524],[105666],[297249]]],
     [[],[[248345]],[[0,0,0,6,2,10],[512036]],[[815761],[516484],[803473]],[[0,0,0,6,4,10],[116245],[951153],[0,0,3,8,4,10]],[[801097],[0,0,1,7,5,10],[89650],[89282],[85777]]],
     [[],[[247369]],[[226345],[247078]],[[226441],[247174],[0,0,2,8,3,10]],[[214593],[463428],[100145],[100289]],[[244033],[510533],[89144],[89288],[741257]]],
     [[],[[248394,3,56,6,0,10,1,7,5,9,4]],[[210213],[247077]],[[210309],[247173],[0,0,2,8,3,10]],[[477761],[203332],[71480],[71624]],[[215617],[465476],[85298],[85442],[0,0,4,9,5,10]]],
     [[],[[3129673]],[[3633185],[2084900]],[[3633281],[2084996],[8147088]],[[3621441],[3606085],[3490609],[3490753]],[[2033989],[2037828],[1907764],[1907908],[1511237]]],
     [[],[[770602,3,56,6,0,10,1,7,9,5,2]],[[738849],[725540]],[[226433],[251012],[99574]],[[226817],[251396],[100150],[295505]],[[243985],[518404],[231701],[269770],[270154]]],
     [[],[[55833]],[[58533],[9253]],[[58529],[16838,3,35,1,8,3,5,7,6,4,2],[0,0,1,2,8,3]],[[55817],[0,0,1,2,4,8],[17234,3,35,2,8,4,6,7,5,3,1],[34768]],[[0,0,0,7,5,8],[0,0,1,3,5,8],[19824],[6225],[40709]],[[0,0,0,7,6,8],[29004],[0,0,2,4,6,8],[46289],[9477],[15961]]],
     [[],[[251465]],[[251297],[0,1,1,3,8,4,2,10]],[[508065],[807300],[0,0,1,2,10,3]],[[508425],[0,0,1,2,4,10],[807504],[807908]],[[461061],[44364],[44400],[330961],[331525]],[[0,1,0,7,5,9,6,10],[1024388],[1024592],[0,0,3,8,6,10],[0,0,4,8,6,10],[239112]]],
     [[],[[771097]],[[459941],[469029]],[[459937],[218246],[0,0,1,2,10,3]],[[508421],[672588],[869232],[328658]],[[509957],[674892],[871536],[330962],[809220]],[[993442,3,56,7,0,10,6,9,3,1,2],[1009796],[239696],[239704],[0,0,4,8,6,10],[0,0,5,8,6,10]]],
     [[],[[8112201]],[[7849121],[0,1,1,3,10,9,2,12]],[[3396769],[0,1,1,2,9,10,3,12],[0,0,1,2,12,3]],[[7586385],[14976844],[12863344],[14779344]],[[7587921],[14978380],[12864880],[14781648],[0,0,4,8,5,12]],[[0,0,0,7,6,12],[4929613],[4929649],[1275088],[7418705],[7421009]]],
     [[],[[771337]],[[508193],[203045]],[[510085],[346318],[344306]],[[510469],[346894],[344882],[792134]],[[461061],[728349],[236853],[330949],[331525]],[[993797],[1024516],[1010192],[0,0,3,8,6,10],[0,0,4,8,6,10],[239136]]],
     [[],[[5227785]],[[5227809],[0,0,1,8,2,12]],[[2085009],[12929228],[12929264]],[[2085393],[12929804],[12929840],[0,0,3,9,4,12]],[[10471953],[875790],[875826],[498897],[499473]],[[7332129],[898317],[898353],[488658],[489234],[0,1,5,10,7,11,6,12]]],
     [[],[[5227785]],[[5227809],[0,0,1,8,2,12]],[[2085009],[12915918],[12915954]],[[2085393],[12916494],[12916530],[0,0,3,9,4,12]],[[0,0,0,7,5,12],[5065996],[5066032],[2563297],[2563873]],[[0,0,0,7,6,12],[9254413],[9254449],[1536208],[1536784],[10436113]]],
     [[],[[1037577]],[[1037601],[0,0,1,8,2,12]],[[1037457],[12916942],[12916978]],[[1037841],[12917518],[12917554],[0,0,3,9,4,12]],[[0,0,0,7,5,12],[875788],[875824],[14093521],[14094097]],[[5237009],[5059854],[5059890],[1538256],[1538832],[0,0,5,10,6,12]]],
     [[],[[7589961]],[[7589985],[0,0,1,8,2,12]],[[3662993],[12669388],[12669424]],[[3917345],[12673868],[12673904],[0,1,3,9,6,10,4,12]],[[0,0,0,7,5,12],[7412877],[7412913],[1535184],[1527568]],[[3400849],[13725772],[13725808],[0,0,3,9,6,12],[0,0,4,10,6,12],[4668689]]],
     [[],[[14139401]],[[14139425],[8143140]],[[14090385],[13959373],[13959409]],[[12517985],[0,0,1,8,4,12],[0,0,2,8,4,12],[13312609]],[[0,1,0,7,3,9,5,12],[15697924],[15697936],[14911568],[0,1,4,10,6,11,5,12]],[[5185873],[1930252],[1930288],[4665809],[5202192],[2057232]]],
     [[],[[0,0,0,7,1,12]],[[5231649],[9246782]],[[5231745],[9246926],[0,0,2,8,3,12]],[[2081349],[2573196],[12931888],[12932032]],[[2082885],[2575500],[12934192],[12934336],[0,0,4,9,5,12]],[[9431109],[9381957],[1864818],[1864914],[2585474],[2587778]]]]
  | _ => []

private theorem checked : ∀ b < 9, 4 ≤ b → ∀ n < (forests true b).length,
    covered b ((forests true b).getD n []) ((book b).getD n []) := by
  decide +kernel

variable {V : Type} [DecidableEq V] {G F : Frame V} {W : Table} {g : ℕ → V}
    {i j k r mode : ℕ} {S A B : Finset V} {f : ℕ → V}

/-- Transfer a single word to the bad part via the inverse of its model. -/
private theorem realize (m : F.Models W g) (hw : WellFormed W)
    (ij : i < j) (hj : j < W.length) {c : ℕ → Hue}
    (hc : legal W i j c) (hm : Hues mode {c i,c j}) :
    ∃ d, Both F (g i) (g j) d 0 0 ∧ Hues mode {d (g i),d (g j)} := by
  classical
  have hi := lt_trans ij hj
  have ne : g i ≠ g j := fun e => ij.ne (m.inj (mem_range.mpr hi) (mem_range.mpr hj) e)
  let d := c ∘ Function.invFunOn g (↑(range W.length) : Set ℕ)
  have at_g (u : ℕ) (hu : u < W.length) : d (g u) = c u :=
    congrArg c (m.inj.leftInvOn_invFunOn (mem_range.mpr hu))
  have row (u : ℕ) (hu : u < W.length) :
      (F.nb (g u)).image d = (typed W u).image c := by
    rw [m.nb u hu,image_image]
    exact image_congr fun v hv => at_g v (mem_range.mp (hw u hu hv))
  have front (u : ℕ) (hu : u < W.length) (e : u = i ∨ u = j) :
      F.Front d (g u) 0 := by
    rw [Frame.Front,at_g u hu,row u hu,m.nb u hu,m.copy.card hu hw]
    simpa only [ite_eq_left e] using (hc u hu).2
  refine ⟨d,⟨?_,?_,?_⟩,by rwa [at_g i hi,at_g j hj]⟩
  · intro x y hy eq
    have hx := F.src hy
    rw [m.verts] at hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    replace hu := mem_range.mp hu
    apply (hc u hu).1
    rw [← at_g u hu,← row u hu,eq]
    exact mem_image_of_mem d hy
  · intro x hx ni nj
    rw [m.verts] at hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    replace hu := mem_range.mp hu
    have out : ¬ (u = i ∨ u = j) :=
      fun h => h.elim (fun e => ni (congrArg g e)) (fun e => nj (congrArg g e))
    rw [Frame.Local,at_g u hu,row u hu,m.nb u hu,m.copy.card hu hw]
    simpa only [ite_eq_right out] using (hc u hu).2
  rw [ite_eq_right ne]
  exact ⟨front i hi (.inl rfl),front j hj (.inr rfl)⟩

/-- The auxiliary table only uses the two genuine edges into the part
and the part itself. No inducedness at the new vertex is required. -/
private theorem attach (m : (G.restrict A).Models W g) (hw : WellFormed W)
    (ij : i < j) (hj : j < W.length) {y : V} (hy : y ∉ A)
    (eq : G.nb y ∩ A = {g i,g j}) : ∃ v, G.Copy (attached W i j) v := by
  have ei : y ∈ G.nb (g i) := G.symm (mem_inter.mp
    (show g i ∈ G.nb y ∩ A by rw [eq]; exact mem_insert_self _ _)).1
  have ej : y ∈ G.nb (g j) := G.symm (mem_inter.mp
    (show g j ∈ G.nb y ∩ A by rw [eq]; exact mem_insert_of_mem (mem_singleton_self _))).1
  have point : G.Copy [[]] (fun _ => y) := by
    constructor
    · intro x hx
      obtain ⟨_,_,rfl⟩ := mem_image.mp hx
      exact G.sub ei
    · intro a ha b hb _
      have ha' : a < 1 := mem_range.mp ha
      have hb' : b < 1 := mem_range.mp hb
      omega
    intro a ha
    have ha' : a < 1 := ha
    have e : a = 0 := by omega
    subst a
    simp [typed]
  refine ⟨_,copy_joinRows hw m.copy.lift_restrict point ?_ ?_⟩
  · intro a ha _ _ e
    exact hy (e ▸ m.on_shore ha)
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl
  · exact ⟨lt_trans ij hj,ei⟩
  exact ⟨hj,ej⟩

private theorem combine (s : Sides G k S f A B) (hr : f r ∈ S)
    (good : Good G B) (off : take G f B r = 0) (en : 2 ≤ mode)
    {x y : V} (ne : x ≠ y) (eq : G.nb (f r) ∩ A = {x,y})
    (h : ∃ c, Both (G.restrict A) x y c 0 0 ∧ Hues mode {c x,c y}) :
    ∃ c, Choice G S f r mode c := by
  obtain ⟨c,hc,hue⟩ := h
  obtain ⟨d,hd⟩ := good
  have he : G.nb (f r) ∩ B = ∅ := card_eq_zero.mp off
  refine ⟨_,s.choice (c := c) (d := d) ?_ ?_ ?_⟩
  · intro t ht
    rw [parent,ite_eq_right (Nat.not_lt.mpr en)] at ht
    subst t
    exact s.left.of_both s.stage.cubic hr ne eq hc
  · exact fun _ _ => s.right.of_marked s.stage.cubic hr he hd
  rwa [eq,he,image_insert,image_singleton,image_empty,union_empty]

/-- Orient the two indices in increasing order so that each unordered
pair needs just one entry. -/
private theorem indices (m : (G.restrict A).Models W g) (hw : WellFormed W)
    {y : V} (hy : y ∉ A) (two : (G.nb y ∩ A).card = 2) :
    ∃ i j, i < j ∧ j < W.length ∧ (typed W i).card ≠ 3 ∧ (typed W j).card ≠ 3 ∧
      G.nb y ∩ A = {g i,g j} := by
  obtain ⟨u,v,ne,eq⟩ := card_eq_two.mp two
  have hu : u ∈ G.nb y ∩ A := by rw [eq]; exact mem_insert_self _ _
  have hv : v ∈ G.nb y ∩ A := by rw [eq]; exact mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨ei,ui⟩ := mem_inter.mp hu
  obtain ⟨ej,vj⟩ := mem_inter.mp hv
  obtain ⟨i,hi,rfl,di⟩ := m.exit_index hw ui (G.symm ei) hy
  obtain ⟨j,hj,rfl,dj⟩ := m.exit_index hw vj (G.symm ej) hy
  rcases lt_or_gt_of_ne (show i ≠ j from fun e => ne (congrArg g e)) with ij|ji
  · exact ⟨i,j,ij,hj,di,dj,eq⟩
  exact ⟨j,i,ji,hi,dj,di,eq.trans (pair_comm _ _)⟩

end LeafProof

open LeafProof
variable {V : Type} [DecidableEq V] {G : Frame V} {S A B : Finset V}
    {f : ℕ → V} {k r : ℕ}

/-- A leaf using two edges of the bad side admits T, or admits H
outside the regime where T is forced. -/
theorem Sides.leaf_choice (s : Sides G k S f A B) (hk : k < 79)
    (hr : r ∈ pins (sheet k).rows) (deg : (typed (sheet k).rows r).card = 1)
    (good : Good G B) (two : take G f A r = 2) (off : take G f B r = 0) :
    (∃ c, Choice G S f r 2 c) ∨ (¬forceT k (G.cross A) ∧ ∃ c, Choice G S f r 3 c) := by
  have hy := s.chart.on_shore (pin_lt hr)
  have out : f r ∉ A := fun e => (mem_sdiff.mp (s.left.sub e)).2 hy
  have hs : A ⊂ G.verts := ⟨s.left.sub.trans sdiff_subset,fun h => out (h (s.sub hy))⟩
  have hu := (s.cap hk).1
  have holes : (G.restrict A).holes = G.cross A := by
    rw [G.holes_restrict hs.1,s.stage.cubic.boundary hs.1]
  obtain ⟨W,mem,g,m⟩ := s.stage.toHigh.forests (no4 := true) hs s.badA.1 s.badA.2
    (by simp only [ite_true]; omega) (fun _ => s.stage.four_free)
  rw [holes] at mem
  have hw := forest_wf (by omega) mem
  have capacity := s.left.take_add_degree s.toRegion (pin_lt hr)
  rw [deg] at capacity
  obtain ⟨i,j,ij,hj,di,dj,eq⟩ := indices m hw out
    (Nat.le_antisymm (Nat.le_of_succ_le_succ capacity) two.ge)
  have ne : g i ≠ g j := fun e =>
    ij.ne (m.inj (mem_range.mpr (lt_trans ij hj)) (mem_range.mpr hj) e)
  obtain ⟨v,copy⟩ := LeafProof.attach m hw ij hj out eq
  have conflict {n : ℕ} {w : List ℕ} (le : n ≤ k)
      (h : reject (attached W i j) n w = true) : False :=
    reject_sound s.stage (fun u h => s.prior u (lt_of_lt_of_le h le)) h v copy
  obtain ⟨n,hn,entry⟩ := List.getElem_of_mem mem
  have hc := checked (G.cross A) (by omega) s.sizeA n hn
  rw [List.getD_eq_getElem _ _ hn,entry] at hc
  rcases hc j hj dj i ij di with ⟨c,h⟩|no|⟨big,no,c,h⟩
  · exact .inl (combine s hy good off (by decide) ne eq (realize m hw ij hj c h))
  · exact (conflict (Nat.zero_le _) no).elim
  refine .inr ⟨?_,combine s hy good off (by decide) ne eq (realize m hw ij hj c h)⟩
  rintro (small|⟨late,_⟩)
  · omega
  exact conflict late no

end Chroma.Divide
end

/- TwigFork -/
section
/-! Rooted decomposition of the bad component. Each bridge is oriented
away from its parent block. The parent itself can be the terminal 13. -/

namespace Chroma.Bare.Root
open Finset OS

variable {V : Type} [DecidableEq V] {G W : Frame V} {S B T L D E : Finset V}
  {c y f v z : ℕ → V} {a x prev r s u w : V} {q : ℕ}

/-- Distinct bridges out of one block cut off disjoint shores. This
also applies when one of them points back towards the original root. -/
private theorem apart_shores (hl : W.Linked 1) (d : W.Bridge D r u) (e : W.Bridge E s w)
    (hu : u ∉ E) (hw : w ∉ D) (ne : u ≠ w ∨ r ≠ s) : Disjoint D E := by
  apply disjoint_left.mpr
  intro b hb hb'
  have sub : D ⊆ E := by
    by_contra h
    have hs : D ∩ E ⊂ (W.restrict D).verts := by
      rw [W.restrict_verts d.sub]
      exact ⟨inter_subset_left,fun f => h (f.trans inter_subset_right)⟩
    obtain ⟨i,hi,j,hj,hn⟩ := (d.left_linked hl).exists_exit hs ⟨b,mem_inter.mpr ⟨hb,hb'⟩⟩
    obtain ⟨_,edge,inD⟩ := W.restrict_mem.mp hj
    have out : j ∉ E := fun h => hn (mem_inter.mpr ⟨inD,h⟩)
    exact hw ((e.only (mem_inter.mp hi).2 out edge).2 ▸ inD)
  obtain ⟨eq,eq'⟩ := e.only (sub d.src) hu d.edge
  exact ne.elim (fun n => n eq') (fun n => n eq)

private theorem Piece.inside (body : Piece G B f a T x prev)
    (block : (G.restrict B).Block L) (root : x ∈ L) : L ⊆ T := by
  rcases body.form with ⟨eq,_,_⟩ | ⟨br,_⟩
  · rw [eq]
    exact block.2.1.trans inter_subset_right
  exact br.block_subset block root body.mem

/-- Every unused incidence leads either to the board or to a proper
subpiece. The second case needs the far shore of the bridge in B. -/
private theorem Piece.sprout (p : Fault G c y S f B) (body : Piece G B f a T x prev)
    (block : (G.restrict B).Block L) (root : x ∈ L) (site : u ∈ L)
    (edge : r ∈ G.nb u) (out : r ∉ L) (ne : u ≠ x ∨ r ≠ prev) :
    ∃ U, Child G B f a u U r ∧ U ⊂ T ∧ Disjoint U L ∧
      (U = ∅ ∨ (G.restrict B).Bridge U r u) := by
  have ub : u ∈ B := (mem_inter.mp (block.2.1 site)).2
  by_cases rb : r ∈ B
  · obtain ⟨A,d⟩ := p.linked.bridge_of_exit block site (G.restrict_mem.mpr ⟨ub,edge,rb⟩) out
    let U := (G.restrict B).verts \ A
    have br : (G.restrict B).Bridge U r u := d.swap
    have reach := d.block_subset block site d.src
    have dis : Disjoint U L := disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (reach k)
    have sub : U ⊆ B := br.sub.trans inter_subset_right
    have nested : U ⊆ T ∧ a ∉ U := by
      rcases body.form with ⟨eq,xa,_⟩ | ⟨parent,away⟩
      · exact ⟨by rwa [eq],disjoint_right.mp dis (xa ▸ root)⟩
      have hu : u ∉ (G.restrict B).verts \ T := fun h =>
        (mem_sdiff.mp h).2 (body.inside block root site)
      have sep := apart_shores p.linked br parent.swap hu (disjoint_right.mp dis root) ne
      have below : U ⊆ T := by
        intro b hb
        by_contra hn
        exact disjoint_left.mp sep hb (mem_sdiff.mpr ⟨br.sub hb,hn⟩)
      exact ⟨below,fun h => away (below h)⟩
    have miss := disjoint_right.mp dis site
    exact ⟨U,.inr ⟨sub,br.src,miss,G.symm edge,.inr ⟨br,nested.2⟩⟩,
      ⟨nested.1,fun h => miss (h (body.inside block root site))⟩,dis,.inr br⟩
  obtain ⟨j,hj,eq⟩ := p.port ub (mem_inter.mpr ⟨edge,p.exit _ ub _ edge rb⟩)
  exact ⟨∅,.inl ⟨rfl,j,hj,eq.symm⟩,⟨empty_subset _,fun h => notMem_empty _ (h body.mem)⟩,
    disjoint_empty_left _,.inl rfl⟩

/-- Once the outward incidences have been ordered, all the subpieces
can be chosen together. In the singleton case their sources coincide
and the two targets distinguish them. -/
private theorem Piece.fork_of_sites (p : Fault G c y S f B) (body : Piece G B f a T x prev)
    (size : 1 ≤ q) (odd : q % 2 = 1) (small : q ≤ 15)
    (block : (G.restrict B).Block ((range q).image v)) (center : v 0 = x)
    (cycle : q = 1 ∨ (G.restrict B).Circuit q v)
    (slot : ∀ i < degree q, z i ∈ G.nb (v (rootAt q i)) ∧ z i ∉ (range q).image v)
    (distinct : q = 1 → z 0 ≠ z 1) (before : q = 1 → z 0 ≠ prev ∧ z 1 ≠ prev)
    (twins : (∀ i < degree q, z i ≠ f 14) ∨
      (9 ≤ q ∧ ∃ i, i+1 < degree q ∧ ∀ j < degree q, z j = f 14 ↔ j = i ∨ j = i+1)) :
    ∃ U, Fork G B f a T x prev q v z U := by
  have root : x ∈ (range q).image v := center ▸ mem_image_of_mem v (mem_range.mpr size)
  have pos (i : ℕ) (hi : i < degree q) : rootAt q i < q := by
    unfold degree at hi
    unfold rootAt
    split_ifs at * <;> omega
  have site (i : ℕ) (hi : i < degree q) :=
    mem_image_of_mem v (mem_range.mpr (pos i hi))
  have unused (i : ℕ) (hi : i < degree q) : v (rootAt q i) ≠ x ∨ z i ≠ prev := by
    rcases cycle with one | ring
    · have h := before one
      rw [one] at hi
      change i < 2 at hi
      exact .inr (by rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
                     · exact h.1
                     exact h.2)
    left
    intro e
    have he := ring.inj (mem_range.mpr (pos i hi)) (mem_range.mpr size) (e.trans center.symm)
    have := ring.size
    unfold rootAt at he
    split at he <;> omega
  have diff (i : ℕ) (hi : i < degree q) (j : ℕ) (hj : j < degree q) (ne : i ≠ j) :
      v (rootAt q i) ≠ v (rootAt q j) ∨ z i ≠ z j := by
    rcases cycle with one | ring
    · have h := distinct one
      rw [one] at hi hj
      change i < 2 at hi
      change j < 2 at hj
      right
      rcases (show (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h
      exact h.symm
    left
    intro e
    have he := ring.inj (mem_range.mpr (pos i hi)) (mem_range.mpr (pos j hj)) e
    have := ring.size
    unfold rootAt at he
    split_ifs at he <;> omega
  choose! U limbs using fun i (hi : i < degree q) =>
    body.sprout p block root (site i hi) (slot i hi).1 (slot i hi).2 (unused i hi)
  refine ⟨U,size,odd,small,block,center,body.inside block root,cycle,fun i hi => (slot i hi).1,
    fun i hi => (slot i hi).2,distinct,before,fun i hi => (limbs i hi).1,
    fun i hi => (limbs i hi).2.1,fun i hi => (limbs i hi).2.2.1,?_,twins⟩
  intro i hi j hj ne
  rcases (limbs i hi).2.2.2 with e | d
  · rw [e]
    exact disjoint_empty_left _
  rcases (limbs j hj).2.2.2 with e | b
  · rw [e]
    exact disjoint_empty_right _
  exact apart_shores p.linked d b (disjoint_right.mp (limbs j hj).2.2.1 (site i hi))
    (disjoint_right.mp (limbs i hi).2.2.1 (site j hj)) (diff i hi j hj ne)

private theorem Piece.single (p : Fault G c y S f B) (tri : G.HasTri (f 14))
    (body : Piece G B f a T x prev) (block : (G.restrict B).Block {x}) :
    ∃ q v z U, Fork G B f a T x prev q v z U := by
  have many : 1 < ((G.nb x).erase prev).card := by
    rw [card_erase_of_mem body.edge,p.final.cubic _ (G.src body.edge)]
    decide
  obtain ⟨u,r,hu,hr,ne⟩ := one_lt_card_iff.mp many
  obtain ⟨uNe,ue⟩ := mem_erase.mp hu
  obtain ⟨rNe,re⟩ := mem_erase.mp hr
  let z := fun i : ℕ => if i = 0 then u else r
  have adj (i : ℕ) : z i ∈ G.nb x := by unfold z; split <;> assumption
  have img : (range 1).image (fun _ => x) = {x} := by simp
  refine ⟨1,fun _ => x,z,body.fork_of_sites p le_rfl rfl (by decide) (by rwa [img]) rfl
    (.inl rfl) ?_ (fun _ => ne) (fun _ => ⟨uNe,rNe⟩) (.inl ?_)⟩
  · intro i _
    exact ⟨adj i,by rw [img,mem_singleton]; exact (G.ne (adj i)).symm⟩
  intro i _ eq
  exact p.no_b_singleton tri block (eq ▸ adj i)

/-- Read the odd ring starting at the parent edge, reversing the
ordering from last_circuit. The hole count is its length. -/
private theorem number_ring (ring : W.OddRing) (hx : x ∈ W.verts) :
    ∃ q v, W.Circuit q v ∧ q % 2 = 1 ∧ v 0 = x ∧ (range q).image v = W.verts ∧
      W.holes = q := by
  obtain ⟨l,c,all,odd⟩ := ring
  obtain ⟨t,ct,eq,len⟩ := c.reroot (List.mem_toFinset.mp (all.symm ▸ hx))
  rw [List.length_cons] at len
  obtain ⟨g,cg,img,last⟩ := ct.last_circuit
  let q := t.length + 1
  let v := fun i => g (t.length - i)
  have bound (i : ℕ) : t.length - i < q := Nat.lt_succ_of_le (Nat.sub_le _ _)
  have cv : W.Circuit q v := by
    refine ⟨cg.size,?_,?_⟩
    · intro i hi j hj e
      have h := cg.inj (mem_range.mpr (bound i)) (mem_range.mpr (bound j)) e
      have hi' : i < t.length+1 := mem_range.mp hi
      have hj' : j < t.length+1 := mem_range.mp hj
      omega
    intro i hi
    have h := W.symm (cg.edge _ (bound (roll q i)))
    have e : roll (t.length+1) (t.length - roll q i) = t.length - i := by
      unfold roll q
      split_ifs <;> omega
    rw [e] at h
    exact h
  have eq' : (range q).image v = (range q).image g := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      exact mem_image_of_mem g (mem_range.mpr (bound i))
    rw [card_image_of_injOn cg.inj,card_image_of_injOn cv.inj]
  exact ⟨q,v,cv,by unfold q; rw [len]; exact Nat.odd_iff.mp odd,last,
    eq'.trans (img.symm.trans (eq.trans all)),(c.holes_len all).trans len.symm⟩

/-- The incidence reserved for the parent cannot serve terminal 14.
At the initial vertex the two different board labels would leave
only one neighbour in B, whereas a paired contact needs two. -/
private theorem Piece.no_first (p : Fault G c y S f B) (tri : G.HasTri (f 14))
    (ha : a ∈ B) (atA : f 13 ∈ G.nb a) (body : Piece G B f a T x prev) :
    f 14 ∉ G.nb x := by
  rcases body.form with ⟨_,rfl,_⟩ | ⟨d,_⟩
  · intro e
    obtain ⟨_,_,_,_,_,_,_,_,_,dx,_⟩ := p.paired tri ha e
    have count := card_sdiff_add_card_inter (G.nb x) B
    rw [← G.restrict_nb ha,dx,p.final.cubic _ (p.strict.1 ha)] at count
    have off (i : ℕ) (hi : i < board.length) : f i ∉ B :=
      fun h => (mem_sdiff.mp (p.off h)).2 (p.model.on_shore hi)
    have h13 : 13 < board.length := by decide
    have h14 : 14 < board.length := by decide
    have eq := card_le_one_iff.mp (show (G.nb x \ B).card ≤ 1 by omega)
      (mem_sdiff.mpr ⟨atA,off 13 h13⟩) (mem_sdiff.mpr ⟨e,off 14 h14⟩)
    exact (by decide : (13 : ℕ) ≠ 14) (p.model.inj (mem_range.mpr h13) (mem_range.mpr h14) eq)
  exact p.no_b_bridge tri d

/-- The two contacts can be read as an ordinary consecutive pair.
The edge through position zero never occurs, even in the first block. -/
private theorem ring_marks (p : Fault G c y S f B) (tri : G.HasTri (f 14))
    (block : (G.restrict B).Block L) (ring : ((G.restrict B).restrict L).OddRing)
    (circ : (G.restrict B).Circuit q v) (img : (range q).image v = L)
    (no : f 14 ∉ G.nb (v 0)) :
    (∀ j < q, f 14 ∉ G.nb (v j)) ∨
      (9 ≤ q ∧ ∃ i, 0 < i ∧ i+1 < q ∧ ∀ j < q, f 14 ∈ G.nb (v j) ↔ j = i ∨ j = i+1) := by
  have mem (j : ℕ) (hj : j < q) : v j ∈ L := img ▸ mem_image_of_mem v (mem_range.mpr hj)
  rcases p.b_on_block tri block with miss | ⟨big,b,hb,d,hd,e,_,hit⟩
  · exact .inl (fun j hj => miss _ (mem j hj))
  rw [← img,card_image_of_injOn circ.inj,card_range] at big
  have deg (u : V) (hu : u ∈ L) := ring.degree (mem_inter.mpr ⟨block.2.1 hu,hu⟩)
  obtain ⟨i,hi,edge⟩ := circ.edge_cases mem deg (img.symm ▸ hb)
    ((G.restrict B).restrict_mem.mpr ⟨hb,e,hd⟩)
  have pair (t : V) : (t = b ∨ t = d) ↔ (t = v i ∨ t = v (roll q i)) := by
    rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Iff.rfl
    exact or_comm
  have pos (j : ℕ) (hj : j < q) : f 14 ∈ G.nb (v j) ↔ j = i ∨ j = roll q i := by
    rw [hit _ (mem_inter.mp (block.2.1 (mem j hj))).2,pair]
    exact or_congr
      ⟨fun h => circ.inj (mem_range.mpr hj) (mem_range.mpr hi) h,congrArg v⟩
      ⟨fun h => circ.inj (mem_range.mpr hj) (mem_range.mpr (roll_lt circ.pos i)) h,congrArg v⟩
  have avoid : ¬ (0 = i ∨ 0 = roll q i) := fun h => no ((pos 0 circ.pos).mpr h)
  have step : i+1 < q := by
    by_contra hn
    exact avoid (.inr (by rw [roll,ite_eq_right hn]))
  rw [show roll q i = i+1 from ite_eq_left step] at pos
  exact .inr ⟨big,i,Nat.pos_of_ne_zero (fun h => avoid (.inl h.symm)),step,pos⟩

private theorem ring_slot (p : Fault G c y S f B)
    (block : (G.restrict B).Block L) (ring : ((G.restrict B).restrict L).OddRing)
    (hu : u ∈ L) : ∃ r, r ∈ G.nb u ∧ r ∉ L ∧ (r = f 14 ↔ f 14 ∈ G.nb u) := by
  have sub : L ⊆ B := block.2.1.trans inter_subset_right
  have d := ring.degree (mem_inter.mpr ⟨block.2.1 hu,hu⟩)
  rw [G.restrict_restrict sub,G.restrict_nb hu] at d
  have count := card_sdiff_add_card_inter (G.nb u) L
  rw [d,p.final.cubic _ (p.strict.1 (sub hu))] at count
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (G.nb u \ L).card by omega)
  obtain ⟨e,out⟩ := mem_sdiff.mp hr
  have fOut : f 14 ∉ L := fun h => (mem_sdiff.mp (p.off (sub h))).2
    (p.model.on_shore (by decide : 14 < board.length))
  exact ⟨r,e,out,fun eq => eq ▸ e,fun b =>
    card_le_one_iff.mp (by omega) hr (mem_sdiff.mpr ⟨b,fOut⟩)⟩

private theorem Piece.ring (p : Fault G c y S f B) (tri : G.HasTri (f 14))
    (ha : a ∈ B) (atA : f 13 ∈ G.nb a) (body : Piece G B f a T x prev)
    (block : (G.restrict B).Block L) (hx : x ∈ L)
    (ring : ((G.restrict B).restrict L).OddRing) :
    ∃ q v z U, Fork G B f a T x prev q v z U := by
  obtain ⟨q,v,cyc,odd,root,img,num⟩ := number_ring ring (mem_inter.mpr ⟨block.2.1 hx,hx⟩)
  rw [(G.restrict B).restrict_verts block.2.1] at img
  rw [(G.restrict B).holes_restrict block.2.1] at num
  have small : q ≤ 15 := by
    have := p.shade.p3.block_boundary_le p.linked block
    have := card_pos.mpr (show (G.restrict B).blocks.Nonempty from ⟨_,Frame.mem_blocks.mpr block⟩)
    have := p.holes_le
    omega
  have circ : (G.restrict B).Circuit q v :=
    ⟨cyc.size,cyc.inj,fun i hi => (G.restrict B).restrict_sub _ _ (cyc.edge i hi)⟩
  have n := cyc.size
  have ne : q ≠ 1 := by omega
  have mem (i : ℕ) (hi : i < q-1) : v (i+1) ∈ L :=
    img ▸ mem_image_of_mem v (mem_range.mpr (by omega))
  let _ : Nonempty V := ⟨x⟩
  choose! z h using fun i (hi : i < q-1) => ring_slot p block ring (mem i hi)
  refine ⟨q,v,z,body.fork_of_sites p (by omega) odd small (by rwa [img]) root (.inr circ)
    ?_ (fun e => (ne e).elim) (fun e => (ne e).elim) ?_⟩
  · simp only [degree,rootAt,ite_eq_right ne,img]
    exact fun i hi => ⟨(h i hi).1,(h i hi).2.1⟩
  rw [degree,ite_eq_right ne]
  have avoid : f 14 ∉ G.nb (v 0) := by rw [root]; exact body.no_first p tri ha atA
  rcases ring_marks p tri block ring circ img avoid with miss | ⟨big,i,lo,hi,hit⟩
  · exact .inl (fun j hj eq => miss (j+1) (by omega) ((h j hj).2.2.mp eq))
  refine .inr ⟨big,i-1,by omega,fun j hj => ?_⟩
  rw [(h j hj).2.2,hit _ (by omega)]
  omega

/-- Each rooted piece splits at its initial block, with pairwise
disjoint proper subpieces at all the unused incidences. -/
theorem Piece.fork (p : Fault G c y S f B) (tri : G.HasTri (f 14))
    (ha : a ∈ B) (atA : f 13 ∈ G.nb a) (body : Piece G B f a T x prev) :
    ∃ q v z U, Fork G B f a T x prev q v z U := by
  have hx : x ∈ (G.restrict B).verts := mem_inter.mpr ⟨G.src body.edge,body.sub body.mem⟩
  obtain ⟨L,⟨block,root⟩,_⟩ := (G.restrict B).unique_block hx
  rcases p.plain_blocks tri block with one | ring
  · have eq := eq_of_subset_of_card_le (singleton_subset_iff.mpr root)
      (by rw [one,card_singleton])
    exact body.single p tri (eq.symm ▸ block)
  exact body.ring p tri ha atA block root ring

end Chroma.Bare.Root
end

/- DivideRootPaint -/
section
namespace Chroma.Divide
open Finset Oct

variable {V : Type} {W : Frame V} {x y z : V} {c : V → Hue}

/-- The condition on one component at a pin having one neighbour on that side. -/
def RootPaint (W : Frame V) (x : V) (m : ℕ) (s : Hue) (c : V → Hue) : Prop :=
  c x = s ∧ ∀ t : Hue, parent m t → W.Rooted c x t

namespace RootPaint

private theorem second : ∀ i j : Hue, i ≠ topHue → j ≠ topHue →
    ({0,i,j} : Finset Hue).card = 2 →
    ({1,i,j} : Finset Hue).card = 2 ∨ ({2,i,j} : Finset Hue).card = 2 := by decide

private theorem other (hc : c x = topHue) (hr : W.Rooted c x 0) :
    W.Rooted c x 1 ∨ W.Rooted c x 2 := by
  classical
  have hd := (show W.TopRoot x from ⟨c,0,by decide,hc,hr⟩).degree
  obtain ⟨i,j,_,eq⟩ := card_eq_two.mp hd
  have fin (v : V) (hv : v ∈ W.nb x) : c v ≠ topHue :=
    fun e => hr.1 hv (hc.trans e.symm)
  have zero := hr.2.1.2
  rw [ite_eq_left hd,eq,image_insert,image_singleton] at zero
  have alt := second (c i) (c j) (fin i (by rw [eq]; simp)) (fin j (by rw [eq]; simp)) zero
  apply alt.imp
  · intro h
    exact ⟨hr.1,⟨by rw [hc]; decide,by rw [ite_eq_left hd,eq,image_insert,image_singleton]; exact h⟩,
      hr.2.2⟩
  · intro h
    exact ⟨hr.1,⟨by rw [hc]; decide,by rw [ite_eq_left hd,eq,image_insert,image_singleton]; exact h⟩,
      hr.2.2⟩

/-- Convert the actual and the second permitted parent colour to 1 and 2. -/
private theorem normal (hc : c x = topHue) (hr : W.Rooted c x 0) :
    ∃ d, RootPaint W x 0 topHue d ∧ ∀ z, c z = 0 → d z = 1 := by
  have good (t : Hue) (ht : W.Rooted c x t) (E : Equiv.Perm Hue)
      (fix : E topHue = topHue) (first : E 0 = 1) (last : E t = 2) :
      RootPaint W x 0 topHue (E ∘ c) ∧ ∀ z, c z = 0 → (E ∘ c) z = 1 := by
    refine ⟨⟨(congrArg E hc).trans fix,?_⟩,fun z hz => (congrArg E hz).trans first⟩
    intro t ht'
    change t = 1 ∨ t = 2 at ht'
    rcases ht' with rfl | rfl
    · exact first ▸ hr.permute E fix
    · exact last ▸ ht.permute E fix
  rcases other hc hr with h | h
  · exact ⟨_,good 1 h (slidePerm 1 (by decide)) (slide_top _ _) rfl rfl⟩
  · exact ⟨_,good 2 h (Equiv.swap 0 1) (by decide) (by decide) (by decide)⟩

theorem y_start (h : W.TopRoot x) : ∃ c, RootPaint W x 0 topHue c := by
  obtain ⟨c,hr,hc⟩ := h.retarget (by decide : (0 : Hue) ≠ topHue)
  obtain ⟨d,hd,_⟩ := normal hc hr
  exact ⟨d,hd⟩

theorem y_single (tu : Tunable W x) (hz : z ∈ W.verts) (ne : z ≠ x)
    (hd : (W.nb z).card ≤ 2) {v : Hue} (hv : v = 1 ∨ v = 2) :
    ∃ c, RootPaint W x 0 topHue c ∧ c z = v := by
  obtain ⟨c,hr,hc,he⟩ := tu.2 0 (by decide) z hz ne hd 0 (by decide)
  obtain ⟨d,ha,hz'⟩ := normal hc hr
  have hd1 := hz' z he
  rcases hv with rfl | rfl
  · exact ⟨d,ha,hd1⟩
  let E := Equiv.swap (1 : Hue) 2
  have fix : E topHue = topHue := by decide
  refine ⟨E ∘ d,⟨(congrArg E ha.1).trans fix,?_⟩,(congrArg E hd1).trans (by decide)⟩
  intro t ht
  change t = 1 ∨ t = 2 at ht
  rcases ht with rfl | rfl
  · exact (show E 2 = 1 by decide) ▸ (ha.2 2 (Or.inr rfl)).permute E fix
  · exact (show E 1 = 2 by decide) ▸ (ha.2 1 (Or.inl rfl)).permute E fix

theorem h_start (h : W.TopRoot x) : ∃ c, RootPaint W x 3 topHue c := by
  obtain ⟨c,hr,hc⟩ := h.retarget (by decide : (0 : Hue) ≠ topHue)
  exact ⟨c,hc,fun _ ht => (show _ = (0 : Hue) from ht).symm ▸ hr⟩

theorem h_single (tu : Tunable W x) (hz : z ∈ W.verts) (ne : z ≠ x)
    (hd : (W.nb z).card ≤ 2) (v : Hue) (hv : v ≠ topHue) :
    ∃ c, RootPaint W x 3 topHue c ∧ c z = v := by
  obtain ⟨c,hr,hc,he⟩ := tu.2 0 (by decide) z hz ne hd v hv
  exact ⟨c,⟨hc,fun _ ht => (show _ = (0 : Hue) from ht).symm ▸ hr⟩,he⟩

private theorem shift (hc : c x = topHue) (hr : W.Rooted c x 0) :
    ∃ t : ℕ, t ≠ 0 ∧ t < 3 ∧ RootPaint W x 3 topHue (slideHue t ∘ c) := by
  have aux (a : Hue) (h : W.Rooted c x a) (t : ℕ) (ht : t < 3)
      (e : slidePerm t ht a = 0) : RootPaint W x 3 topHue (slideHue t ∘ c) := by
    have he : W.Rooted (slidePerm t ht ∘ c) x 0 := e ▸ h.permute _ (slide_top t ht)
    exact ⟨(congrArg (slidePerm t ht) hc).trans (slide_top t ht),
      fun _ hu => (show _ = (0 : Hue) from hu).symm ▸ he⟩
  rcases other hc hr with h | h
  · exact ⟨2,by decide,by decide,aux 1 h 2 (by decide) rfl⟩
  · exact ⟨1,by decide,by decide,aux 2 h 1 (by decide) rfl⟩

theorem h_pair (h : W.TopRoot x) (hz : z ∈ W.verts) (hy : y ∈ W.verts)
    (nz : z ≠ x) (ny : y ≠ x) (dz : (W.nb z).card ≤ 2) (dy : (W.nb y).card ≤ 2)
    (a : ℕ) : ∃ c, RootPaint W x 3 topHue c ∧ ((c z).val + (c y).val) % 3 ≠ a := by
  obtain ⟨c,hc⟩ := h_start h
  by_cases e : ((c z).val + (c y).val) % 3 = a
  · have hr := hc.2 0 rfl
    have zf := ((hr.2.2 _ hz nz).front_top dz).1
    have yf := ((hr.2.2 _ hy ny).front_top dy).1
    obtain ⟨t,hn,ht,he⟩ := shift hc.1 hr
    refine ⟨_,he,?_⟩
    simp only [Function.comp_apply,slideHue,ite_eq_right zf,ite_eq_right yf]
    omega
  exact ⟨c,hc,e⟩

end RootPaint
end Chroma.Divide
end

/- DivideFocus -/
section
namespace Chroma.Divide
open Finset Oct Oct.Coarse Oct.Fiber
variable {V : Type} [DecidableEq V]

/-- Focus on the unique neighbour x of the designated pin on the left. -/
structure Focus (G : Frame V) (k : ℕ) (S : Finset V) (f : ℕ → V)
    (A B : Finset V) (r : ℕ) (x : V) : Prop extends Sides G k S f A B where
  small : k < 79
  pin : r ∈ pins (sheet k).rows
  root : G.nb (f r) ∩ A = {x}

/-- We keep the hue on the distinguished left contact fixed. -/
def Trial (G : Frame V) (S : Finset V) (R : Table) (f : ℕ → V)
    (r : ℕ) (x : V) (m : ℕ) (a : Hue) (z : ℕ) : Prop :=
  ∃ c, Choice G S f r m c ∧ c x = a ∧ tones G S R r f c = z

variable {G : Frame V} {k r i j m M : ℕ} {R : Table} {S A B : Finset V}
    {f : ℕ → V} {x y z : V} {a : Hue} {c d : V → Hue}

theorem Trial.within (h : Within (slots R r).length M (Fail G S R f r m)) :
    Within (slots R r).length M (Trial G S R f r x m a) := by
  rintro z ⟨c,hc,_,e⟩
  exact h z ⟨c,hc,e⟩

theorem Part.contact (p : Part G S A) (hy : y ∈ S) (hz : z ∈ G.nb y ∩ A) :
    z ∈ (G.restrict A).verts ∧ ((G.restrict A).nb z).card ≤ 2 := by
  obtain ⟨he,ha⟩ := mem_inter.mp hz
  refine ⟨mem_inter.mpr ⟨G.sub he,ha⟩,?_⟩
  have h₁ : y ∈ G.nb z \ A := mem_sdiff.mpr
    ⟨G.symm he,fun h => (mem_sdiff.mp (p.sub h)).2 hy⟩
  have := card_pos.mpr (show (G.nb z \ A).Nonempty from ⟨_,h₁⟩)
  rw [G.restrict_nb ha]
  have := card_sdiff_add_card_inter (G.nb z) A
  have := G.bound z
  omega

namespace Focus

theorem root_on (p : Focus G k S f A B r x) : f r ∈ S := p.chart.on_shore (pin_lt p.pin)

theorem root_mem (p : Focus G k S f A B r x) : x ∈ G.nb (f r) ∩ A := by
  rw [p.root]
  exact mem_singleton_self _

theorem root_oriented (p : Focus G k S f A B r x) :
    x ∈ (G.restrict A).verts ∧ ((G.restrict A).nb x).card ≤ 2 :=
  p.left.contact p.root_on p.root_mem

private theorem slot_lt {R : Table} (hi : i < (slots R r).length) :
    (slots R r).getD i 0 < R.length := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hi)).1

theorem slot_on (p : Focus G k S f A B r x) (hi : i < (slots (sheet k).rows r).length) :
    face (sheet k).rows r f i ∈ S := p.chart.on_shore (slot_lt hi)

theorem slot_ne (p : Focus G k S f A B r x) (hi : i < (slots (sheet k).rows r).length) :
    face (sheet k).rows r f i ≠ f r := by
  intro e
  have eq := p.chart.inj (mem_range.mpr (slot_lt hi)) (mem_range.mpr (pin_lt p.pin)) e
  rw [List.getD_eq_getElem _ _ hi] at eq
  exact (of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hi)).2).1 eq

theorem slot_inj (p : Focus G k S f A B r x) (hi : i < (slots (sheet k).rows r).length)
    (hj : j < (slots (sheet k).rows r).length)
    (eq : face (sheet k).rows r f i = face (sheet k).rows r f j) : i = j := by
  have e := p.chart.inj (mem_range.mpr (slot_lt hi)) (mem_range.mpr (slot_lt hj)) eq
  rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] at e
  have nd : (slots (sheet k).rows r).Nodup := List.nodup_range.filter _
  exact nd.getElem_inj_iff.mp e

theorem slot_bound (p : Focus G k S f A B r x) (hi : i < (slots (sheet k).rows r).length) :
    (G.nb (face (sheet k).rows r f i) \ S).card ≤ 2 := by
  have h := p.chart.far_count p.stage.cubic (chartWF p.index) (slot_lt hi)
  have := (row_degree p.small (slot_lt hi)).1
  unfold face
  omega

theorem digit (p : Focus G k S f A B r x) (hi : i < (slots (sheet k).rows r).length) :
    val (slice G (sheet k).rows f A r) i = (G.nb (face (sheet k).rows r f i) ∩ A).card := by
  rw [slice,digit_map _ _ hi]
  exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le
    ((card_le_card (p.left.take_subset _)).trans (p.slot_bound hi)))

private theorem nontrivial (p : Focus G k S f A B r x) :
    2 ≤ (G.restrict A).verts.card := by
  rw [G.restrict_verts (p.left.sub.trans sdiff_subset)]
  by_contra! hn
  have hp := card_pos.mpr p.left.nonempty
  obtain ⟨y,hy⟩ := card_eq_one.mp (show A.card = 1 by omega)
  have he := p.sizeA
  rw [hy,Frame.cross,sum_singleton] at he
  have := (card_le_card (sdiff_subset : G.nb y \ {y} ⊆ G.nb y)).trans (G.bound y)
  omega

private def extra (G : Frame V) (A : Finset V) (f : ℕ → V) (r : ℕ) (x : V) :=
  (G.nb x \ A).erase (f r)

private theorem extra_bound (p : Focus G k S f A B r x) :
    (extra G A f r x).card + ((G.restrict A).nb x).card ≤ 2 := by
  obtain ⟨he,ha⟩ := mem_inter.mp p.root_mem
  have hv : f r ∈ G.nb x \ A :=
    mem_sdiff.mpr ⟨G.symm he,fun h => (mem_sdiff.mp (p.left.sub h)).2 p.root_on⟩
  rw [extra,card_erase_of_mem hv,G.restrict_nb ha]
  have := card_sdiff_add_card_inter (G.nb x) A
  have := card_pos.mpr (show (G.nb x \ A).Nonempty from ⟨_,hv⟩)
  have := G.bound x
  omega

private theorem extra_mem (p : Focus G k S f A B r x)
    (hi : i < (slots (sheet k).rows r).length)
    (h : x ∈ G.nb (face (sheet k).rows r f i)) : face (sheet k).rows r f i ∈ extra G A f r x :=
  mem_erase.mpr ⟨p.slot_ne hi,mem_sdiff.mpr
    ⟨G.symm h,fun he => (mem_sdiff.mp (p.left.sub he)).2 (p.slot_on hi)⟩⟩

theorem avoid (p : Focus G k S f A B r x) (h : (G.restrict A).TopRoot x)
    (hi : i < (slots (sheet k).rows r).length) :
    x ∉ G.nb (face (sheet k).rows r f i) := by
  intro he
  have := card_pos.mpr (show (extra G A f r x).Nonempty from ⟨_,p.extra_mem hi he⟩)
  have := p.extra_bound
  have := h.degree
  omega

/-- Connectivity leaves the root at most one mark after the parent edge. -/
theorem except_one (p : Focus G k S f A B r x) {same : ℕ}
    (geo : ∀ i < (slots (sheet k).rows r).length,
      x ∈ G.nb (face (sheet k).rows r f i) → same.testBit i = true) :
    ∃ e, (e < (slots (sheet k).rows r).length → same.testBit e = true) ∧
      ∀ i < (slots (sheet k).rows r).length, i ≠ e →
        x ∉ G.nb (face (sheet k).rows r f i) := by
  by_cases h : ∃ e < (slots (sheet k).rows r).length, x ∈ G.nb (face (sheet k).rows r f e)
  · obtain ⟨e,he,hey⟩ := h
    refine ⟨e,fun _ => geo e he hey,?_⟩
    intro i hi hi' hx
    have hd := p.badA.1.degree p.nontrivial p.root_oriented.1
    have he' := p.extra_bound
    have hl : (extra G A f r x).card ≤ 1 := by omega
    exact hi' (p.slot_inj hi he (card_le_one.mp hl _ (p.extra_mem hi hx) _ (p.extra_mem he hey)))
  exact ⟨_,fun hn => (Nat.lt_irrefl _ hn).elim,fun i hi _ hx => h ⟨i,hi,hx⟩⟩

end Focus
end Chroma.Divide
end

/- DivideTrial -/
section
namespace Chroma.Divide.Focus
open Finset Oct Oct.Coarse Oct.Fiber

variable {V : Type} [DecidableEq V] {G : Frame V} {S A B : Finset V}
    {k r i m : ℕ} {a : Hue} {f : ℕ → V} {x z v : V} {c d : V → Hue}

theorem flat (p : Focus G k S f A B r x) (off : take G f B r = 0) :
    Flat (slots (sheet k).rows r).length (slice G (sheet k).rows f B r)
      (Trial G S (sheet k).rows f r x m a) := by
  apply p.toSides.flat_of off (P := fun c => c x = a)
  intro c t _ hc
  exact (slide_out (avoid_off off (mem_inter.mp p.root_mem).1) t c).trans hc

theorem begin_trial (p : Focus G k S f A B r x) (hc : RootPaint (G.restrict A) x m a c)
    (hd : ∀ t : Hue, parent m t → G.OnPiece B d (paint (f r) t))
    (hh : Hues m ({a} ∪ (G.nb (f r) ∩ B).image d)) :
    ∃ y, Trial G S (sheet k).rows f r x m a y := by
  refine ⟨_,join A c d,?_,(Sides.join_left (mem_inter.mp p.root_mem).2).trans hc.1,rfl⟩
  apply p.toSides.choice _ hd
  · rwa [p.root,image_singleton,hc.1]
  · exact fun t ht => p.left.of_rooted p.stage.cubic p.root_on p.root (hc.2 t ht)

theorem begin_pure (p : Focus G k S f A B r x) (hc : RootPaint (G.restrict A) x m a c)
    (off : take G f B r = 0) (good : Good G B) (hh : Hues m {a}) :
    ∃ y, Trial G S (sheet k).rows f r x m a y := by
  obtain ⟨d,hd⟩ := good
  have he : G.nb (f r) ∩ B = ∅ := card_eq_zero.mp off
  apply p.begin_trial hc (d := d)
  · exact fun _ _ => p.right.of_marked p.stage.cubic p.root_on he hd
  · rwa [he,image_empty,union_empty]

theorem replace (p : Focus G k S f A B r x) (hc : Choice G S f r m c) (hx : c x = a)
    (hd : RootPaint (G.restrict A) x m a d) :
    Trial G S (sheet k).rows f r x m a (tones G S (sheet k).rows r f (join A d c)) := by
  refine ⟨_,?_,(Sides.join_left (mem_inter.mp p.root_mem).2).trans hd.1,rfl⟩
  apply p.toSides.choice
  · exact fun t ht => p.left.of_rooted p.stage.cubic p.root_on p.root (hd.2 t ht)
  · exact fun t ht => p.right.restrict_piece (hc.piece t ht)
  · have h := hc.hues
    rw [Frame.farHues,p.toSides.exits,image_union,p.root,image_singleton,hx] at h
    rwa [p.root,image_singleton,hd.1]

theorem fixed (p : Focus G k S f A B r x) :
    Fixed (slots (sheet k).rows r).length (slice G (sheet k).rows f A r)
      (tones G S (sheet k).rows r f c) (tones G S (sheet k).rows r f (join A d c)) := by
  intro i hi hz
  rw [p.digit hi,card_eq_zero] at hz
  rw [digit_tones hi,digit_tones hi]
  refine congrArg (· % 3) (sum_congr rfl fun z h => congrArg Fin.val (ite_eq_right ?_))
  intro ha
  exact notMem_empty _ (hz ▸ mem_inter.mpr ⟨(mem_sdiff.mp h).1,ha⟩)

private theorem joined (p : Focus G k S f A B r x) (hi : i < (slots (sheet k).rows r).length) :
    val (tones G S (sheet k).rows r f (join A d c)) i =
      ((∑ w ∈ G.nb (face (sheet k).rows r f i) ∩ A, (d w).val) +
        ∑ w ∈ G.nb (face (sheet k).rows r f i) ∩ B, (c w).val) % 3 := by
  rw [tones,digit_map _ _ hi,p.toSides.join_sum]
  rfl

private theorem target {u : ℕ} (hu : u < 3) (n : ℕ) :
    ∃ d : Hue, d ≠ topHue ∧ (d.val + n) % 3 = u := by
  refine ⟨⟨(u + 3 - n % 3) % 3,by omega⟩,?_,?_⟩
  · intro eq
    have : (u + 3 - n % 3) % 3 = 3 := congrArg Fin.val eq
    omega
  · dsimp only
    omega

private theorem full_single (p : Focus G k S f A B r x)
    (hc : Choice G S f r m c) (hx : c x = a)
    (hi : i < (slots (sheet k).rows r).length)
    (h1 : val (slice G (sheet k).rows f A r) i = 1)
    (hn : x ∉ G.nb (face (sheet k).rows r f i))
    (available : ∀ z ∈ (G.restrict A).verts, z ≠ x → ((G.restrict A).nb z).card ≤ 2 →
      ∀ v : Hue, v ≠ topHue → ∃ d, RootPaint (G.restrict A) x m a d ∧ d z = v)
    (u : ℕ) (hu : u < 3) :
    ∃ y, Trial G S (sheet k).rows f r x m a y ∧
      Fixed (slots (sheet k).rows r).length (slice G (sheet k).rows f A r)
        (tones G S (sheet k).rows r f c) y ∧ val y i = u := by
  rw [p.digit hi] at h1
  obtain ⟨z,he⟩ := card_eq_one.mp h1
  have hz : z ∈ G.nb (face (sheet k).rows r f i) ∩ A := by rw [he]; simp
  obtain ⟨hzv,hd⟩ := p.left.contact (p.slot_on hi) hz
  obtain ⟨v,hv,goal⟩ := target hu (∑ w ∈ G.nb (face (sheet k).rows r f i) ∩ B, (c w).val)
  obtain ⟨d,hd',eq⟩ := available z hzv (fun e => hn (e ▸ (mem_inter.mp hz).1)) hd v hv
  refine ⟨_,p.replace hc hx hd',p.fixed,?_⟩
  rw [p.joined hi,he,sum_singleton,eq]
  exact goal

private theorem two_single (p : Focus G k S f A B r x)
    (tu : Tunable (G.restrict A) x) (hc : Choice G S f r 0 c) (hx : c x = topHue)
    (hi : i < (slots (sheet k).rows r).length)
    (h1 : val (slice G (sheet k).rows f A r) i = 1) :
    ∃ y, Trial G S (sheet k).rows f r x 0 topHue y ∧
      Fixed (slots (sheet k).rows r).length (slice G (sheet k).rows f A r)
        (tones G S (sheet k).rows r f c) y ∧
      val y i ≠ val (tones G S (sheet k).rows r f c) i := by
  rw [p.digit hi] at h1
  obtain ⟨z,he⟩ := card_eq_one.mp h1
  have hz : z ∈ G.nb (face (sheet k).rows r f i) ∩ A := by rw [he]; simp
  obtain ⟨hzv,hd⟩ := p.left.contact (p.slot_on hi) hz
  have choose (b y : ℕ) : ∃ v : Hue, (v = 1 ∨ v = 2) ∧ (v.val + b) % 3 ≠ y := by
    by_cases e : (1 + b) % 3 = y
    · exact ⟨2,Or.inr rfl,by change (2 + b) % 3 ≠ y; omega⟩
    exact ⟨1,Or.inl rfl,e⟩
  obtain ⟨v,hv,goal⟩ := choose (∑ w ∈ G.nb (face (sheet k).rows r f i) ∩ B, (c w).val)
    (val (tones G S (sheet k).rows r f c) i)
  have hn : z ≠ x := fun e => p.avoid tu.1 hi (e ▸ (mem_inter.mp hz).1)
  obtain ⟨d,hd',eq⟩ := RootPaint.y_single tu hzv hn hd hv
  refine ⟨_,p.replace hc hx hd',p.fixed,?_⟩
  rw [p.joined hi,he,sum_singleton,eq]
  exact goal

private theorem double (p : Focus G k S f A B r x)
    (hc : Choice G S f r m c) (hx : c x = a)
    (hi : i < (slots (sheet k).rows r).length)
    (h2 : val (slice G (sheet k).rows f A r) i = 2)
    (available : ∀ z ∈ G.nb (face (sheet k).rows r f i) ∩ A,
      ∀ v ∈ G.nb (face (sheet k).rows r f i) ∩ A, z ≠ v → ∀ b : ℕ,
      ∃ d, RootPaint (G.restrict A) x m a d ∧ ((d z).val + (d v).val) % 3 ≠ b) :
    ∃ y, Trial G S (sheet k).rows f r x m a y ∧
      Fixed (slots (sheet k).rows r).length (slice G (sheet k).rows f A r)
        (tones G S (sheet k).rows r f c) y ∧
      val y i ≠ val (tones G S (sheet k).rows r f c) i := by
  rw [p.digit hi] at h2
  have eq : G.nb (face (sheet k).rows r f i) \ S = G.nb (face (sheet k).rows r f i) ∩ A :=
    (eq_of_subset_of_card_le (p.left.take_subset _) ((p.slot_bound hi).trans h2.ge)).symm
  obtain ⟨z,v,ne,he⟩ := card_eq_two.mp h2
  have hz : z ∈ G.nb (face (sheet k).rows r f i) ∩ A := by rw [he]; simp
  have hv : v ∈ G.nb (face (sheet k).rows r f i) ∩ A := by rw [he]; simp
  obtain ⟨d,hd,goal⟩ := available z hz v hv ne (val (tones G S (sheet k).rows r f c) i)
  refine ⟨_,p.replace hc hx hd,p.fixed,?_⟩
  rw [digit_tones hi,eq,he,sum_insert (by simp [ne]),sum_singleton,
    Sides.join_left (mem_inter.mp hz).2,Sides.join_left (mem_inter.mp hv).2]
  exact goal

theorem y_local (p : Focus G k S f A B r x) (tu : Tunable (G.restrict A) x) :
    YLocal (slots (sheet k).rows r).length (slice G (sheet k).rows f A r)
      (Trial G S (sheet k).rows f r x 0 topHue) := by
  rintro _ ⟨c,hc,hx,rfl⟩ i hi h1
  exact p.two_single tu hc hx hi h1

theorem z_local (p : Focus G k S f A B r x) (su : ZSupply (G.restrict A) x) {same : ℕ}
    (geo : ∀ i < (slots (sheet k).rows r).length,
      x ∈ G.nb (face (sheet k).rows r f i) → same.testBit i = true) :
    ZLocal (slots (sheet k).rows r).length (slice G (sheet k).rows f A r) same
      (Trial G S (sheet k).rows f r x 1 0) := by
  obtain ⟨e,he,hn⟩ := p.except_one geo
  refine ⟨e,he,?_⟩
  rintro _ ⟨c,hc,hx,rfl⟩ i hi
  refine ⟨fun h1 ne => p.full_single hc hx hi h1 (hn i hi ne) su.single,?_⟩
  intro h2
  apply p.double hc hx hi h2
  intro z hz v hv ne
  obtain ⟨hzv,dz⟩ := p.left.contact (p.slot_on hi) hz
  obtain ⟨hvv,dv⟩ := p.left.contact (p.slot_on hi) hv
  exact su.pair z hzv v hvv ne dz dv

theorem h_local (p : Focus G k S f A B r x) (tu : Tunable (G.restrict A) x) :
    Local (slots (sheet k).rows r).length (slice G (sheet k).rows f A r)
      (Trial G S (sheet k).rows f r x 3 topHue) := by
  rintro _ ⟨c,hc,hx,rfl⟩ i hi
  have hn := p.avoid tu.1 hi
  refine ⟨fun h1 => p.full_single hc hx hi h1 hn
    (fun _ hz ne hd => RootPaint.h_single tu hz ne hd),?_⟩
  intro h2
  apply p.double hc hx hi h2
  intro z hz v hv _
  obtain ⟨hzv,dz⟩ := p.left.contact (p.slot_on hi) hz
  obtain ⟨hvv,dv⟩ := p.left.contact (p.slot_on hi) hv
  have nz : z ≠ x := fun e => hn (e ▸ (mem_inter.mp hz).1)
  have nv : v ≠ x := fun e => hn (e ▸ (mem_inter.mp hv).1)
  exact RootPaint.h_pair tu.1 hzv hvv nz nv dz dv

end Chroma.Divide.Focus
end

/- DivideProjectLift -/
section
namespace Chroma.Divide
open Finset Oct Oct.Coarse Oct.Fiber
variable {V : Type} [DecidableEq V] {G : Frame V} {k r Y Z H same : ℕ}
    {S A B : Finset V} {f : ℕ → V} {x y : V} {bad : Bool} {c d : V → Hue}

namespace Focus

theorem provide (p : Focus G k S f A B r x) :
    Tunable (G.restrict A) x ∨ ZSupply (G.restrict A) x := by
  have hs : A ⊂ G.verts := by
    refine ⟨p.left.sub.trans sdiff_subset,fun h => ?_⟩
    exact (mem_sdiff.mp (p.left.sub (h (p.sub p.root_on)))).2 p.root_on
  exact supply p.stage hs p.badA p.sizeA (p.toSides.cap p.small).1
    (mem_inter.mp p.root_mem).2 p.root_oriented.2

/-- A top-coloured left neighbour and a colour-1 right neighbour give an H input.
Only the left side is varied. -/
theorem viable_split (p : Focus G k S f A B r x) (tu : Tunable (G.restrict A) x)
    (hd : G.OnPiece B d (paint (f r) 0)) (hb : (G.nb (f r) ∩ B).image d = {1})
    (hT : Within (slots (sheet k).rows r).length H (Fail G S (sheet k).rows f r 3)) :
    viable (slots (sheet k).rows r).length H (slice G (sheet k).rows f A r) 0 3 0 = true := by
  obtain ⟨c,hc⟩ := RootPaint.h_start tu.1
  have ex := p.begin_trial hc (d := d) (fun t ht => (show t = 0 from ht).symm ▸ hd)
    (by rw [hb]; exact Or.inl (by decide))
  exact viable_cross ex (Trial.within hT) (p.h_local tu)

private theorem together (p : Focus G k S f A B r x) (hy : G.nb (f r) ∩ B = {y})
    (hc : (G.restrict A).Rooted c x 0) (hd : (G.restrict B).Rooted d y 0)
    (fit : Hues 2 ({c x} ∪ {d y}))
    (tT : Within (slots (sheet k).rows r).length 0 (Fail G S (sheet k).rows f r 2)) :
    False := by
  have ha : RootPaint (G.restrict A) x 2 (c x) c :=
    ⟨rfl,fun t ht => (show t = 0 from ht).symm ▸ hc⟩
  have hb := p.right.of_rooted p.stage.cubic p.root_on hy hd
  obtain ⟨z,hz⟩ := p.begin_trial ha (d := d)
    (fun t ht => (show t = 0 from ht).symm ▸ hb) (by rwa [hy,image_singleton])
  have h := (Trial.within tT z hz).2
  rw [Nat.zero_testBit] at h
  contradiction

private theorem mixed (p : Focus G k S f A B r x) (hy : G.nb (f r) ∩ B = {y})
    (tu : Tunable (G.restrict A) x) (right : (G.restrict B).Soft y)
    (hT : Within (slots (sheet k).rows r).length H (Fail G S (sheet k).rows f r 3)) :
    viable (slots (sheet k).rows r).length H (slice G (sheet k).rows f A r) 0 3 0 = true := by
  obtain ⟨d,hd,he⟩ := right.retarget (by decide : (0 : Hue) ≠ topHue)
    (by decide : (1 : Hue) ≠ topHue) (by decide)
  exact p.viable_split tu (p.right.of_rooted p.stage.cubic p.root_on hy hd)
    (by rw [hy,image_singleton,he]) hT

theorem top_or_soft (p : Focus G k S f A B r x) :
    Tunable (G.restrict A) x ∨ (G.restrict A).Soft x := by
  apply p.provide.imp_right
  intro h
  obtain ⟨c,hc,hr⟩ := h.start
  exact ⟨c,1,by decide,by rw [hc]; decide,hr 1 (Or.inl rfl)⟩

end Focus

namespace Sides

/-- At a single edge into the bad side, the finite colouring catalogue supplies
either a tunable top contact or a zero contact with one possible exception. -/
theorem viable_edge (s : Sides G k S f A B) (hk : k < 79) (hr : r ∈ pins (sheet k).rows)
    (one : take G f A r = 1) (off : take G f B r = 0) (good : Good G B)
    (geo : ∀ i < (slots (sheet k).rows r).length, ∀ x ∈ G.nb (f r) ∩ A,
      x ∈ G.nb (face (sheet k).rows r f i) → same.testBit i = true)
    (yT : Within (slots (sheet k).rows r).length Y (Fail G S (sheet k).rows f r 0))
    (zT : Within (slots (sheet k).rows r).length Z (Fail G S (sheet k).rows f r 1)) :
    viable (slots (sheet k).rows r).length Y (slice G (sheet k).rows f A r)
        (slice G (sheet k).rows f B r) 0 same = true ∨
    viable (slots (sheet k).rows r).length Z (slice G (sheet k).rows f A r)
        (slice G (sheet k).rows f B r) 1 same = true := by
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  have p : Focus G k S f A B r x := ⟨s,hk,hr,hx⟩
  rcases p.provide with h | h
  · obtain ⟨c,hc⟩ := RootPaint.y_start h.1
    have ex := p.begin_pure hc off good rfl
    exact Or.inl (viable_y ex (Trial.within yT) (p.flat off) (p.y_local h))
  · obtain ⟨c,hc⟩ := h.start
    have ex := p.begin_pure (show RootPaint (G.restrict A) x 1 0 c from hc) off good rfl
    exact Or.inr (viable_z ex (Trial.within zT) (p.flat off)
      (p.z_local h (fun i hi => geo i hi x p.root_mem)))

/-- At a split root equal contact types lead to a T input. If a T input is
impossible, exactly one of the two sides in our choice supplies a top contact.
Its H projection must survive. -/
theorem viable_cross (s : Sides G k S f A B) (hk : k < 79) (hr : r ∈ pins (sheet k).rows)
    (one : take G f A r = 1) (two : take G f B r = 1)
    (status : (bad = false ∧ Good G B) ∨ (bad = true ∧ Bad G B))
    (tT : Within (slots (sheet k).rows r).length 0 (Fail G S (sheet k).rows f r 2))
    (hT : Within (slots (sheet k).rows r).length H (Fail G S (sheet k).rows f r 3)) :
    viable (slots (sheet k).rows r).length H (slice G (sheet k).rows f A r) 0 3 0 = true ∨
    (bad = true ∧
      viable (slots (sheet k).rows r).length H (slice G (sheet k).rows f B r) 0 3 0 = true) := by
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  obtain ⟨y,hy⟩ := card_eq_one.mp two
  have p : Focus G k S f A B r x := ⟨s,hk,hr,hx⟩
  have right : (bad = true ∧ Bad G B ∧ Tunable (G.restrict B) y) ∨ (G.restrict B).Soft y := by
    rcases status with ⟨_,hg⟩ | ⟨et,hb⟩
    · have hmy : y ∈ G.nb (f r) ∩ B := by rw [hy]; simp
      obtain ⟨hv,hd⟩ := s.right.contact p.root_on hmy
      exact Or.inr (Frame.Filled.softAll hg y hv hd)
    · have q : Focus G k S f B A r y := ⟨s.swap hb,hk,hr,hy⟩
      exact q.top_or_soft.imp_left (fun h => ⟨et,hb,h⟩)
  rcases p.top_or_soft with ht|hs
  · rcases right with ⟨_,_,tu⟩|hf
    · obtain ⟨c,hc,ec⟩ := ht.1.retarget (by decide : (0 : Hue) ≠ topHue)
      obtain ⟨d,hd,ed⟩ := tu.1.retarget (by decide : (0 : Hue) ≠ topHue)
      exact (p.together hy hc hd (by rw [ec,ed]; exact Or.inl (by decide)) tT).elim
    · exact Or.inl (p.mixed hy ht hf hT)
  · rcases right with ⟨et,hb,tu⟩|hf
    · have q : Focus G k S f B A r y := ⟨s.swap hb,hk,hr,hy⟩
      exact Or.inr ⟨et,q.mixed hx tu hs hT⟩
    · obtain ⟨c,hc,ec⟩ := hs.retarget (by decide : (0 : Hue) ≠ topHue)
        (by decide : (1 : Hue) ≠ topHue) (by decide)
      obtain ⟨d,hd,ed⟩ := hf.retarget (by decide : (0 : Hue) ≠ topHue)
        (by decide : (2 : Hue) ≠ topHue) (by decide)
      exact (p.together hy hc hd (by rw [ec,ed]; exact Or.inr (by decide)) tT).elim

end Sides
end Chroma.Divide
end

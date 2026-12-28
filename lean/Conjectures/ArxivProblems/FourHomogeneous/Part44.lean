import Conjectures.ArxivProblems.FourHomogeneous.Part29
import Conjectures.ArxivProblems.FourHomogeneous.Part31
import Conjectures.ArxivProblems.FourHomogeneous.Part36
import Conjectures.ArxivProblems.FourHomogeneous.Part38
import Conjectures.ArxivProblems.FourHomogeneous.Part40

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- TwelveConnect -/
section
/-! Two close roots of a twelve-cycle give a connector entirely
inside their two fibres. Coinciding tips only shorten it by two. -/
namespace Chroma.Frame.TileAscent
open Finset Space Chroma.OS

variable {V : Type} [DecidableEq V] {G : Frame V} {n k l : ℕ}
  {v : ℕ → V} {d : ℕ → ℕ} {x y p u w : V} {S T A B : Finset V}
  {a : V → Tag}

omit [DecidableEq V] in
private theorem hop0 (hx : x ∈ S) : G.TrailIn S x x 0 :=
  ⟨fun _ => x,rfl,rfl,fun _ _ => hx,by intro i hi j hj; omega,fun _ h => by omega⟩

omit [DecidableEq V] in
private theorem hop1 (hx : x ∈ S) (hy : y ∈ S) (e : y ∈ G.nb x) :
    G.TrailIn S x y 1 := by
  refine ⟨fun k => if k = 0 then x else y,rfl,rfl,?_,?_,?_⟩
  · intro i _
    dsimp only
    split <;> assumption
  · intro i hi j hj
    interval_cases i <;> interval_cases j <;> simp [G.ne e,(G.ne e).symm]
  intro k hk
  obtain rfl : k = 0 := by omega
  exact e

omit [DecidableEq V] in
private theorem hop2 (hx : x ∈ S) (hp : p ∈ S) (hy : y ∈ S)
    (ex : p ∈ G.nb x) (ey : y ∈ G.nb p) (ne : x ≠ y) : G.TrailIn S x y 2 := by
  refine ⟨fun k => if k = 0 then x else if k = 1 then p else y,rfl,rfl,?_,?_,?_⟩
  · intro i _
    dsimp only
    split_ifs <;> assumption
  · intro i hi j hj
    interval_cases i <;> interval_cases j <;>
      simp [G.ne ex,(G.ne ex).symm,G.ne ey,(G.ne ey).symm,ne,ne.symm]
  intro k hk
  interval_cases k
  · exact ex
  exact ey

omit [DecidableEq V] in
private theorem joined (h : G.TrailIn A x u k) (g : G.TrailIn B y w l)
    (ha : A ⊆ S) (hb : B ⊆ S) (hd : Disjoint A B) (e : w ∈ G.nb u) :
    G.TrailIn S x y (k+1+l) := by
  obtain ⟨f,f0,fk,mf,if',ef⟩ := h
  obtain ⟨r,r0,rl,mr,ir,er⟩ := g
  let z (i : ℕ) := if i ≤ k then f i else r (k+1+l-i)
  have left (i : ℕ) (hi : i ≤ k) : z i = f i := ite_eq_left hi
  have right (i : ℕ) (hi : k < i) : z i = r (k+1+l-i) := ite_eq_right (not_le.mpr hi)
  refine ⟨z,(left 0 (by omega)).trans f0,by rw [right _ (by omega),Nat.sub_self,r0],?_,?_,?_⟩
  · intro i hi
    by_cases h : i ≤ k
    · rw [left _ h]
      exact ha (mf _ h)
    rw [right _ (by omega)]
    exact hb (mr _ (by omega))
  · intro i hi j hj eq
    by_cases h : i ≤ k <;> by_cases g : j ≤ k
    · rw [left _ h,left _ g] at eq
      exact if' _ h _ g eq
    · rw [left _ h,right _ (by omega)] at eq
      exact (disjoint_left.mp hd (mf _ h) (eq.symm ▸ mr _ (by omega : k+1+l-j ≤ l))).elim
    · rw [right _ (by omega),left _ g] at eq
      exact (disjoint_left.mp hd (mf _ g) (eq ▸ mr _ (by omega : k+1+l-i ≤ l))).elim
    rw [right _ (by omega),right _ (by omega)] at eq
    have := ir (k+1+l-i) (by omega) (k+1+l-j) (by omega) eq
    omega
  intro i hi
  rcases lt_trichotomy i k with h|rfl|h
  · rw [left _ h,left _ h.le]
    exact ef _ h
  · rw [right (i+1) (by omega),left _ le_rfl,show i+1+l-(i+1) = l by omega,rl,fk]
    exact e
  rw [right (i+1) (by omega),right _ h]
  have e' := G.symm (er (k+1+l-(i+1)) (by omega))
  rwa [show k+1+l-(i+1)+1 = k+1+l-i by omega] at e'

variable (s : G.TileAscent n v d S T a)
include s

private theorem depth_one (hx : x ∈ S \ T) (h1 : d (a x).root = 1) :
    G.TileRay n v (a x).root x := by
  rcases (s.anchor _ hx).tip.2 with ⟨e,_⟩|⟨_,r⟩|⟨e,_⟩
  · omega
  · exact r
  omega

private theorem depth_two (hx : x ∈ S \ T) (h2 : d (a x).root = 2) :
    ∃ p, G.TileRay n v (a x).root p ∧ x ∈ G.nb p ∧ x ≠ v (a x).root := by
  rcases (s.anchor _ hx).tip.2 with ⟨e,_⟩|⟨e,_⟩|⟨_,r⟩
  · omega
  · omega
  exact r

theorem same_tip (hx : x ∈ S \ T) (hy : y ∈ S \ T)
    (e : (a x).root = (a y).root) (h1 : d (a x).root = 1) : x = y := by
  have r := s.depth_one hx h1
  rw [e] at r h1
  exact s.spec.seed.ray_unique r (s.depth_one hy h1)

theorem arm (hx : x ∈ S \ T) :
    G.TrailIn (S.filter (fun z => (a z).root = (a x).root)) x (v (a x).root)
      (d (a x).root) := by
  have hi := (s.anchor _ hx).tip.1
  have size := s.spec.seed.tiled.small _ hi
  have xs : x ∈ S.filter (fun z => (a z).root = (a x).root) :=
    mem_filter.mpr ⟨(mem_sdiff.mp hx).1,rfl⟩
  have vs : v (a x).root ∈ S.filter (fun z => (a z).root = (a x).root) :=
    mem_filter.mpr ⟨s.spec.root hi,by rw [s.ground _ hi]⟩
  rcases (show d (a x).root = 0 ∨ d (a x).root = 1 ∨ d (a x).root = 2 by omega) with h|h|h
  · rw [h]
    exact ((s.anchor _ hx).ground h) ▸ hop0 xs
  · rw [h]
    exact hop1 xs vs (G.symm (s.depth_one hx h).edge)
  obtain ⟨p,r,e,ne⟩ := s.depth_two hx h
  rw [h]
  exact hop2 xs (mem_filter.mpr ⟨s.spec.patch.inside (s.spec.center h r),
    by rw [s.hub _ h _ r]⟩) vs (G.symm e) (G.symm r.edge) ne

end Chroma.Frame.TileAscent

namespace Chroma.Frame.TileAscent
open Finset Space Chroma.OS
variable {V : Type} [DecidableEq V] {G : Frame V} {v : ℕ → V} {d : ℕ → ℕ}
  {x y : V} {S T : Finset V} {a : V → Tag} (s : G.TileAscent 12 v d S T a)
include s

theorem connect (hx : x ∈ S \ T) (hy : y ∈ S \ T)
    (e : Dozen.Close d (a x).root (a y).root) :
    ∃ m, G.TrailIn (S.filter (fun z => (a z).root = (a x).root ∨ (a z).root = (a y).root)) x y m ∧
      m+2 ≤ Dozen.cost d (a x).root (a y).root ∧
      (m+2) % 2 = Dozen.cost d (a x).root (a y).root % 2 := by
  have hi := (s.anchor _ hx).tip.1
  have hj := (s.anchor _ hy).tip.1
  let U := S.filter (fun z => (a z).root = (a x).root ∨ (a z).root = (a y).root)
  have xu : x ∈ U := mem_filter.mpr ⟨(mem_sdiff.mp hx).1,.inl rfl⟩
  have yu : y ∈ U := mem_filter.mpr ⟨(mem_sdiff.mp hy).1,.inr rfl⟩
  rcases e with ⟨e,hd⟩|gap
  · rw [Dozen.cost,ite_eq_left e]
    by_cases ne : x = y
    · subst y
      exact ⟨0,hop0 xu,by omega,by omega⟩
    have ds := s.spec.seed.tiled.small _ hi
    have hn : d (a x).root ≠ 1 := fun h1 => ne (s.same_tip hx hy e h1)
    have h2 : d (a x).root = 2 := by omega
    obtain ⟨p,r,ex,_⟩ := s.depth_two hx h2
    obtain ⟨q,r',ey,_⟩ := s.depth_two hy (by rwa [← e])
    rw [← e] at r'
    obtain rfl := s.spec.seed.ray_unique r r'
    have pu : p ∈ U := mem_filter.mpr ⟨s.spec.patch.inside (s.spec.center h2 r),
      .inl (by rw [s.hub _ h2 _ r])⟩
    exact ⟨2,hop2 xu pu yu (G.symm ex) ey ne,by omega,by omega⟩
  have ne : (a x).root ≠ (a y).root := by
    unfold arcGap Nat.dist at gap
    omega
  have edge : v (a y).root ∈ G.nb (v (a x).root) := by
    have step : (a y).root = roll 12 (a x).root ∨ (a x).root = roll 12 (a y).root := by
      unfold arcGap Nat.dist at gap
      unfold roll
      split_ifs <;> omega
    rcases step with eq|eq
    · rw [eq]
      exact s.spec.seed.cyc.edge _ hi
    rw [eq]
    exact G.symm (s.spec.seed.cyc.edge _ hj)
  have lift := joined (s.arm hx) (s.arm hy) (S := U)
    (fun _ hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,.inl (mem_filter.mp hz).2⟩)
    (fun _ hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,.inr (mem_filter.mp hz).2⟩)
    (disjoint_left.mpr fun _ h g => ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp g).2)) edge
  rw [Dozen.cost,ite_eq_right ne]
  exact ⟨_,lift,by omega,by omega⟩

end Chroma.Frame.TileAscent
end

/- DualVisit -/
section
namespace Chroma.Frame
open Finset Space Dozen
variable {V : Type} [DecidableEq V]

def Visits (G : Frame V) (S U : Finset V) (a : V → ℕ) (x y t : ℕ) : Prop :=
  ∃ u ∈ U, ∃ i ∈ G.nb u ∩ S, ∃ v ∈ U, ∃ j ∈ G.nb v ∩ S,
    (u ≠ v ∨ i ≠ j) ∧ a i = x ∧ a j = y ∧ G.TrailIn U u v t

structure Tracker (G : Frame V) (S B : Finset V) (d : ℕ → ℕ) (a : V → ℕ) : Prop where
  range_lt : ∀ i ∈ S, a i < 12
  test : ∀ {x y t}, G.Visits S B a x y t → Dozen.Allow d x y t
  pairs : ∀ {U D : Finset V}, U ⊆ B → D ⊆ B → Disjoint U D →
    ∀ {x y t u v s}, G.Visits S U a x y t → G.Visits S D a u v s →
      Both d x y t u v s

structure Recorded (G : Frame V) (S B : Finset V) (a : V → ℕ)
    (k : ℕ) (v w : ℕ → V) (l : Word) : Prop where
  pane : (G.restrict B).Pane k v w
  fits : ∀ i < k, (l i).1 ≤ (l i).2 ∧ (l i).2 < 12
  entry : ∀ i < k, ∀ x, dot (l i) x → ∃ y ∈ G.nb (w i) ∩ S, a y = x
  width : ∀ i < k, Dozen.extra (l i) = if w i = v i then 0 else 1

def patchSet (v w : ℕ → V) (q k : ℕ) :=
  (range q).image v ∪ (range k).image w

end Chroma.Frame
end

/- VisitTips -/
section
namespace Chroma.Frame.Recorded
open Finset Dozen
variable {V : Type} [DecidableEq V] {G : Frame V} {S B U T : Finset V} {a : V → ℕ}
  {k i j x y n : ℕ} {v w : ℕ → V} {l : Word}

theorem visit_fork (m : G.Recorded S B a k v w l) (hi : i < k)
    (hx : dot (l i) x) (hy : dot (l i) y) (hne : x ≠ y) (hw : w i ∈ U) :
    G.Visits S U a x y 0 := by
  obtain ⟨r,hr,er⟩ := m.entry i hi x hx
  obtain ⟨s,hs,es⟩ := m.entry i hi y hy
  exact ⟨_,hw,_,hr,_,hw,_,hs,.inr (fun e => hne (er.symm.trans ((congrArg a e).trans es))),
    er,es,fun _ => w i,rfl,rfl,fun _ _ => hw,by intros; omega,by intros; omega⟩

private theorem prepend_contact (m : G.Recorded S B a k v w l) (hi : i < k) {z : V}
    (t : G.TrailIn T (v i) z n) (hf : w i ≠ v i → w i ∉ T) :
    G.TrailIn (insert (w i) T) (w i) z (n + extra (l i)) := by
  rw [m.width i hi]
  split
  next e =>
    rw [e,Nat.add_zero]
    obtain ⟨f,hu,hz,ht,hn,he⟩ := t
    exact ⟨f,hu,hz,fun j hj => mem_insert_of_mem (ht j hj),hn,he⟩
  next e =>
    exact t.first_out (hf e) (G.symm (G.restrict_sub B _ ((m.pane.contact i hi).leaf e).1))

/-- Both endpoint contacts can be appended inside U if the intervening path
    uses vertices of degree at least two in the restricted graph. -/
theorem visit_tips (m : G.Recorded S B a k v w l) (hi : i < k) (hj : j < k)
    (hij : i < j) (hx : dot (l i) x) (hy : dot (l j) y)
    (tv : G.TrailIn T (v i) (v j) n) (hd : ∀ z ∈ T, 2 ≤ ((G.restrict B).nb z).card)
    (hs : T ⊆ U) (hwi : w i ∈ U) (hwj : w j ∈ U) :
    G.Visits S U a x y (n + extra (l i) + extra (l j)) := by
  have fresh (b : ℕ) (hb : b < k) (e : w b ≠ v b) : w b ∉ T := by
    intro ht
    have := hd _ ht
    have := ((m.pane.contact b hb).leaf e).2.2
    omega
  have ne : w i ≠ w j := fun e =>
    hij.ne (m.pane.w_inj (mem_range.mpr hi) (mem_range.mpr hj) e)
  have left := m.prepend_contact hi tv (fresh i hi)
  have right := m.prepend_contact hj left.turn
    (fun e h => fresh j hj e ((mem_insert.mp h).resolve_left ne.symm))
  have sub : insert (w j) (insert (w i) T) ⊆ U :=
    insert_subset hwj (insert_subset hwi hs)
  obtain ⟨r,hr,er⟩ := m.entry i hi x hx
  obtain ⟨s,hs',es⟩ := m.entry j hj y hy
  obtain ⟨f,hu,hz,ht,hn,he⟩ := right.turn
  exact ⟨_,hwi,_,hr,_,hwj,_,hs',.inl ne,er,es,f,hu,hz,fun b hb => sub (ht b hb),hn,he⟩

end Chroma.Frame.Recorded
end

/- RecordedPane -/
section
namespace Chroma.Frame
open Finset Dozen

variable {V : Type} [DecidableEq V] {G : Frame V} {S B : Finset V}
  {d : ℕ → ℕ} {a : V → ℕ} {k q : ℕ} {v w : ℕ → V} {l : Word}

private theorem recorded_stationary {u : V} (hu : u ∈ B) : G.TrailIn B u u 0 :=
  ⟨fun _ => u,rfl,rfl,fun _ _ => hu,by intros; omega,by intros; omega⟩

/-- Two exits from a single contact must have different anchors. -/
private theorem Tracker.exits_ne (tr : G.Tracker S B d a) (hsmall : ∀ i < 12, d i ≤ 2)
    {u x y : V} (hu : u ∈ B) (hx : x ∈ G.nb u ∩ S) (hy : y ∈ G.nb u ∩ S)
    (hne : x ≠ y) : a x ≠ a y := by
  intro e
  have hs := hsmall _ (tr.range_lt _ (mem_inter.mp hx).2)
  have visit : G.Visits S B a (a x) (a x) 0 :=
    ⟨u,hu,x,hx,u,hu,y,hy,.inr hne,rfl,e.symm,recorded_stationary hu⟩
  have hp := (tr.test visit).1
  have hz : arcGap 12 (a x) (a x) = 0 := by unfold arcGap Nat.dist; omega
  simp only [Space.Spaced,hz] at hp
  omega

theorem EndShore.recorded (h : G.EndShore S B 9) (hc : G.Cubic)
    (tr : G.Tracker S B d a) (hsmall : ∀ i < 12, d i ≤ 2)
    (p : (G.restrict B).Pane k v w) : ∃ l, G.Recorded S B a k v w l := by
  have pick (i : ℕ) : ∃ x y, i < k →
      x ∈ G.nb (w i) ∩ S ∧ y ∈ G.nb (w i) ∩ S ∧
      a x ≤ a y ∧ (a x = a y ↔ w i = v i) := by
    by_cases hi : i < k
    · obtain ⟨hw,hb⟩ := mem_inter.mp (p.w_mem hi)
      have hd := card_sdiff_add_card_inter (G.nb (w i)) B
      rw [← G.restrict_nb hb,hc _ hw] at hd
      have sub : G.nb (w i) \ B ⊆ G.nb (w i) ∩ S := by
        intro y hy
        obtain ⟨e,h'⟩ := mem_sdiff.mp hy
        exact mem_inter.mpr ⟨e,h.outside _ hb _ e h'⟩
      by_cases he : w i = v i
      · have deg : ((G.restrict B).nb (w i)).card = 2 := by
          rcases p.contact i hi with ⟨_,d'⟩ | ⟨e,_⟩
          · rwa [he]
          exact ((G.restrict B).ne e he.symm).elim
        obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (G.nb (w i) \ B).card by omega)
        exact ⟨x,x,fun _ => ⟨sub hx,sub hx,le_rfl,iff_of_true rfl he⟩⟩
      have := ((p.contact i hi).leaf he).2.2
      obtain ⟨x,y,hx,hy,hne⟩ := one_lt_card_iff.mp (show 1 < (G.nb (w i) \ B).card by omega)
      have ne := tr.exits_ne hsmall hb (sub hx) (sub hy) hne
      rcases le_total (a x) (a y) with hle | hle
      · exact ⟨x,y,fun _ => ⟨sub hx,sub hy,hle,iff_of_false ne he⟩⟩
      exact ⟨y,x,fun _ => ⟨sub hy,sub hx,hle,iff_of_false ne.symm he⟩⟩
    exact ⟨w i,w i,fun hi' => (hi hi').elim⟩
  choose x y hs using pick
  refine ⟨fun i => ⟨a (x i),a (y i)⟩,p,?_,?_,?_⟩
  · intro i hi
    exact ⟨(hs i hi).2.2.1,tr.range_lt _ (mem_inter.mp (hs i hi).2.1).2⟩
  · intro i hi z hz
    rcases hz with rfl | rfl
    · exact ⟨_,(hs i hi).1,rfl⟩
    exact ⟨_,(hs i hi).2.1,rfl⟩
  · intro i hi
    simp only [Dozen.extra,(hs i hi).2.2.2]

theorem Recorded.valid (r : G.Recorded S B a k v w l) (tr : G.Tracker S B d a)
    (h : q = 0 ∨ (k ≤ q ∧ (G.restrict B).Circuit q v)) : Dozen.Valid d k q l := by
  have wb (i : ℕ) (hi : i < k) := (mem_inter.mp (r.pane.w_mem hi)).2
  have walk {i j x y t : ℕ} (hi : i < k) (hj : j < k)
      (hx : dot (l i) x) (hy : dot (l j) y) (hne : i ≠ j ∨ x ≠ y)
      (p : G.TrailIn B (w i) (w j) t) : Dozen.Allow d x y t := by
    obtain ⟨u,hu,au⟩ := r.entry i hi x hx
    obtain ⟨z,hz,az⟩ := r.entry j hj y hy
    refine tr.test ⟨_,wb i hi,u,hu,_,wb j hj,z,hz,?_,au,az,p⟩
    exact hne.imp (fun ne e => ne (r.pane.w_inj (mem_range.mpr hi) (mem_range.mpr hj) e))
      (fun ne e => ne (au.symm.trans ((congrArg a e).trans az)))
  refine ⟨r.fits,?_,?_⟩
  · intro i hi hne
    exact walk hi hi (.inl rfl) (.inr rfl) (.inr hne) (recorded_stationary (wb i hi))
  · intro i hi j hj hij x y hx hy
    rw [r.width i hi,r.width j hj]
    refine ⟨walk hi hj hx hy (.inl hij.ne) (r.pane.trail_line hi hj hij),fun hq => ?_⟩
    obtain ⟨hk,hc⟩ := h.resolve_left hq
    exact walk hi hj hx hy (.inl hij.ne) (r.pane.trail_wrap hc hi hj hij (hj.trans_le hk))

end Chroma.Frame
end

/- VisitLine -/
section
namespace Chroma.Frame
open Finset Dozen
variable {V : Type} [DecidableEq V] {G : Frame V} {S B : Finset V}
  {a : V → ℕ} {d : ℕ → ℕ} {v w : ℕ → V} {l : Word} {i j r s k x y t : ℕ}

/-- All positions and their contact vertices in one closed interval. -/
def lineSet (v w : ℕ → V) (i j : ℕ) : Finset V :=
  (Icc i j).image v ∪ (Icc i j).image w

private theorem lineSet_index {z : V} (h : z ∈ lineSet v w i j) :
    ∃ b, i ≤ b ∧ b ≤ j ∧ (v b = z ∨ w b = z) := by
  rcases mem_union.mp h with hv | hw
  · obtain ⟨b,hb,e⟩ := mem_image.mp hv
    exact ⟨b,(mem_Icc.mp hb).1,(mem_Icc.mp hb).2,.inl e⟩
  obtain ⟨b,hb,e⟩ := mem_image.mp hw
  exact ⟨b,(mem_Icc.mp hb).1,(mem_Icc.mp hb).2,.inr e⟩

theorem Pane.lineSet_sub (p : (G.restrict B).Pane k v w) (hj : j < k) :
    lineSet v w i j ⊆ B := by
  intro z hz
  obtain ⟨b,_,hb,e⟩ := lineSet_index hz
  rcases e with rfl | rfl
  · exact (mem_inter.mp (p.mem _ (hb.trans_lt hj))).2
  exact (mem_inter.mp (p.w_mem (hb.trans_lt hj))).2

theorem Pane.lineSet_disjoint (p : G.Pane k v w) (hjr : j < r) (hs : s < k) :
    Disjoint (lineSet v w i j) (lineSet v w r s) := by
  apply disjoint_left.mpr
  intro z hu hv
  obtain ⟨b,_,hb,e⟩ := lineSet_index hu
  obtain ⟨c,hc,hcs,f⟩ := lineSet_index hv
  have hbc := (hb.trans_lt hjr).trans_le hc
  have ck := hcs.trans_lt hs
  have bk := hbc.trans ck
  have ev : v b ≠ v c :=
    fun h => hbc.ne (p.inj (mem_range.mpr bk) (mem_range.mpr ck) h)
  rcases e with rfl | rfl <;> rcases f with h | h
  · exact ev h.symm
  · exact p.w_ne_v ck bk (fun u => ev (h.symm.trans u)) h
  · exact p.w_ne_v bk ck (fun u => ev (u.symm.trans h.symm)) h.symm
  exact hbc.ne (p.w_inj (mem_range.mpr bk) (mem_range.mpr ck) h.symm)

theorem Recorded.visit_line (m : G.Recorded S B a k v w l)
    (h : Passage k 0 l i j x y t) :
    G.Visits S (lineSet v w i j) a x y t := by
  obtain ⟨hij,hj,hx,hy,f⟩ := h
  have hi := hij.trans_lt hj
  have hwi : w i ∈ lineSet v w i j :=
    mem_union_right _ (mem_image_of_mem w (mem_Icc.mpr ⟨le_rfl,hij⟩))
  have hwj : w j ∈ lineSet v w i j :=
    mem_union_right _ (mem_image_of_mem w (mem_Icc.mpr ⟨hij,le_rfl⟩))
  rcases f with ⟨rfl,hne,rfl⟩ | ⟨hlt,ht⟩
  · exact m.visit_fork hi hx hy hne hwi
  rw [ht.resolve_right (fun e => e.1 rfl)]
  refine m.visit_tips (T := (Icc i j).image v) hi hj hlt hx hy ?_ ?_
    subset_union_left hwi hwj
  · refine ⟨fun b => v (i+b),rfl,congrArg v (by omega),?_,?_,?_⟩
    · intro b hb
      exact mem_image_of_mem v (mem_Icc.mpr ⟨by omega,by omega⟩)
    · intro b hb c hc e
      have := m.pane.inj (mem_range.mpr (show i+b < k by omega))
        (mem_range.mpr (show i+c < k by omega)) e
      omega
    intro b hb
    exact G.restrict_sub B _ (m.pane.edge (i+b) (by omega))
  intro z hz
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
  exact (m.pane.contact _ ((mem_Icc.mp hb).2.trans_lt hj)).degree

theorem Recorded.line_ok (m : G.Recorded S B a 9 v w l) (tr : G.Tracker S B d a) :
    LineOK d l := by
  intro i j x y t r s u z n h f hjr
  exact tr.pairs (m.pane.lineSet_sub h.2.1) (m.pane.lineSet_sub f.2.1)
    (m.pane.lineSet_disjoint hjr f.2.1) (m.visit_line h) (m.visit_line f)

end Chroma.Frame
end

/- VisitRing -/
section
namespace Chroma.Frame
open Finset Dozen

variable {V : Type} [DecidableEq V] {G : Frame V} {S B : Finset V}
  {a : V → ℕ} {d : ℕ → ℕ} {k q r i j x y t : ℕ}
  {v w v' w' : ℕ → V} {l l' : Word}

/-- Either arc gives a trail supported entirely on the circuit. -/
theorem Circuit.trail_arc {P : ℕ → Prop} {f : ℕ → ℕ}
    (c : (G.restrict B).Circuit q v) (h : WheelArc q i j t P f) :
    G.TrailIn ((range q).image v) (v i) (v j) t := by
  refine ⟨fun u => v (f u),congrArg v h.first,congrArg v h.last,?_,?_,?_⟩
  · exact fun u hu => mem_image_of_mem v (mem_range.mpr (h.span u hu).1)
  · intro u hu z hz e
    exact h.inj u hu z hz
      (c.inj (mem_range.mpr (h.span u hu).1) (mem_range.mpr (h.span z hz).1) e)
  · exact fun u hu => G.restrict_sub B _ ((c.arc_half h).edge u hu)

namespace Recorded

theorem patch_subset (m : G.Recorded S B a k v w l) (c : (G.restrict B).Circuit q v) :
    patchSet v w q k ⊆ B := by
  apply union_subset
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact (G.restrict_mem.mp (c.edge u (mem_range.mp hu))).1
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact (mem_inter.mp (m.pane.w_mem (mem_range.mp hu))).2

/-- The patch includes the whole circuit, also the positions outside the recorded pane. -/
theorem visit_ring (m : G.Recorded S B a k v w l) (c : (G.restrict B).Circuit q v)
    (hk : k ≤ q) (h : Passage k q l i j x y t) :
    G.Visits S (patchSet v w q k) a x y t := by
  obtain ⟨hij,hj,hx,hy,ht⟩ := h
  have hi := lt_of_le_of_lt hij hj
  have hw (u : ℕ) (hu : u < k) : w u ∈ patchSet v w q k :=
    mem_union_right _ (mem_image_of_mem w (mem_range.mpr hu))
  rcases ht with ⟨e,hne,hz⟩ | ⟨hij',ht⟩
  · subst j t
    exact m.visit_fork hi hx hy hne (hw i hi)
  have hd : ∀ z ∈ (range q).image v, 2 ≤ ((G.restrict B).nb z).card := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact c.two_nb (mem_range.mp hu)
  have attach {n : ℕ} (p : G.TrailIn ((range q).image v) (v i) (v j) n) :=
    m.visit_tips hi hj hij' hx hy p hd (U := patchSet v w q k)
      subset_union_left (hw i hi) (hw j hj)
  rcases ht with h | ⟨_,h⟩
  · rw [h]
    exact attach (c.trail_arc (WheelArc.line hij' (hj.trans_le hk)))
  · rw [h]
    exact attach (c.trail_arc (WheelArc.wrap hij' (hj.trans_le hk)).rev)

theorem pair_ok (m : G.Recorded S B a (q-1) v w l) (m' : G.Recorded S B a (r-1) v' w' l')
    (tr : G.Tracker S B d a) (c : (G.restrict B).Circuit q v) (c' : (G.restrict B).Circuit r v')
    (hd : Disjoint ((range q).image v) ((range r).image v')) :
    PairOK d q r l l' := by
  intro i j x y t u z x' y' s h h'
  have hq := Nat.sub_le q 1
  have hr := Nat.sub_le r 1
  exact tr.pairs (m.patch_subset c) (m'.patch_subset c')
    (c.extended_disjoint c' hd m.pane m'.pane hq hr)
    (m.visit_ring c hq h) (m'.visit_ring c' hr h')

end Recorded
end Chroma.Frame
end

/- TwelveRules -/
section
/-! Pair two disjoint exterior passages in either orientation. The two
connectors inside S use disjoint root sets, even when one connector
shrinks to a single vertex. -/
namespace Chroma.Frame
open Finset Space Dozen
variable {V : Type} [DecidableEq V] {G : Frame V} {S B U D T : Finset V}
  {d : ℕ → ℕ} {a : V → Tag} {z : ℕ → V} {x y t u v r : ℕ}

private theorem Visits.back {f : V → ℕ} (q : G.Visits S D f u v r) :
    G.Visits S D f v u r := by
  obtain ⟨i,hi,b,hb,j,hj,c,hc,ne,eb,ec,p⟩ := q
  exact ⟨j,hj,c,hc,i,hi,b,hb,ne.imp Ne.symm Ne.symm,ec,eb,p.turn⟩

namespace TileAscent
variable (s : G.TileAscent 12 z d S T a)
include s

private theorem paired_check (hf : G.NoEvenBelow 12) (hb : G.EndShore S B 9)
    (hu : U ⊆ B) (hd : D ⊆ B) (sep : Disjoint U D)
    (p : G.Visits S U (fun x => (a x).root) x y t)
    (q : G.Visits S D (fun x => (a x).root) u v r) : Dozen.Check d x y t u v r := by
  obtain ⟨i,hi,x',hx,j,hj,y',hy,_,rfl,rfl,pt⟩ := p
  obtain ⟨k,hk,u',hu',l,hl,v',hv',_,rfl,rfl,qt⟩ := q
  intro cx cy _ nxy nxv nuy nuv
  have tip {i x : V} (hi : i ∈ B) (hx : x ∈ G.nb i ∩ S) : x ∈ S \ T :=
    s.spec.exit (mem_inter.mp hx).1 (mem_sdiff.mp (hb.sub hi)).2 (mem_inter.mp hx).2
  obtain ⟨m,px,hm,em⟩ := s.connect (tip (hu hi) hx) (tip (hd hk) hu') cx
  obtain ⟨n,py,hn,en⟩ := s.connect (tip (hu hj) hy) (tip (hd hl) hv') cy
  have away {A : Finset V} (hs : A ⊆ B) (P : V → Prop) [DecidablePred P] :
      Disjoint A (S.filter P) :=
    disjoint_left.mpr fun _ h g => (mem_sdiff.mp (hb.sub (hs h))).2 (mem_filter.mp g).1
  have apart : Disjoint
      (S.filter fun w => (a w).root = (a y').root ∨ (a w).root = (a v').root)
      (S.filter fun w => (a w).root = (a x').root ∨ (a w).root = (a u').root) := by
    refine disjoint_left.mpr ?_
    intro w wy wx
    rcases (mem_filter.mp wy).2 with e|e <;> rcases (mem_filter.mp wx).2 with f|f
    · exact nxy (f.symm.trans e)
    · exact nuy (f.symm.trans e)
    · exact nxv (f.symm.trans e)
    exact nuv (f.symm.trans e)
  have circ := pt.four py qt.turn px.turn (mem_inter.mp hy).1 (G.symm (mem_inter.mp hv').1)
    (mem_inter.mp hu').1 (G.symm (mem_inter.mp hx).1) (away hu _) sep (away hu _)
    (away hd _).symm apart (away hd _)
  dsimp only
  by_contra! bad
  exact hf _ (by omega : t+n+r+m+4 < 12) (by omega) circ

theorem tracked_pairs (_h : G.LongStage) (hf : G.NoEvenBelow 12) (hb : G.EndShore S B 9) :
    ∀ {U D : Finset V}, U ⊆ B → D ⊆ B → Disjoint U D →
    ∀ {x y t u v r}, G.Visits S U (fun x => (a x).root) x y t →
      G.Visits S D (fun x => (a x).root) u v r → Dozen.Both d x y t u v r := by
  intro U D hu hd sep x y t u v r p q
  exact ⟨s.paired_check hf hb hu hd sep p q,s.paired_check hf hb hu hd sep p q.back⟩

end TileAscent
end Chroma.Frame
end

/- SplitSupply -/
section
/-! Realizing the one finite incoming colour on the remaining component.
At a vertex with several exits all but at most one of them carry top. -/
namespace Chroma.Frame
open Finset Short

variable {V : Type} [DecidableEq V] {G : Frame V} {Z S B : Finset V}
  {u v x w : V} {d a g : V → Hue} {R : Table} {f : ℕ → V} {y : ℕ}

private theorem supply_front (hp : (G.restrict Z).Proper d) (hc : G.Cubic)
    (hi : ∀ t ∈ Z, g t = d t) (hx : x ∈ Z) (hw : w ∈ G.nb x \ Z)
    (hf : (G.restrict Z).Front d x (g w))
    (ho : ∀ z ∈ G.nb x \ Z, z ≠ w → g z = topHue) :
    (∀ z ∈ G.nb x, g x ≠ g z) ∧ G.Local g x := by
  let E := (G.nb x \ Z).erase w
  have h3 := hc x (G.src (mem_sdiff.mp hw).1)
  have hsize : E.card + ((G.restrict Z).nb x).card = 2 := by
    rw [show E.card = (G.nb x \ Z).card - 1 from card_erase_of_mem hw,G.restrict_nb hx]
    have := card_sdiff_add_card_inter (G.nb x) Z
    have := card_pos.mpr (show (G.nb x \ Z).Nonempty from ⟨w,hw⟩)
    omega
  have hull : G.nb x = insert w (E ∪ (G.restrict Z).nb x) := by
    rw [← insert_union,show insert w E = G.nb x \ Z from insert_erase hw,G.restrict_nb hx]
    ext z
    simp only [mem_union,mem_sdiff,mem_inter]
    tauto
  have inside := image_congr (s := (G.restrict Z).nb x)
    (fun z hz => hi z (G.restrict_mem.mp hz).2.2)
  suffices h : g x ∉ (G.nb x).image g ∧ ((G.nb x).image g).card = 2 from
    ⟨fun z hz e => h.1 (mem_image.mpr ⟨z,hz,e.symm⟩),by
      rw [Local,ite_eq_left h3]
      exact h.2⟩
  rw [hi x hx,hull,image_insert,image_union,inside]
  obtain ⟨hne,hf⟩ := hf
  rcases E.eq_empty_or_nonempty with hem|hen
  · rw [hem,card_empty,zero_add] at hsize
    rw [hem,image_empty,empty_union]
    rw [ite_eq_left hsize] at hf
    exact ⟨fun h => (mem_insert.mp h).elim hne (hp.notMem_image x),hf⟩
  have he : E.image g = {topHue} := by
    have eq (z : V) (hz : z ∈ E) : g z = topHue :=
      ho z (mem_erase.mp hz).2 (mem_erase.mp hz).1
    obtain ⟨z,hz⟩ := hen
    ext t
    rw [mem_image,mem_singleton]
    exact ⟨fun ⟨b,hb,h⟩ => h.symm.trans (eq b hb),
      fun h => ⟨z,hz,(eq z hz).trans h.symm⟩⟩
  have hlt : ((G.restrict Z).nb x).card ≠ 2 := by have := card_pos.mpr hen; omega
  rw [ite_eq_right hlt] at hf
  rw [he,singleton_union]
  exact ⟨fun h => (mem_insert.mp h).elim hne fun e =>
    (mem_insert.mp e).elim hf.1 (hp.notMem_image x),hf.2⟩

/-- A rooted colouring works against every exterior assignment taking the
value zero at the distinguished exit and top at the other exits. -/
theorem Rooted.onPiece_one (hd : (G.restrict Z).Rooted d u 0) (hc : G.Cubic)
    (hz : Z ⊆ G.verts) (hv : v ∉ Z) (hu : G.nb v ∩ Z = {u})
    (ha : ∀ x ∈ Z, ∀ w ∈ G.nb x \ Z, a w = if w = v then 0 else topHue) :
    G.OnPiece Z d a := by
  let g (t : V) := if t ∈ Z then d t else a t
  have hi : ∀ t ∈ Z, g t = d t := fun _ ht => ite_eq_left ht
  intro x hx
  change (∀ z ∈ G.nb x, g x ≠ g z) ∧ G.Local g x
  have ho (w : V) (hw : w ∈ G.nb x \ Z) : g w = if w = v then 0 else topHue :=
    (ite_eq_right (mem_sdiff.mp hw).2).trans (ha x hx w hw)
  by_cases he : x = u
  · subst x
    have hw : v ∈ G.nb u \ Z := mem_sdiff.mpr ⟨G.symm
      (mem_inter.mp (show u ∈ G.nb v ∩ Z by rw [hu]; exact mem_singleton_self _)).1,hv⟩
    apply supply_front hd.1 hc hi hx hw
    · rw [ho v hw,ite_eq_left rfl]
      exact hd.2.1
    exact fun w hw hn => (ho w hw).trans (ite_eq_right hn)
  have hl := hd.2.2 x (mem_inter.mpr ⟨hz hx,hx⟩) he
  by_cases hs : G.nb x ⊆ Z
  · rw [Local,G.restrict_nb hx,inter_eq_left.mpr hs] at hl
    refine ⟨fun w hw => ?_,?_⟩
    · rw [hi x hx,hi w (hs hw)]
      exact hd.1 (G.restrict_mem.mpr ⟨hx,hw,hs hw⟩)
    rw [Local,hi x hx,image_congr (fun w hw => hi w (hs hw))]
    exact hl
  have top (w : V) (hw : w ∈ G.nb x \ Z) : g w = topHue := by
    rw [ho w hw]
    apply ite_eq_right
    rintro rfl
    exact he (mem_singleton.mp (hu ▸ mem_inter.mpr ⟨G.symm (mem_sdiff.mp hw).1,hx⟩))
  obtain ⟨w,hw,hn⟩ := not_subset.mp hs
  have hw' : w ∈ G.nb x \ Z := mem_sdiff.mpr ⟨hw,hn⟩
  refine supply_front hd.1 hc hi hx hw' ?_ (fun z hz _ => top z hz)
  rw [top w hw']
  apply hl.front_top
  have hlt := card_lt_card (show (G.restrict Z).nb x ⊂ G.nb x from
    ⟨G.restrict_sub Z x,fun e => hn (G.restrict_mem.mp (e hw)).2.2⟩)
  have := G.bound x
  omega

/-- The rest may be any union of exterior components. The residue function
is taken to be the actual sum, so it vanishes at every unused row. -/
theorem Models.supply_rooted (mr : (G.restrict S).Models R f)
    (hc : G.Cubic) (hw : WellFormed R) (hz : Z ⊆ G.verts \ S)
    (hclose : ∀ ⦃x w : V⦄, x ∈ Z → w ∈ G.nb x → w ∉ Z → w ∈ S)
    (hy : y < R.length) (hu : G.nb (f y) ∩ Z = {u}) (hd : (G.restrict Z).Rooted d u 0) :
    ∃ r, G.Supplies Z f R y {d u} r ∧
      ∀ i < R.length, (G.nb (f i) ∩ Z).card = 0 → r i = 0 := by
  have out (i) (hi : i < R.length) : f i ∉ Z :=
    fun h => (mem_sdiff.mp (hz h)).2
      (mem_inter.mp (mr.copy.verts (mem_image_of_mem f (mem_range.mpr hi)))).2
  let tag (w : V) : Hue := if w = f y then 0 else topHue
  have key (i) (hi : i < R.length) : tag (f i) = if i = y then 0 else topHue := by
    have e : f i = f y ↔ i = y :=
      ⟨mr.inj (mem_range.mpr hi) (mem_range.mpr hy),congrArg f⟩
    simp only [tag,e]
  have install (a : V → Hue) (ha : Emits R y (a ∘ f)) : G.OnPiece Z d a := by
    apply hd.onPiece_one hc (hz.trans sdiff_subset) (out y hy) hu
    intro x hx w he
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    obtain ⟨i,hi,rfl,ht⟩ := mr.exit_index hw (hclose hx he hn) (G.symm he)
      (mem_sdiff.mp (hz hx)).2
    exact (ha i hi ht).trans (key i hi).symm
  refine ⟨fun i => ∑ x ∈ G.nb (f i) ∩ Z, (d x).val,
    ⟨d,install,by rw [hu,image_singleton],?_⟩,?_⟩
  · intro i hi _
    refine ⟨?_,rfl⟩
    rw [← key i hi]
    rintro hm
    obtain ⟨x,hx,he⟩ := mem_image.mp hm
    obtain ⟨hx,hz⟩ := mem_inter.mp hx
    have hp := (install tag (fun j hj _ => key j hj) x hz).1 _ (G.symm hx)
    simp only [ite_eq_left hz,ite_eq_right (out i hi)] at hp
    exact hp he
  intro i _ hn
  simp only [card_eq_zero.mp hn,sum_empty]

namespace SplitBad

theorem supply_rooted (b : G.SplitBad S B R) (hc : G.Cubic)
    (mr : (G.restrict S).Models R f) (hy : y < R.length)
    (hu : G.nb (f y) ∩ ((G.verts \ S) \ B) = {u})
    (hd : (G.restrict ((G.verts \ S) \ B)).Rooted d u 0) :
    ∃ r, G.Supplies ((G.verts \ S) \ B) f R y {d u} r ∧
      ∀ i < R.length, (G.nb (f i) ∩ ((G.verts \ S) \ B)).card = 0 → r i = 0 :=
  mr.supply_rooted hc (primary_size R b.primary).1 sdiff_subset
    (fun _ _ => b.rest_exit) hy hu hd

theorem supply (b : G.SplitBad S B R) (h : G.High) (hs : S ⊆ G.verts)
    (mr : (G.restrict S).Models R f) (hb : 4 ≤ G.cross B) (hy : y < R.length)
    (h1 : (G.nb (f y) ∩ ((G.verts \ S) \ B)).card = 1) :
    ∃ x : Hue, (x = 1 ∨ x = topHue) ∧
      ∃ r, G.Supplies ((G.verts \ S) \ B) f R y {x} r ∧
        ∀ i < R.length, (G.nb (f i) ∩ ((G.verts \ S) \ B)).card = 0 → r i = 0 := by
  let Z := (G.verts \ S) \ B
  obtain ⟨u,hu⟩ := card_eq_one.mp h1
  have hf : f y ∈ S := by
    rw [← G.restrict_verts hs,mr.verts]
    exact mem_image_of_mem f (mem_range.mpr hy)
  have hv : f y ∉ Z := fun e => (mem_sdiff.mp (mem_sdiff.mp e).1).2 hf
  have hm : u ∈ G.nb (f y) ∩ Z := by rw [hu]; exact mem_singleton_self _
  obtain ⟨he,hz⟩ := mem_inter.mp hm
  have hdeg : ((G.restrict Z).nb u).card ≤ 2 := by
    have hlt := card_lt_card (show (G.restrict Z).nb u ⊂ G.nb u from
      ⟨G.restrict_sub Z u,fun e => hv (G.restrict_mem.mp (e (G.symm he))).2.2⟩)
    have := G.bound u
    omega
  have hl := (b.rest_linked h hb).liveAll_of_blocks (h.shade b.rest_ssub).live
    u (mem_inter.mpr ⟨G.sub he,hz⟩) hdeg
  obtain ⟨d,hd,hd'⟩ := hl.retarget (p := 0) (q := 1) (by decide) (by decide) (by decide)
  exact ⟨d u,hd'.symm,b.supply_rooted h.cubic mr hy hu hd⟩

end SplitBad
end Chroma.Frame
end

/- SplitSupply4 -/
section
/-! A marked remainder of the four-cycle opening. One finite incoming
colour can be placed against any singleton exit. We retain the same
colouring, up to a permutation, to compare different choices of the exit. -/
namespace Chroma.Frame
open Finset Short

variable {V : Type} [DecidableEq V] {G : Frame V} {S B Z : Finset V}
    {a d : V → Hue} {f : ℕ → V} {i j y : ℕ} {u : V}

/-- An arbitrary number of top-coloured exterior neighbours replace
a mark. -/
theorem Marked.onPiece_top (hd : (G.restrict Z).Marked d) (hc : G.Cubic)
    (hz : Z ⊆ G.verts) (ha : ∀ x ∈ Z, ∀ w ∈ G.nb x \ Z, a w = topHue) :
    G.OnPiece Z d a := by
  let g (v : V) := if v ∈ Z then d v else a v
  have hI : ∀ v ∈ Z, g v = d v := fun _ hv => ite_eq_left hv
  intro x hx
  have hO (w : V) (hw : w ∈ G.nb x) (hn : w ∉ Z) : g w = topHue :=
    (ite_eq_right hn).trans (ha x hx w (mem_sdiff.mpr ⟨hw,hn⟩))
  change (∀ w ∈ G.nb x, g x ≠ g w) ∧ G.Local g x
  constructor
  · intro w hw
    rw [hI x hx]
    by_cases hwz : w ∈ Z
    · rw [hI w hwz]
      exact hd.1 (G.restrict_mem.mpr ⟨hx,hw,hwz⟩)
    rw [hO w hw hwz]
    exact (hd.at_exit hx hw hwz).1
  by_cases hn : G.nb x ⊆ Z
  · have he := hd.2 x (mem_inter.mpr ⟨hz hx,hx⟩)
    rw [G.restrict_nb hx,inter_eq_left.mpr hn] at he
    rw [Local,hI x hx,image_congr (fun w hw => hI w (hn hw))]
    exact he
  obtain ⟨w,hw,hwn⟩ := not_subset.mp hn
  have him : (G.nb x).image g = insert topHue (((G.restrict Z).nb x).image d) := by
    ext t
    rw [mem_insert,mem_image,mem_image]
    constructor
    · rintro ⟨v,hv,rfl⟩
      by_cases hvz : v ∈ Z
      · exact .inr ⟨v,G.restrict_mem.mpr ⟨hx,hv,hvz⟩,(hI v hvz).symm⟩
      exact .inl (hO v hv hvz)
    rintro (rfl|⟨v,hv,rfl⟩)
    · exact ⟨w,hw,hO w hw hwn⟩
    exact ⟨v,(G.restrict_mem.mp hv).2.1,hI v (G.restrict_mem.mp hv).2.2⟩
  rw [Local,ite_eq_left (hc x (hz hx)),him]
  exact (hd.at_exit hx hw hwn).2

namespace SplitBad

private theorem four_open (hi : i < start4.length) (hn : (typed start4 i).card ≠ 3) :
    i = 0 ∨ i ∈ [4,6,7,8] :=
  (show ∀ k < 9, (typed start4 k).card ≠ 3 → k = 0 ∨ k ∈ [4,6,7,8] by decide) i hi hn

private theorem four_slot (hi : i ∈ [4,6,7,8]) : i < start4.length ∧ i ≠ 0 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl <;> decide

private theorem four_out (hs : S ⊆ G.verts) (mr : (G.restrict S).Models start4 f)
    (hi : i < start4.length) : f i ∉ (G.verts \ S) \ B := by
  have hm : f i ∈ S := by
    rw [← G.restrict_verts hs,mr.verts]
    exact mem_image_of_mem f (mem_range.mpr hi)
  exact fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 hm

omit [DecidableEq V] in
private theorem four_marked {e : Equiv.Perm Hue} (he : e topHue = topHue)
    (hd : G.Marked d) : G.Marked (e ∘ d) :=
  ⟨fun _ _ h => e.injective.ne (hd.1 h),
    fun v hv => (show G.Local d v from hd.2 v hv).permute e he⟩

/-- The exceptional input is either absent or incident to just one
vertex. Keep exact sums, including a zero at each unused slot. -/
private theorem four_raw (b : G.SplitBad S B start4) (h : G.High) (hs : S ⊆ G.verts)
    (mr : (G.restrict S).Models start4 f) (hd : (G.restrict ((G.verts \ S) \ B)).Marked d)
    (hy : y < start4.length)
    (hf : ∀ u ∈ G.nb (f y) ∩ ((G.verts \ S) \ B),
      G.nb (f y) ∩ ((G.verts \ S) \ B) = {u} ∧ (G.restrict ((G.verts \ S) \ B)).Front d u 0) :
    G.Supplies ((G.verts \ S) \ B) f start4 y ((G.nb (f y) ∩ ((G.verts \ S) \ B)).image d)
      (fun i => ∑ x ∈ G.nb (f i) ∩ ((G.verts \ S) \ B), (d x).val) := by
  let Z := (G.verts \ S) \ B
  have out (k) (hk : k < start4.length) : f k ∉ Z := four_out hs mr hk
  let tag (w : V) : Hue := if w = f y then 0 else topHue
  have key (k) (hk : k < start4.length) : tag (f k) = if k = y then 0 else topHue := by
    have e : f k = f y ↔ k = y :=
      ⟨mr.inj (mem_range.mpr hk) (mem_range.mpr hy),congrArg f⟩
    simp only [tag,e]
  have install (q : V → Hue) (hq : Emits start4 y (q ∘ f)) : G.OnPiece Z d q := by
    have edge (x : V) (hx : x ∈ Z) (w : V) (hw : w ∈ G.nb x \ Z) : q w = tag w := by
      obtain ⟨hw,hn⟩ := mem_sdiff.mp hw
      obtain ⟨k,hk,rfl,ht⟩ := mr.exit_index (primary_size start4 b.primary).1
        (b.rest_exit hx hw hn) (G.symm hw) (mem_sdiff.mp (mem_sdiff.mp hx).1).2
      exact (hq k hk ht).trans (key k hk).symm
    rcases (G.nb (f y) ∩ Z).eq_empty_or_nonempty with hem | ⟨u,hu⟩
    · apply hd.onPiece_top h.cubic b.rest_ssub.1
      intro x hx w hw
      rw [edge x hx w hw]
      apply ite_eq_right
      rintro rfl
      exact notMem_empty x (hem ▸ mem_inter.mpr ⟨G.symm (mem_sdiff.mp hw).1,hx⟩)
    obtain ⟨h1,hfr⟩ := hf u hu
    have hr : (G.restrict Z).Rooted d u 0 := ⟨hd.1,hfr,fun v hv _ => hd.2 v hv⟩
    exact hr.onPiece_one h.cubic b.rest_ssub.1 (out y hy) h1 edge
  refine ⟨d,install,rfl,?_⟩
  intro k hk _
  refine ⟨?_,rfl⟩
  rw [← key k hk]
  rintro hm
  obtain ⟨x,hx,he⟩ := mem_image.mp hm
  obtain ⟨hx,hz⟩ := mem_inter.mp hx
  change x ∈ Z at hz
  have hp := (install tag (fun t ht _ => key t ht) x hz).1 _ (G.symm hx)
  simp only [ite_eq_left hz,ite_eq_right (out k hk)] at hp
  exact hp he

private theorem four_endpoint (hs : S ⊆ G.verts)
    (mr : (G.restrict S).Models start4 f) (hd : (G.restrict ((G.verts \ S) \ B)).Marked d)
    (hi : i < start4.length) (hu : G.nb (f i) ∩ ((G.verts \ S) \ B) = {u}) :
    d u ≠ topHue ∧ ((G.restrict ((G.verts \ S) \ B)).nb u).card ≤ 2 := by
  let Z := (G.verts \ S) \ B
  have hv : f i ∉ Z := four_out hs mr hi
  have hm : u ∈ G.nb (f i) ∩ Z := by rw [hu]; exact mem_singleton_self _
  obtain ⟨he,hz⟩ := mem_inter.mp hm
  have hlt := card_lt_card (show (G.restrict Z).nb u ⊂ G.nb u from
    ⟨G.restrict_sub Z u,fun e => hv (G.restrict_mem.mp (e (G.symm he))).2.2⟩)
  have := G.bound u
  exact ⟨(hd.at_exit hz (G.symm he) hv).1,by change ((G.restrict Z).nb u).card ≤ 2; omega⟩

private theorem four_at (b : G.SplitBad S B start4) (h : G.High) (hs : S ⊆ G.verts)
    (mr : (G.restrict S).Models start4 f) (hd : (G.restrict ((G.verts \ S) \ B)).Marked d)
    (hi : i ∈ [4,6,7,8]) (hu : G.nb (f i) ∩ ((G.verts \ S) \ B) = {u}) :
    ∃ e : Equiv.Perm Hue, e topHue = topHue ∧ e (d u) = 1 ∧
      G.Supplies ((G.verts \ S) \ B) f start4 i {1}
        (fun k => ∑ x ∈ G.nb (f k) ∩ ((G.verts \ S) \ B), (e (d x)).val) := by
  obtain ⟨hfin,hdeg⟩ := four_endpoint hs mr hd (four_slot hi).1 hu
  obtain ⟨t,ht,hfr⟩ := hd.1.front_finite hfin hdeg
  obtain ⟨e,he,he0,he1⟩ := move_finite_pair (c := 0) (d := 1)
    ht hfin (by decide) (by decide) hfr.1.symm (by decide)
  have hp := hfr.permute e he
  rw [he0] at hp
  have hr := b.four_raw h hs mr (four_marked he hd) (four_slot hi).1 (by
    intro v hv
    rw [hu,mem_singleton] at hv
    subst v
    exact ⟨hu,hp⟩)
  rw [hu,image_singleton,Function.comp_apply,he1] at hr
  exact ⟨e,he,he1,hr⟩

private theorem four_lt {t : Hue} (ht : t ≠ topHue) : t.val < 3 :=
  (show ∀ a : Hue, a ≠ topHue → a.val < 3 by decide) _ ht

private theorem four_ne {t : Hue} {e : Equiv.Perm Hue} (he : e topHue = topHue)
    (ht : t ≠ topHue) (hz : e t ≠ 0) : (e t).val % 3 ≠ 0 := by
  rw [Nat.mod_eq_of_lt (four_lt (show e t ≠ topHue from he ▸ e.injective.ne ht))]
  exact fun h => hz (Fin.ext h)

/-- If the exits of j and 0 have the same hue, normalize at j.
Otherwise their normalized hues at i remain distinct. -/
theorem supply4_one (b : G.SplitBad S B start4) (h : G.High) (hs : S ⊆ G.verts)
    (mr : (G.restrict S).Models start4 f) (hd : (G.restrict ((G.verts \ S) \ B)).Filled)
    (hc : ∀ k ∈ [4,6,7,8], (G.nb (f k) ∩ ((G.verts \ S) \ B)).card = 1)
    (h0 : (G.nb (f 0) ∩ ((G.verts \ S) \ B)).card = 1) {i j : ℕ}
    (hi : i ∈ [4,6,7,8]) (hj : j ∈ [4,6,7,8]) (hne : i ≠ j) :
    ∃ y ∈ [i,j], ∃ r, G.Supplies ((G.verts \ S) \ B) f start4 y {1} r ∧
      ∃ k ∈ [0,4,6,7,8], k ≠ y ∧ r k % 3 ≠ 0 := by
  obtain ⟨d,hd⟩ := hd
  obtain ⟨v,hv⟩ := card_eq_one.mp (hc j hj)
  obtain ⟨w,hw⟩ := card_eq_one.mp h0
  by_cases hsame : d v = d w
  · obtain ⟨e,_,he1,hr⟩ := b.four_at h hs mr hd hj hv
    refine ⟨j,by simp,_,hr,0,by decide,(four_slot hj).2.symm,?_⟩
    rw [hw,sum_singleton,← hsame,he1]
    decide
  obtain ⟨u,hu⟩ := card_eq_one.mp (hc i hi)
  obtain ⟨e,he,_,hr⟩ := b.four_at h hs mr hd hi hu
  refine ⟨i,by simp,_,hr,?_⟩
  by_cases hzero : e (d w) = 0
  · refine ⟨j,List.mem_cons_of_mem _ hj,hne.symm,?_⟩
    rw [hv,sum_singleton]
    exact four_ne he (four_endpoint hs mr hd (four_slot hj).1 hv).1
      (fun heq => hsame (e.injective (heq.trans hzero.symm)))
  refine ⟨0,by decide,(four_slot hi).2.symm,?_⟩
  rw [hw,sum_singleton]
  exact four_ne he (four_endpoint hs mr hd (by decide) hw).1 hzero

private theorem four_adjust {r q : ℕ → ℕ} {z : Finset Hue}
    (hr : G.Supplies Z f start4 y z r)
    (he : ∀ k, k = 0 ∨ k ∈ [4,6,7,8] → r k = q k) :
    G.Supplies Z f start4 y z q := by
  obtain ⟨d,hi,hz,hs⟩ := hr
  refine ⟨d,hi,hz,fun k hk hn => ?_⟩
  rw [← he k (four_open hk hn)]
  exact hs k hk hn

private theorem four_empty (b : G.SplitBad S B start4) (h : G.High) (hs : S ⊆ G.verts)
    (mr : (G.restrict S).Models start4 f) (hd : (G.restrict ((G.verts \ S) \ B)).Marked d)
    (hz : G.nb (f 0) ∩ ((G.verts \ S) \ B) = ∅) :
    G.Supplies ((G.verts \ S) \ B) f start4 0 ∅
      (fun k => ∑ x ∈ G.nb (f k) ∩ ((G.verts \ S) \ B), (d x).val) := by
  have hr := b.four_raw (y := 0) h hs mr hd (by decide) (by
    intro v hv
    rw [hz] at hv
    exact (notMem_empty v hv).elim)
  rwa [hz,image_empty] at hr

/-- When slot zero is absent, rotate the three finite hues simultaneously.
If all four hues agree, use slot seven with the common hue normalized to one. -/
theorem supply4_zero (b : G.SplitBad S B start4) (h : G.High) (hs : S ⊆ G.verts)
    (mr : (G.restrict S).Models start4 f) (hd : (G.restrict ((G.verts \ S) \ B)).Filled)
    (hc : ∀ k ∈ [4,6,7,8], (G.nb (f k) ∩ ((G.verts \ S) \ B)).card = 1)
    (h0 : (G.nb (f 0) ∩ ((G.verts \ S) \ B)).card = 0) :
    (∃ r : ℕ → ℕ, r 0 = 0 ∧
      (∃ i ∈ [4,6,7,8], ∃ j ∈ [4,6,7,8], r i % 3 ≠ r j % 3) ∧
      G.Supplies ((G.verts \ S) \ B) f start4 0 ∅ r ∧
      G.Supplies ((G.verts \ S) \ B) f start4 0 ∅
        (fun i => if i = 0 then 0 else (r i + 1) % 3)) ∨
      G.Supplies ((G.verts \ S) \ B) f start4 7 {1}
        (fun i => if i = 0 then 0 else 1) := by
  obtain ⟨d,hd⟩ := hd
  have hz := card_eq_zero.mp h0
  have each (k : ℕ) : ∃ v, k ∈ [4,6,7,8] → G.nb (f k) ∩ ((G.verts \ S) \ B) = {v} := by
    by_cases hk : k ∈ [4,6,7,8]
    · obtain ⟨v,hv⟩ := card_eq_one.mp (hc k hk)
      exact ⟨v,fun _ => hv⟩
    exact ⟨f k,fun h => (hk h).elim⟩
  choose u hu using each
  have h7 : 7 ∈ [4,6,7,8] := by decide
  have hfin (k : ℕ) (hk : k ∈ [4,6,7,8]) : d (u k) ≠ topHue :=
    (four_endpoint hs mr hd (four_slot hk).1 (hu k hk)).1
  by_cases hsame : ∀ k ∈ [4,6,7,8], d (u k) = d (u 7)
  · right
    obtain ⟨e,_,he1,hr⟩ := b.four_at h hs mr hd h7 (hu 7 h7)
    apply four_adjust hr
    rintro k (rfl|hk)
    · rw [hz,sum_empty,ite_eq_left rfl]
    rw [hu k hk,sum_singleton,hsame k hk,he1,ite_eq_right (four_slot hk).2]
    rfl
  left
  push Not at hsame
  obtain ⟨i,hi,hne⟩ := hsame
  let r (k) := ∑ x ∈ G.nb (f k) ∩ ((G.verts \ S) \ B), (d x).val
  have hr (k : ℕ) (hk : k ∈ [4,6,7,8]) : r k = (d (u k)).val := by
    simp only [r,hu k hk,sum_singleton]
  refine ⟨r,by simp only [r,hz,sum_empty],⟨i,hi,7,h7,?_⟩,b.four_empty h hs mr hd hz,?_⟩
  · rw [hr i hi,hr 7 h7,Nat.mod_eq_of_lt (four_lt (hfin i hi)),
      Nat.mod_eq_of_lt (four_lt (hfin 7 h7))]
    exact fun he => hne (Fin.ext he)
  let e : Equiv.Perm Hue := (Equiv.swap 0 1).trans (Equiv.swap 0 2)
  have he : e topHue = topHue := by decide +revert
  have hrot : ∀ t : Hue, t ≠ topHue → (e t).val = (t.val + 1) % 3 := by decide +revert
  apply four_adjust (b.four_empty h hs mr (four_marked he hd) hz)
  rintro k (rfl|hk)
  · rw [hz,sum_empty,ite_eq_left rfl]
  rw [hu k hk,sum_singleton,Function.comp_apply,ite_eq_right (four_slot hk).2,hr k hk]
  exact hrot _ (hfin k hk)

end SplitBad
end Chroma.Frame
end

/- SplitSupply5 -/
section
/-! Rooted colourings on the five-mark component opposite a four-mark one.
An index with no advertised colouring has just one exit and is unique. -/

namespace Chroma.Frame.SplitBad
open Finset Short

variable {V : Type} [DecidableEq V] {G : Frame V} {S B : Finset V}
  {s : Table} {f g : ℕ → V} {k : ℕ}

private def trial (t : Table) (a : ℕ) (c : ℕ → Hue) : Prop :=
  ∀ i < t.length, c i ∉ (typed t i).image c ∧
    if i = a then c i ≠ 0 ∧
      if (typed t i).card = 2 then (insert 0 ((typed t i).image c)).card = 2
      else c i ≠ topHue ∧ (insert 0 (insert topHue ((typed t i).image c))).card = 2
    else if (typed t i).card = 3 then ((typed t i).image c).card = 2
      else c i ≠ topHue ∧ (insert topHue ((typed t i).image c)).card = 2

private instance (t : Table) (a : ℕ) (c : ℕ → Hue) : Decidable (trial t a c) := by
  unfold trial
  infer_instance

private theorem trial_rooted (m : G.Models s g) (hw : WellFormed s)
    (hk : k < s.length) {c : ℕ → Hue} (hc : trial s k c) :
    ∃ d, G.Rooted d (g k) 0 ∧ ∀ i < s.length, d (g i) = c i := by
  classical
  let d := c ∘ Function.invFunOn g (↑(range s.length) : Set ℕ)
  have col (i) (hi : i < s.length) : d (g i) = c i :=
    congrArg c (m.inj.leftInvOn_invFunOn (mem_range.mpr hi))
  have row (i) (hi : i < s.length) :
      d (g i) ∉ (G.nb (g i)).image d ∧
        if i = k then G.Front d (g i) 0 else G.Local d (g i) := by
    have seen : (G.nb (g i)).image d = (typed s i).image c := by
      rw [m.nb i hi,image_image]
      exact image_congr fun j hj => col j (mem_range.mp (hw i hi hj))
    rw [Front,Local,col i hi,seen,m.nb i hi,m.copy.card hi hw]
    exact hc i hi
  have idx (x) (hx : x ∈ G.verts) : ∃ i < s.length, g i = x := by
    rw [m.verts] at hx
    obtain ⟨i,hi,e⟩ := mem_image.mp hx
    exact ⟨i,mem_range.mp hi,e⟩
  refine ⟨d,⟨?_,by simpa only [ite_true] using (row k hk).2,?_⟩,col⟩
  · intro x y he eq
    obtain ⟨i,hi,rfl⟩ := idx x (G.src he)
    exact (row i hi).1 (mem_image.mpr ⟨y,he,eq.symm⟩)
  intro x hx hn
  obtain ⟨i,hi,rfl⟩ := idx x hx
  simpa only [ite_eq_right (show i ≠ k from fun e => hn (congrArg g e))] using (row i hi).2

/-- Two bits per vertex in the order of the forest table. -/
private def sample (t : Table) (a : ℕ) : ℕ → Hue :=
  pickHue ((if t = Forest.w5_0 then [83,92,308,212,788]
    else if t = Forest.w5_1 then [13379,13388,7220,7364]
    else [213,789,533]).getD a 0)

private theorem five_trials : ∀ t ∈ Forest.b5, ∀ a < t.length, (typed t a).card ≠ 3 →
    (a = 4 ∧ t = Forest.w5_1 ∧ (typed t a).card = 2) ∨
    (trial t a (sample t a) ∧
      (sample t a a = topHue ∨ ∀ i < t.length, (typed t i).card ≠ 3 → sample t a i = 1)) := by
  decide +kernel

private theorem white_supply (b : G.SplitBad S B start4) (hc : G.Cubic)
    (hs : S ⊆ G.verts) (mr : (G.restrict S).Models start4 f)
    (h1 : ∀ i ∈ [0,4,6,7,8], (G.nb (f i) ∩ ((G.verts \ S) \ B)).card = 1)
    (m : (G.restrict ((G.verts \ S) \ B)).Models s g) (hw : WellFormed s)
    {y : ℕ} (hy : y < start4.length) (hu : G.nb (f y) ∩ ((G.verts \ S) \ B) = {g k})
    {d : V → Hue} (hd : (G.restrict ((G.verts \ S) \ B)).Rooted d (g k) 0)
    (hk : d (g k) = 1) (hh : ∀ i < s.length, (typed s i).card ≠ 3 → d (g i) = 1) :
    G.Supplies ((G.verts \ S) \ B) f start4 y {1} (fun _ => 1) := by
  let Z := (G.verts \ S) \ B
  have out (i) (hi : i < start4.length) : f i ∉ Z := by
    have hv : f i ∈ S := by
      rw [← G.restrict_verts hs,mr.verts]
      exact mem_image_of_mem f (mem_range.mpr hi)
    exact fun hz => (mem_sdiff.mp (mem_sdiff.mp hz).1).2 hv
  refine ⟨d,?_,by rw [hu,image_singleton,hk],?_⟩
  · intro a ha
    apply hd.onPiece_one hc b.rest_ssub.1 (out _ hy) hu
    intro x hx w he
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    obtain ⟨i,hi,rfl,ht⟩ := mr.exit_index (primary_size _ b.primary).1
      (b.rest_exit hx he hn) (G.symm he) (mem_sdiff.mp (mem_sdiff.mp hx).1).2
    have e : f i = f y ↔ i = y :=
      ⟨mr.inj (mem_range.mpr hi) (mem_range.mpr hy),congrArg f⟩
    simp only [e]
    exact ha i hi ht
  intro i hi ht
  have hi' := (by decide : ∀ j < start4.length,
      (typed start4 j).card ≠ 3 → j ∈ [0,4,6,7,8]) i hi ht
  obtain ⟨x,hx⟩ := card_eq_one.mp (h1 i hi')
  have hm : x ∈ G.nb (f i) ∩ Z := by rw [hx]; exact mem_singleton_self _
  obtain ⟨he,hz⟩ := mem_inter.mp hm
  obtain ⟨j,hj,rfl,ht'⟩ := m.exit_index hw hz (G.symm he) (out _ hi)
  rw [hx,image_singleton,sum_singleton,hh j hj ht']
  exact ⟨by split <;> decide,rfl⟩

/-- Of two proposed single exits at least one returns top, or else every
exit returns one. This includes repeated contacts on the remaining shore. -/
theorem supply5 (b : G.SplitBad S B start4) (h : G.High) (hs : S ⊆ G.verts)
    (mr : (G.restrict S).Models start4 f) (hb : G.cross B = 4)
    (hz : ¬ (G.restrict ((G.verts \ S) \ B)).Filled)
    (h1 : ∀ i ∈ [0,4,6,7,8], (G.nb (f i) ∩ ((G.verts \ S) \ B)).card = 1)
    {i j : ℕ} (hi : i ∈ [4,6,7,8]) (hj : j ∈ [4,6,7,8]) (hne : i ≠ j) :
    ∃ y ∈ [i,j],
      (∃ r, G.Supplies ((G.verts \ S) \ B) f start4 y {topHue} r) ∨
      G.Supplies ((G.verts \ S) \ B) f start4 y {1} (fun _ => 1) := by
  let Z := (G.verts \ S) \ B
  have h5 : G.cross Z = 5 := by
    have hd : G.cross B + G.cross Z = 9 := b.sum
    omega
  obtain ⟨t,ht,g,m⟩ := b.rest_forests h hb.ge hz (fun e => absurd e (by decide))
  rw [h5] at ht
  have hw := forest_wf (by decide : 5 ≤ 10) ht
  have lt (y) (hy : y ∈ [4,6,7,8]) : y < start4.length :=
    (by decide : ∀ a ∈ [4,6,7,8], a < start4.length) y hy
  let works (y : ℕ) := (∃ r, G.Supplies Z f start4 y {topHue} r) ∨
    G.Supplies Z f start4 y {1} (fun _ => 1)
  have choice (y) (hy : y ∈ [4,6,7,8]) : works y ∨ G.nb (g 4) \ Z = {f y} := by
    have hlt := lt y hy
    have hout : f y ∉ Z := fun e => (mem_sdiff.mp (mem_sdiff.mp e).1).2
      (mem_inter.mp (mr.copy.verts (mem_image_of_mem f (mem_range.mpr hlt)))).2
    obtain ⟨u,hu⟩ := card_eq_one.mp (h1 y (List.mem_cons_of_mem _ hy))
    have hm : u ∈ G.nb (f y) ∩ Z := by rw [hu]; exact mem_singleton_self _
    obtain ⟨he,hu'⟩ := mem_inter.mp hm
    obtain ⟨k,hk,rfl,hmark⟩ := m.exit_index hw hu' (G.symm he) hout
    rcases five_trials t ht k hk hmark with ⟨rfl,_,h2⟩|⟨htest,hue⟩
    · right
      symm
      refine eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨G.symm he,hout⟩)) ?_
      have hd : (G.nb (g 4) \ Z).card + (typed t 4).card = 3 := m.far_count h.cubic hw hk
      rw [card_singleton]
      omega
    obtain ⟨d,hd,hcol⟩ := trial_rooted m hw hk htest
    left
    rcases hue with ht|ha
    · obtain ⟨r,hr,_⟩ := b.supply_rooted h.cubic mr hlt hu hd
      rw [hcol k hk,ht] at hr
      exact .inl ⟨r,hr⟩
    exact .inr (white_supply b h.cubic hs mr h1 m hw hlt hu hd
      ((hcol k hk).trans (ha k hk hmark)) (fun a h' h'' => (hcol a h').trans (ha a h' h'')))
  rcases choice i hi with ho|ei
  · exact ⟨i,List.mem_cons_self,ho⟩
  rcases choice j hj with ho|ej
  · exact ⟨j,List.mem_cons_of_mem _ List.mem_cons_self,ho⟩
  have e : f i = f j := singleton_inj.mp (ei.symm.trans ej)
  exact (hne (mr.inj (mem_range.mpr (lt i hi)) (mem_range.mpr (lt j hj)) e)).elim

end Chroma.Frame.SplitBad
end

/- WideSites -/
section
namespace Chroma.Survey
open TriWord OS

variable {V : Type} [DecidableEq V] {G : Frame V} {n : ℕ} {v : ℕ → V}
  {s : Script} {b : Bool} {x y : Name}

private theorem promoted (k : Role) (b : Bool) :
    let c := (Name.promote ⟨0,k⟩ b).kind
    c.height = k.height ∧
    (c = .pent → b = false ∧ k = .pent) ∧
    (c = .tip → k = .tip) ∧ (c = .tail → k = .tail) := by
  cases b <;> cases k <;> decide

theorem wide_height (n : ℕ) (b : Bool) (x : Name) : (wide n b x).height = x.height :=
  (promoted x.kind b).1

theorem wide_mid (h : (wide n b x).kind = .mid) : x.height = 2 := by
  rw [← wide_height n b x, Name.height, h]
  rfl

theorem wide_notify (hh : Notify (wide n b x).kind = true) : x.flame := by
  simp only [Notify,decide_eq_true_eq] at hh
  rw [Name.flame,Notify,decide_eq_true_eq]
  exact hh.imp (promoted x.kind b).2.2.1 (promoted x.kind b).2.2.2

private theorem fromLetter (d : Letter) (k : Role) :
    k ∈ namesAt d → (k = .pent → d = .f) ∧ (k = .tip → d = .t) ∧
      (k = .tail → d = .r) ∧ (3 ≤ k.height → 2 ≤ d.depth) := by
  cases d <;> cases k <;> decide

theorem Fixed.root_lt (hx : Fixed s x) (P : Plan G n v s) : x.root < n :=
  hx.1.trans_eq P.total

theorem Fixed.pent (hx : Fixed s x) (h : x.kind = .pent) : role s x.root = .f :=
  (fromLetter _ _ hx.2).1 h

theorem Fixed.tip (hx : Fixed s x) (h : x.kind = .tip) : role s x.root = .t :=
  (fromLetter _ _ hx.2).2.1 h

theorem Fixed.tail (hx : Fixed s x) (h : x.kind = .tail) : role s x.root = .r :=
  (fromLetter _ _ hx.2).2.2.1 h

theorem Fixed.deep (hx : Fixed s x) (h : 3 ≤ x.height) : 2 ≤ (role s x.root).depth :=
  (fromLetter _ _ hx.2).2.2.2 h

private theorem inRegular (d : Letter) (k : Role) (hd : d ≠ .s ∧ d ≠ .r)
    (h : k ∈ namesAt d) : Role.allowed false (Name.promote ⟨0,k⟩ false).kind := by
  cases d <;> simp [namesAt] at h hd <;> subst k <;> unfold Role.allowed <;> decide

theorem wide_uniform (F : Family G n v s b) (hx : Fixed s x) : Uniform b (wide n b x) := by
  cases b with
  | false =>
    change Layout G n v s at F
    exact inRegular _ _ (F.regular.excludes _) hx.2
  | true =>
    change Role.allowed true (Name.promote ⟨0,x.kind⟩ true).kind
    cases x.kind <;> unfold Role.allowed <;> decide

theorem wide_root_ne (P : Plan G n v s) (hx : Fixed s x) (hy : Fixed s y)
    (hne : x.root ≠ y.root) : (wide n b x).root ≠ (wide n b y).root := by
  have hi := hx.root_lt P
  have hj := hy.root_lt P
  change roll n x.root ≠ roll n y.root
  unfold roll
  split_ifs <;> omega

/-- A five-place block ends before the last triangle block. -/
theorem wide_pent (F : Family G n v s b) (hx : Fixed s x) (hp : (wide n b x).kind = .pent) :
    x.kind = .pent ∧ 2 ≤ x.root ∧ x.root+1 < n := by
  obtain ⟨rfl,hk⟩ := (promoted x.kind b).2.1 hp
  change Layout G n v s at F
  have hf := hx.pent hk
  have hl := (role_five hf).1
  refine ⟨hk,by omega,?_⟩
  have hi := hx.1.trans_eq F.total
  have ht := F.total
  obtain ⟨a,p,hs,hp⟩ := F.last
  have hw : 2 ≤ (script [p]).length ∧ (script [p]).length ≤ 4 := by
    rcases hp with rfl|rfl|rfl <;> decide
  rw [hs,Special.cat_length] at ht
  by_contra! hn
  rw [hs,Special.cat_right _ (by omega)] at hf
  have := (role_five hf).1
  omega

theorem wide_tip (hx : Fixed s x) (ht : (wide n b x).kind = .tip) :
    x.kind = .tip ∧ 1 ≤ x.root := by
  have hc := (promoted x.kind b).2.2.1 ht
  exact ⟨hc,(role_tip (hx.tip hc)).1⟩

private theorem tip_local (p : Part) : ∀ i < p.width, p.letters.getD i .i = .t →
    1 ≤ i ∧ p.letters.getD (i-1) .i = .hook := by
  cases p <;> decide

/-- The alternative root of a tip is the unmarked first corner of the same part. -/
theorem wide_tip_clear (hx : Fixed s x) (hy : Fixed s y) (ht : (wide n b x).kind = .tip) :
    x.root-1 ≠ y.root := by
  have h := hx.tip (wide_tip hx ht).1
  obtain ⟨k,hk,hz⟩ := Zone.cover hx.1
  obtain ⟨i,hi,he⟩ : ∃ i < (partAt s k).width, x.root = offset s k+i := by
    unfold Zone at hz
    exact ⟨x.root-offset s k,by omega,by omega⟩
  rw [he,Zone.letter hk hi] at h
  obtain ⟨hp,hh⟩ := tip_local _ _ hi h
  intro eq
  have hm := hy.2
  rw [show y.root = offset s k + (i-1) by omega,Zone.letter hk (by omega),hh] at hm
  exact List.not_mem_nil hm

theorem wide_tail (F : Family G n v s b) (hx : Fixed s x) (ht : (wide n b x).kind = .tail) :
    b = true ∧ x.kind = .tail := by
  have hc := (promoted x.kind b).2.2.2 ht
  cases b with
  | true => exact ⟨rfl,hc⟩
  | false =>
    change Layout G n v s at F
    exact ((F.regular.excludes _).2 (hx.tail hc)).elim

theorem wide_unique (P : Plan G n v s) (F : Family G n v s b) (hx : Fixed s x) (hy : Fixed s y)
    (htx : (wide n b x).kind = .tail) (hty : (wide n b y).kind = .tail) :
    x.root = y.root := by
  obtain ⟨rfl,hcx⟩ := wide_tail F hx htx
  have hcy := (wide_tail F hy hty).2
  change Special.Shape n s at F
  exact F.unique _ (hx.root_lt P) _ (hy.root_lt P) (hx.tail hcx) (hy.tail hcy)

private theorem pent_gap {i j : ℕ} (hi : role s i = .f) (hj : role s j = .f) (hij : i < j) :
    i+4 < j := by
  by_contra! h
  have he := (role_five hj).2 i h hij
  rw [hi] at he
  exact (show ¬ Letter.f.depth ≤ 1 by decide) he

/-- The positional restriction in Fit survives the cut at the last triangle edge. -/
theorem wide_sites (P : Plan G n v s) (F : Family G n v s b) (hn : limit b ≤ n)
    (hx : Fixed s x) (hy : Fixed s y) (hne : x.root ≠ y.root) :
    let X := wide n b x
    let Y := wide n b y
    let g := Nat.dist X.root Y.root
    if b then (3 ≤ X.height → 3 ≤ Y.height → g = 2 ∨ 13 ≤ g)
    else (X.kind = .pent → Y.kind = .pent → g ≠ 2) := by
  cases b with
  | true =>
    change Special.Shape n s at F
    change 15 ≤ n at hn
    change 3 ≤ (wide n true x).height → 3 ≤ (wide n true y).height →
      Nat.dist (roll n x.root) (roll n y.root) = 2 ∨
      13 ≤ Nat.dist (roll n x.root) (roll n y.root)
    rw [wide_height,wide_height]
    intro ax ay
    have hi := hx.root_lt P
    have hj := hy.root_lt P
    have h := F.two _ hi _ hj hne (hx.deep ax) (hy.deep ay)
    unfold Nat.dist roll
    split_ifs <;> omega
  | false =>
    change (wide n false x).kind = .pent → (wide n false y).kind = .pent →
      Nat.dist (roll n x.root) (roll n y.root) ≠ 2
    intro ax ay
    obtain ⟨cx,_,lx⟩ := wide_pent F hx ax
    obtain ⟨cy,_,ly⟩ := wide_pent F hy ay
    simp only [roll,ite_eq_left lx,ite_eq_left ly,Nat.dist]
    rcases lt_or_gt_of_ne hne with h|h
    · have := pent_gap (hx.pent cx) (hy.pent cy) h
      omega
    have := pent_gap (hy.pent cy) (hx.pent cx) h
    omega

end Chroma.Survey
end

/- FarLive -/
section
namespace Chroma.Survey.Far
open Contact

variable {B : Book} {K : Name → Prop} {P : Accept} {R : Rules} {k q : ℕ}
  {e : ℕ → ℕ} {f : Columns} {m : ℕ → Mark}

theorem initialLive (h : Scan K P k q e f) (hw : Written B.T k e f m) (hk : k ≤ 7) :
    Live B.T k m 0 (Seven.seed B.T) := by
  intro j _ hj
  have he := h.width j hj
  have hm := (hw.shows j hj).1
  have hb := Nat.mul_le_mul_right B.T.n (show 2*(j-0)+(m j).w+1 ≤ 14 by omega)
  rw [Nat.succ_mul] at hb
  have ha := hw.first j hj
  have hz := hw.last j hj
  simp only [Seven.seed,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  constructor <;> omega

private theorem clip_hit (hc : Covers B K P R) {i j r d : ℕ}
    (hi : i < B.T.n) (hj : j < B.T.n) (hr : r ≤ 8)
    (h : P (B.T.read i) (B.T.read j) r false)
    (hd : R.Ten (B.T.read i) (B.T.read j) r → R.m ≤ d) :
    (clip B i r d).testBit j = true := by
  have hp := hc.pair.step _ hi _ hj _ hr false h
  unfold clip
  dsimp only
  split
  next hlt =>
    have hz : (B.ten i r).testBit j = false := by
      apply Bool.eq_false_iff.mpr
      intro hh
      exact (not_le.mpr hlt) (hc.bound.trans (hd (hc.ten _ hi _ hj _ hr hh)))
    rw [Nat.testBit_and,Nat.testBit_xor,hp,hz]
    rfl
  exact hp

private theorem belt_hit (hc : Covers B K P R) (h : Scan K P k q e f) (he : Extra R k q e f)
    (hk : k ≤ 7) (hq : q ≤ 7) (h3 : q ≠ 3)
    {i j u v x y : ℕ} (hi : i < k) (hj : j < k) (hij : i < j)
    (hu : u ≤ e i) (hv : v ≤ e j) (hx : x < B.T.n) (hy : y < B.T.n)
    (ha : B.T.read x = f i u) (hb : B.T.read y = f j v) :
    (belt B q (e i) x).testBit ((2*(j-(i+1))+e j)*B.T.n+y) = true := by
  have hwi := h.width i hi
  have hwj := h.width j hj
  have hp := h.path i hi j hj hij u hu v hv
  rw [← ha,← hb] at hp
  let l := 2*(j-(i+1))+e j
  have hl : l < 12 := by unfold l; omega
  have hm : l/2+1 = j-i := by unfold l; omega
  have hn : l % 2 = e j := by unfold l; omega
  rw [belt]
  split
  next h0 =>
    subst q
    apply joinBits_bit hl
    dsimp only
    rw [hm,hn,Nat.testBit_shiftLeft,Bool.and_eq_true]
    refine ⟨decide_eq_true (Nat.le_add_right _ _),?_⟩
    rw [Nat.add_sub_cancel_left,← Nat.add_assoc]
    exact hc.pair.step _ hx _ hy _ (by omega) _ hp.1
  next hne =>
    have hd := he.arc hne i hi j hj hij u hu v hv
    rw [← ha,← hb] at hd
    rw [beq_eq_false_iff_ne.mpr h3] at hp
    apply joinBits_bit hl
    dsimp only
    rw [hm,hn,Nat.testBit_shiftLeft,Bool.and_eq_true]
    refine ⟨decide_eq_true (Nat.le_add_right _ _),?_⟩
    rw [Nat.add_sub_cancel_left,Nat.testBit_and,Bool.and_eq_true,show q-(j-i) = q+i-j by omega,
      ← Nat.add_assoc,← Nat.add_assoc]
    exact ⟨clip_hit hc hx hy (by omega) hp.1 hd.1,
      clip_hit hc hx hy (by omega) (hp.2 hne) hd.2⟩

theorem nextLive (hc : Covers B K P R) (h : Scan K P k q e f)
    (he : Extra R k q e f) (hw : Written B.T k e f m)
    (hk : k ≤ 7) (hq : q ≤ 7) (h3 : q ≠ 3) {i s : ℕ} (hi : i < k) (hs : Live B.T k m i s) :
    Live B.T k m (i+1) (Far.next B q s (m i)) := by
  intro j hij hj
  obtain ⟨ei,ai,bi⟩ := hw.shows i hi
  obtain ⟨ej,aj,bj⟩ := hw.shows j hj
  have old (x : ℕ) : 2*B.T.n + ((2*(j-(i+1))+(m j).w)*B.T.n+x) =
      (2*(j-i)+(m j).w)*B.T.n+x := by
    rw [← Nat.add_assoc,← Nat.add_mul,show 2 + (2*(j-(i+1))+(m j).w) = 2*(j-i)+(m j).w by omega]
  obtain ⟨hs1,hs2⟩ := hs j (by omega) hj
  have keep (x t : ℕ) (ht : t ≤ e j) (hx : x < B.T.n) (hr : B.T.read x = f j t)
      (hl : s.testBit ((2*(j-i)+(m j).w)*B.T.n+x) = true) :
      (Far.next B q s (m i)).testBit ((2*(j-(i+1))+(m j).w)*B.T.n+x) = true := by
    rw [Far.next,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight,old]
    refine ⟨hl,?_⟩
    rw [force_eq,force_eq,ei,ej,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨belt_hit hc h he hk hq h3 hi hj hij (Nat.zero_le _) ht (hw.first i hi) hx ai hr,
      belt_hit hc h he hk hq h3 hi hj hij le_rfl ht (hw.last i hi) hx bi hr⟩
  exact ⟨keep _ _ (Nat.zero_le _) (hw.first j hj) aj hs1,keep _ _ le_rfl (hw.last j hj) bj hs2⟩

end Chroma.Survey.Far
end

/- FarSeats -/
section
namespace Chroma.Survey.Far
open Contact

variable {B : Book} {K : Name → Prop} {P : Accept} {R : Rules} {k q : ℕ}
  {e : ℕ → ℕ} {f : Columns} {m : ℕ → Mark} {i j l : ℕ}

/-- An oriented choice of one endpoint, with the other retained for the
third-mark constraint. At a direct column the two indices coincide. -/
private def Order (x : Mark) (a b : ℕ) : Prop :=
  (x.a = a ∧ x.b = b) ∨ (x.b = a ∧ x.a = b)

private theorem slots (hw : Written B.T k e f m) (hi : i < k) {a b : ℕ}
    (ho : Order (m i) a b) : a < B.T.n ∧ b < B.T.n ∧
      ∃ u ≤ e i, ∃ v ≤ e i, B.T.read a = f i u ∧ B.T.read b = f i v ∧
        (e i = 1 → v ≠ u) := by
  obtain ⟨_,ha,hb⟩ := hw.shows i hi
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨hw.first _ hi,hw.last _ hi,0,Nat.zero_le _,_,le_rfl,ha,hb,by omega⟩
  exact ⟨hw.last _ hi,hw.first _ hi,_,le_rfl,0,Nat.zero_le _,hb,ha,by omega⟩

theorem noFork (he : Extra R k q e f) (hw : Written B.T k e f m)
    (hj : j < k) (hij : i < j) : equalFork (m i) (m j) = false := by
  have hi := hij.trans hj
  obtain ⟨wi,ai,bi⟩ := hw.shows i hi
  obtain ⟨wj,aj,bj⟩ := hw.shows j hj
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [equalFork,wi,wj,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  obtain ⟨⟨hw1,hw2⟩,h⟩ := h
  apply he.forks i hi j hj hij hw1 hw2
  rw [hw1] at bi
  rw [hw2] at bj
  rw [Match,← ai,← bi,← aj,← bj]
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact .inl ⟨congrArg _ h1,congrArg _ h2⟩
  · exact .inr ⟨congrArg _ h1,congrArg _ h2⟩

private theorem noVeto (hc : Covers B K P R) (h : Scan K P k q e f)
    (he : Extra R k q e f) (hw : Written B.T k e f m) (hk : k ≤ 7)
    (hj : j < k) (hij : i < j) {a b c d : ℕ}
    (ho : Order (m i) a c) (ho' : Order (m j) b d) :
    veto B (j-i+(m i).w+(m j).w) (m i).w (m j).w a b c d = false := by
  have hi := hij.trans hj
  obtain ⟨ha,hc',u,hu,w,hw',ea,ec,hwu⟩ := slots hw hi ho
  obtain ⟨hb,hd,v,hv,z,hz,eb,ed,hzv⟩ := slots hw hj ho'
  have hm := h.width i hi
  have hn := h.width j hj
  have hr : j-i+e i+e j ≤ 8 := by omega
  apply Bool.eq_false_iff.mpr
  intro hh
  simp only [veto,(hw.shows i hi).1,(hw.shows j hj).1,
    Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hh
  have ht := he.third i hi j hj hij u hu v hv
  rw [← ea,← eb] at ht
  rcases hh with ⟨hw1,hb'⟩|⟨hw2,hb'⟩
  · have hit := ht i hi w hw' (fun _ => hwu hw1) (fun h' => (hij.ne h').elim)
    rw [← ec,show offset e i j i = 0 by simp [offset]] at hit
    exact hit (hc.block _ ha _ hb _ hr 0 (by decide) _ hc' hb')
  · have hit := ht j hj z hz (fun h' => (hij.ne h'.symm).elim) (fun _ => hzv hw2)
    rw [← ed,show offset e i j j = 0 by simp [offset]] at hit
    exact hit (hc.block _ ha _ hb _ hr 0 (by decide) _ hd hb')

theorem noMates (hc : Covers B K P R) (h : Scan K P k q e f)
    (he : Extra R k q e f) (hw : Written B.T k e f m) (hk : k ≤ 7)
    (hj : j < k) (hij : i < j) : mates B (m i) (m j) (j-i) = false := by
  have choose := @noVeto B K P R k q e f m i j hc h he hw hk hj hij
  have xy (m : Mark) : Order m m.a m.b := .inl ⟨rfl,rfl⟩
  have yx (m : Mark) : Order m m.b m.a := .inr ⟨rfl,rfl⟩
  simp only [mates,choose (xy _) (xy _),choose (xy _) (yx _),
    choose (yx _) (xy _),choose (yx _) (yx _),Bool.or_false,Bool.and_false]

private def InMark (m : Mark) (a : ℕ) : Prop := m.a = a ∨ m.b = a

private theorem occur (hw : Written B.T k e f m) (hi : i < k)
    {a : ℕ} (hs : InMark (m i) a) : a < B.T.n ∧ ∃ u ≤ e i, B.T.read a = f i u := by
  rcases hs with rfl|rfl
  · exact ⟨hw.first _ hi,0,Nat.zero_le _,(hw.shows _ hi).2.1⟩
  · exact ⟨hw.last _ hi,_,le_rfl,(hw.shows _ hi).2.2⟩

private theorem pick {x : Mark} {s : ℕ} (h : s.testBit x.a || s.testBit x.b) :
    ∃ i, InMark x i ∧ s.testBit i = true := by
  rw [Bool.or_eq_true] at h
  rcases h with h|h
  · exact ⟨_,.inl rfl,h⟩
  · exact ⟨_,.inr rfl,h⟩

theorem noBlock (hc : Covers B K P R) (h : Scan K P k q e f)
    (he : Extra R k q e f) (hw : Written B.T k e f m) (hk : k ≤ 7)
    (hj : j < k) (hij : i < j) (hl : l < k) (hli : l ≠ i) (hlj : l ≠ j) :
    blocked B (m i) (m j) (m l) (j-i) (offset e i j l) = false := by
  have hi := hij.trans hj
  have hm := h.width i hi
  have hn := h.width j hj
  have hr : j-i+e i+e j ≤ 8 := by omega
  rw [blocked]
  split
  next hd =>
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨c,hc',hz⟩ := pick hh
    obtain ⟨ch,w,hw',ec⟩ := occur hw hl hc'
    have miss (a b : ℕ) (ma : InMark (m i) a) (mb : InMark (m j) b) :
        (B.block a b (j-i+e i+e j) (offset e i j l)).testBit c ≠ true := by
      obtain ⟨ha,u,hu,ea⟩ := occur hw hi ma
      obtain ⟨hb,v,hv,eb⟩ := occur hw hj mb
      have ht := he.third i hi j hj hij u hu v hv l hl w hw'
        (fun h' => (hli h').elim) (fun h' => (hlj h').elim)
      rw [← ea,← eb,← ec] at ht
      exact fun h' => ht (hc.block _ ha _ hb _ hr _ (by omega) _ ch h')
    simp only [(hw.shows i hi).1,(hw.shows j hj).1,Nat.testBit_or,Bool.or_eq_true] at hz
    rcases hz with ((h'|h')|h')|h'
    · exact miss _ _ (.inl rfl) (.inl rfl) h'
    · exact miss _ _ (.inl rfl) (.inr rfl) h'
    · exact miss _ _ (.inr rfl) (.inl rfl) h'
    · exact miss _ _ (.inr rfl) (.inr rfl) h'
  rfl

theorem noBrief (hc : Covers B K P R) (h : Scan K P k q e f)
    (hw : Written B.T k e f m) (hk : k ≤ 7) (hj : j < k) (hij : i < j)
    (ht : ∀ u ≤ e i, ∀ v ≤ e j, ¬ R.Short (f i u) (f j v) (j-i+e i+e j)) :
    brief B (m i) (m j) (j-i) = false := by
  have hi := hij.trans hj
  have hm := h.width i hi
  have hn := h.width j hj
  apply Bool.eq_false_iff.mpr
  intro hh
  obtain ⟨b,hb',hz⟩ := pick hh
  obtain ⟨hb,v,hv,eb⟩ := occur hw hj hb'
  have miss (a : ℕ) (ma : InMark (m i) a) :
      (B.short a (j-i+e i+e j)).testBit b ≠ true := by
    obtain ⟨ha,u,hu,ea⟩ := occur hw hi ma
    have hit := ht u hu v hv
    rw [← ea,← eb] at hit
    exact fun h' => hit (hc.short _ ha _ hb _ (by omega) h')
  simp only [(hw.shows i hi).1,(hw.shows j hj).1,Nat.testBit_or,Bool.or_eq_true] at hz
  rcases hz with h'|h'
  · exact miss _ (.inl rfl) h'
  · exact miss _ (.inr rfl) h'

end Chroma.Survey.Far
end

/- FarScan -/
section
namespace Chroma.Survey.Far
open Contact

variable {B : Book} {K : Name → Prop} {P : Accept} {R : Rules} {k q : ℕ}
  {e : ℕ → ℕ} {f : Columns} {m : ℕ → Mark} {i j l : ℕ} {a b c : Name}

private theorem twinOfEcho (hw : Written B.T k e f m) (hi : i < k) (hj : j < k)
    (h : echoPair (m i) (m j) = true) : Twin e f i j := by
  obtain ⟨wi,ai,_⟩ := hw.shows i hi
  obtain ⟨wj,aj,_⟩ := hw.shows j hj
  simp only [echoPair,wi,wj,Bool.and_eq_true,beq_iff_eq] at h
  rw [Twin,← ai,← aj]
  exact ⟨h.1.1,h.1.2,congrArg _ h.2⟩

private theorem noBad (hc : Covers B K P R) (h : Scan K P k q e f)
    (he : Extra R k q e f) (hw : Written B.T k e f m)
    (hk : k ≤ 7) (hq : q = 0) (hl : l < k) (hij : i < j) (hjl : j < l) :
    bad B (m i) (m j) (m l) (j-i) (l-j) = false := by
  have hj := hjl.trans hl
  have hi := hij.trans hj
  have hil := hij.trans hjl
  have h₁ := noBlock hc h he hw hk hl hil hj hij.ne.symm hjl.ne
  have h₂ := noBlock hc h he hw hk hj hij hl hil.ne.symm hjl.ne.symm
  have h₃ := noBlock hc h he hw hk hl hjl hi hij.ne hil.ne
  rw [show offset e i l j = e j by unfold offset; split <;> omega] at h₁
  rw [show offset e i j l = l-j+e l by unfold offset; split <;> omega] at h₂
  rw [show offset e j l i = j-i+e i by unfold offset; split <;> omega] at h₃
  rw [bad,show j-i+(l-j) = l-i by omega,(hw.shows _ hj).1,
    (hw.shows _ hl).1,(hw.shows _ hi).1,h₁,h₂,h₃]
  apply Bool.eq_false_iff.mpr
  intro ht
  simp only [Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ht
  rcases ht with ⟨⟨hd,hp⟩,hb⟩ | ⟨⟨hd,hp⟩,hb⟩
  · have ht := twinOfEcho hw hi hj hp
    have ht' : j = i+1 := by omega
    subst j
    revert hb
    rw [noBrief hc h hw hk hl hjl (by
      intro u hu v hv
      rw [show u = 0 by have := ht.2.1; omega,ht.2.1,Nat.add_zero]
      exact he.left hq i hi l hl hjl ht v hv)]
    decide
  · have ht := twinOfEcho hw hj hl hp
    have ht' : l = j+1 := by omega
    subst l
    revert hb
    rw [noBrief hc h hw hk hj hij (by
      intro u hu v hv
      rw [show v = 0 by have := ht.1; omega,ht.1,Nat.add_zero]
      exact he.right hq i hi j hl hij ht u hu)]
    decide

private def trail (m : ℕ → Mark) : ℕ → List Mark
  | 0 => []
  | j+1 => m j :: trail m j

private theorem noTriples (hc : Covers B K P R) (h : Scan K P k q e f)
    (he : Extra R k q e f) (hw : Written B.T k e f m)
    (hk : k ≤ 7) (hq : q = 0) (hl : l < k) (hjl : j < l) (hij : i ≤ j) :
    triples B (m j) (m l) (l-j) (j+1-i) (trail m i) = false := by
  induction i with
  | zero => rw [trail,triples]
  | succ i ih =>
    rw [trail,triples,show j+1-(i+1) = j-i by omega,
      noBad hc h he hw hk hq hl hij hjl,show j-i+1 = j+1-i by omega,ih (by omega)]
    rfl

private theorem noReject (hc : Covers B K P R) (h : Scan K P k q e f)
    (he : Extra R k q e f) (hw : Written B.T k e f m)
    (hk : k ≤ 7) (hl : l < k) (hjl : j ≤ l) :
    reject B q (m l) (l+1-j) (trail m j) = false := by
  induction j with
  | zero => rw [trail,reject]
  | succ j ih =>
    have hn : (q == 0 && triples B (m j) (m l) (l-j) 1 (trail m j)) = false := by
      by_cases hq : q = 0
      · have ht := noTriples hc h he hw hk hq hl hjl (le_refl j)
        rw [show j+1-j = 1 by omega] at ht
        rw [ht,Bool.and_false]
      · rw [beq_eq_false_iff_ne.mpr hq,Bool.false_and]
    rw [trail,reject,show l+1-(j+1) = l-j by omega,
      noFork he hw hl hjl,noMates hc h he hw hk hl hjl,hn,
      show l-j+1 = l+1-j by omega,ih (by omega)]
    rfl

private theorem run (hc : Covers B K P R) (h : Scan K P k q e f)
    (he : Extra R k q e f) (hw : Written B.T k e f m)
    (hk : k ≤ 7) (hq : q ≤ 7) (h3 : q ≠ 3) {n s : ℕ} (hi : i+n = k)
    (hs : Live B.T k m i s) (ht : scan B q n (trail m i) s = true) : False := by
  induction n generalizing i s with
  | zero => rw [scan] at ht; contradiction
  | succ n ih =>
    have hi' : i < k := by omega
    have hn := noReject hc h he hw hk hi' le_rfl
    rw [show i+1-i = 1 by omega] at hn
    rw [scan] at ht
    have hu := List.all_eq_true.mp ht _ (next_mark hc.pair.sixth h hw hi' hs)
    rw [hn,Bool.false_or] at hu
    exact ih (i := i+1) (by omega) (nextLive hc h he hw hk hq h3 hi' hs) hu

theorem checked (hc : Covers B K P R) (hk : k ≤ 7) (hq : q ≤ 7) (h3 : q ≠ 3)
    (ht : test B k q = true) (h : Scan K P k q e f) (he : Extra R k q e f) : False := by
  obtain ⟨m,hw⟩ := write_marks hc.pair.sixth h
  exact run hc h he hw hk hq h3 (Nat.zero_add k) (initialLive h hw hk) ht

private theorem parts (ht : pass B = true) :
    noSingle B.T = true ∧ Seven.test B.T 3 3 = true ∧ test B 4 5 = true ∧
      test B 6 7 = true ∧ test B 7 0 = true := by
  simpa only [pass,Bool.and_eq_true] using ht

theorem single (hc : Covers B K P R) (ht : pass B = true) : ¬ Single K P a b c :=
  Contact.single hc.pair.sixth (parts ht).1

theorem mem_edges (hc : Covers B K P R) (h : Scan K P 2 3 e f) :
    ∃ p ∈ edges B.T, Shows B.T p.1 e f 0 ∧ Shows B.T p.2 e f 1 :=
  Seven.mem_edges hc.pair h

theorem triple (hc : Covers B K P R) (ht : pass B = true) : ¬ Scan K P 3 3 e f := by
  intro h
  obtain ⟨i,hi,_⟩ := Seven.checked hc.pair (by decide) (by decide) (parts ht).2.1 h
  omega

theorem four (hc : Covers B K P R) (ht : pass B = true)
    (h : Scan K P 4 5 e f) (he : Extra R 4 5 e f) : False :=
  checked hc (by decide) (by decide) (by decide) (parts ht).2.2.1 h he

theorem six (hc : Covers B K P R) (ht : pass B = true)
    (h : Scan K P 6 7 e f) (he : Extra R 6 7 e f) : False :=
  checked hc (by decide) (by decide) (by decide) (parts ht).2.2.2.1 h he

theorem seven (hc : Covers B K P R) (ht : pass B = true)
    (h : Scan K P 7 0 e f) (he : Extra R 7 0 e f) : False :=
  checked hc (by decide) (by decide) (by decide) (parts ht).2.2.2.2 h he

end Chroma.Survey.Far
end

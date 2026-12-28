import Conjectures.ArxivProblems.FourHomogeneous.Part04
import Conjectures.ArxivProblems.FourHomogeneous.Part07
import Conjectures.ArxivProblems.FourHomogeneous.Part15
import Conjectures.ArxivProblems.FourHomogeneous.Part17
import Conjectures.ArxivProblems.FourHomogeneous.Part22
import Conjectures.ArxivProblems.FourHomogeneous.Part25
import Conjectures.ArxivProblems.FourHomogeneous.Part26
import Conjectures.ArxivProblems.FourHomogeneous.Part27
import Conjectures.ArxivProblems.FourHomogeneous.Part28

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- OSLong -/
section
namespace Chroma.OS
open Chroma.Frame Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes} {D : Finset V}
  {x y : V} {l : List V} {f : ℕ → V} {s : Source}

private theorem long_region (h : LargeBad R) (p : G.Arm x y l) (hl : 2 ≤ l.length) :
    R.Region {x,y} := by
  refine ⟨.inl ⟨x,y,l,rfl,p,hl,h.simple⟩,
    insert_subset p.left_joint (singleton_subset_iff.mpr p.right_joint),?_,?_,
    ⟨x,mem_insert_self _ _,y,by simp,l,p,by omega⟩,
    R.core_residue_arm h.simple h.stable p,R.canFill_long h.simple p hl⟩
  · rw [card_pair p.ne]; decide
  rw [R.crossing_arm h.simple p]; decide

theorem large_source {g : Core} (hf : R.core.Models g.table f)
    (h : ∀ s ∈ g.sources, s.vertices ⊆ range g.table.length ∧ 2 < s.vertices.card)
    (hx : s ∈ g.sources) (he : D = s.vertices.image f) : 2 < D.card := by
  obtain ⟨hs,hn⟩ := h _ hx
  rw [he,card_image_of_injOn (hf.inj.mono (coe_subset.mpr hs))]
  exact hn

private theorem first_pair (hx : s ∈ ringCore0.sources) (he : D = s.vertices.image f) :
    D = {f 3,f 4} := by
  have eq : s = ⟨{3,4},64,[]⟩ := List.mem_singleton.mp hx
  rw [eq] at he
  change D = ({3,4} : Finset ℕ).image f at he
  rwa [image_insert,image_singleton] at he

private theorem first_valid : exactEdges ringCore0 = true := by decide +kernel

/-- Reclassifying at any long arm shows that both endpoints lie off all
triangles. This property does not depend on the chosen numbering. -/
private theorem long_clean (h : LargeBad R) (kc : G.Below) (hr : RingRemainders R)
    (p : G.Arm x y l) (hl : 2 ≤ l.length) :
    ∀ v ∈ ({x,y} : Finset V), ∀ a ∈ R.core.nb v, ∀ b ∈ R.core.nb v, b ∉ R.core.nb a := by
  have hd := long_region h p hl
  obtain ⟨g,hg,f,hf,s,hx,he⟩ := hd.os_class h kc (hr _ hd)
  rcases census hg with rfl|⟨hc,_⟩
  · have w : Indexed R ringCore0 f := ⟨hf,first_valid⟩
    intro v hv
    rw [first_pair hx he,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact w.isolated (v := 3) (by decide +kernel)
    exact w.isolated (v := 4) (by decide +kernel)
  have := large_source hf hc hx he
  rw [card_pair p.ne] at this
  omega

private theorem unique_pair :
    ∀ (i : ℕ) (hi : i < ringCore0.edges.length),
      cleanHub ringCore0 ringCore0.edges[i].1 = true →
      cleanHub ringCore0 ringCore0.edges[i].2 = true → i = 6 := by decide +kernel

private theorem short_else (h : LargeBad R) (kc : G.Below) (hr : RingRemainders R)
    (w : Indexed R ringCore0 f) {i : ℕ} (hi : i < ringCore0.edges.length) (hne : i ≠ 6)
    (p : G.Arm (f ringCore0.edges[i].1) (f ringCore0.edges[i].2) l) : l.length ≤ 1 := by
  by_contra! hn
  have hc := long_clean h kc hr p hn
  obtain ⟨ha,hb⟩ := (of_decide_eq_true w.valid).2 _ (List.getElem_mem hi)
  have free (v : ℕ) (hv : v < ringCore0.table.length)
      (e : f v ∈ ({f ringCore0.edges[i].1,f ringCore0.edges[i].2} : Finset V)) :
      cleanHub ringCore0 v = true := by
    refine decide_eq_true ⟨hv,?_⟩
    intro a h₁ b h₂ e'
    have h₃ := mem_range.mp (w.well _ hv h₁)
    have ht := hc _ e
    rw [w.model.nb _ hv] at ht
    exact ht _ (mem_image_of_mem f h₁) _ (mem_image_of_mem f h₂)
      (by rw [w.model.nb _ h₃]; exact mem_image_of_mem f e')
  exact hne (unique_pair i hi (free _ ha (by simp))
    (free _ (mem_range.mp (w.well _ ha hb)) (by simp)))

private theorem long_six (h : LargeBad R) (hd : R.Region D) (he : D = {f 3,f 4})
    (p : G.Arm (f 3) (f 4) l) : 2 ≤ l.length := by
  have h2 : D.card = 2 := by rw [he,card_pair p.ne]
  rcases hd.shape with ⟨x,y,u,hu,q,hl,_⟩|⟨_,h'|h'⟩
  · have hx : x ∈ ({f 3,f 4} : Finset V) := by rw [← he,hu]; simp
    have hy : y ∈ ({f 3,f 4} : Finset V) := by rw [← he,hu]; simp
    rw [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact (q.ne rfl).elim
    · rwa [R.arm_unique h.simple p q]
    · rwa [R.arm_unique h.simple p q.reverse,List.length_reverse]
    exact (q.ne rfl).elim
  · have := h'.card; omega
  have := h'.card; omega

private theorem first_test :
    testLaws ringCore0 {3,4} ⟨0,[],64,[11,3584]⟩ 64 [75898883,701942099] = true := by
  decide +kernel

theorem first_weigh (h : LargeBad R) (kc : G.Below) (b : G.BelowLarge) (hr : RingRemainders R)
    (hd : R.Region D) (hf : R.core.Models ringCore0.table f)
    (hx : s ∈ ringCore0.sources) (he : D = s.vertices.image f) :
    ∃ m, Possible ringCore0 laws0 m ∧ Measures G ringCore0 f m 64 := by
  have w : Indexed R ringCore0 f := ⟨hf,first_valid⟩
  have eq := first_pair hx he
  have bound (i : ℕ) (hi : i < ringCore0.edges.length) (l : List V)
      (p : G.Arm (f ringCore0.edges[i].1) (f ringCore0.edges[i].2) l) :
      if (64 : ℕ).testBit i then l.length = 2 else l.length ≤ 1 := by
    simp only [show (64:ℕ) = 2^6 by decide,Nat.testBit_two_pow,decide_eq_true_eq]
    split
    · next h6 =>
      subst i
      exact le_antisymm (h.short_arm b p) (long_six h hd eq p)
    next h6 => exact short_else h kc hr w hi (Ne.symm h6) p
  obtain ⟨m,hm,ht,ha⟩ := w.weigh bound
  refine ⟨m,⟨hm,⟨⟨{3,4},64,[]⟩,List.mem_singleton_self _,by simp⟩,?_⟩,ha⟩
  intro r he'
  have er : r = ⟨0,[],64,[11,3584]⟩ := List.mem_singleton.mp he'
  subst r
  have hd' : R.Region (({3,4} : Finset ℕ).image f) := by
    rwa [image_insert,image_singleton,← eq]
  exact .inr (testLaws_sound first_test hf ha ht hd' h kc (hr _ hd'))

end Chroma.OS
end

/- SeatRows -/
section
namespace Chroma.Frame.Routes
open Finset PortAtlas
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {D T : Finset V} {B : (R.remainder D).Branches (R.zone T)}
  {l : Plan} {u d y : ℕ → V} {s : Table} {f : ℕ → V} {p : List ℕ}

theorem slot_numbers (hd : R.Region D) (h : LargeBad R)
    (ht : (R.skeleton D).Block T) (hn : 1 < T.card)
    (m : (G.restrict (R.zone T)).Models s f)
    (hp : p.toFinset = R.portIndices T s f) (hl : p.length = R.crossing T) :
    Numbers (G.cutTips (R.zone T)) (R.crossing T) (fun i => f (p.getD i 0)) := by
  have he : (range (R.crossing T)).image (fun i => f (p.getD i 0)) =
      (G.cutTips (R.zone T)) := by
    rw [← R.ports_eq_cutTips (hd.shore h ht).1.1,← R.portIndices_image (hd.shore h ht).1.1 m,← hp]
    ext z
    rw [mem_image,mem_image]
    constructor
    · rintro ⟨i,hi,rfl⟩
      have hh : i < p.length := hl.symm ▸ mem_range.mp hi
      exact ⟨p[i],List.mem_toFinset.mpr (List.getElem_mem hh),by simp [List.getD,hh]⟩
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hw)
      exact ⟨i,mem_range.mpr (hl ▸ hi),by simp [List.getD,hi]⟩
  refine ⟨he,card_image_iff.mp ?_⟩
  rw [he,G.cutTips_card (fun _ => hd.zone_exit_le h ht hn),
    R.zone_cross (hd.shore h ht).1.1,card_range]

namespace Seat
variable (hs : R.Seat D T B l u d y)
include hs

theorem root_mem {j : ℕ} (hj : j < l.roots.length) :
    u (l.atRoot j) ∈ (R.remainder D).cutTips (R.zone T) := by
  rw [← hs.roots.1]
  exact mem_image_of_mem (u ∘ l.atRoot) (mem_range.mpr hj)

theorem tip_mem {j : ℕ} (hj : j < l.r) :
    u j ∈ G.cutTips (R.zone T) := by
  rw [← hs.tips.1]
  exact mem_image_of_mem _ (mem_range.mpr hj)

theorem tuning (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (ht : (R.skeleton D).Block T) (hr : ¬ (G.restrict (R.zone T)).OddRing) :
    ∃ C A f, Tuning B l u C A f := by
  obtain ⟨C,A,f,he⟩ := hd.flexible_branches h kc ht hr B
  exact ⟨fun j => C (u (l.atRoot j)),fun j => A (u (l.atRoot j)),
    fun j => f (u (l.atRoot j)),fun j hj => he _ (hs.root_mem hj)⟩

theorem direct_edge {i : ℕ} (hi : i < l.b) (hl : l.atSlot i < l.r) :
    d (i/2) ∈ G.nb (u (l.atSlot i)) ∧ d (i/2) ∈ D := by
  obtain ⟨_,ho⟩ := hs.order
  obtain ⟨hx,hy⟩ := ho.edge i (hs.size ▸ hi)
  exact ⟨hs.direct i hi hl ▸ G.symm (mem_sdiff.mp hy).1,hx⟩

theorem active_index (hd : R.Region D) (h : LargeBad R)
    (ht : (R.skeleton D).Block T) (hn : 1 < T.card)
    {i k : ℕ} (hi : i < l.b) (hle : l.atSlot i < l.r) :
    l.atSlot i ∈ l.active k ↔ i / 2 = k := by
  rw [Plan.active_iff_slot]
  refine ⟨?_,fun e => ⟨i,hi,e,rfl,hle⟩⟩
  rintro ⟨j,hj,hk,eq,_⟩
  have he (a : ℕ) (ha : a < l.b) (e : l.atSlot a = l.atSlot i) :
      d (a/2) ∈ G.nb (u (l.atSlot i)) \ R.zone T := by
    obtain ⟨hg,hm⟩ := hs.direct_edge ha (e.symm ▸ hle)
    rw [e] at hg
    exact mem_sdiff.mpr ⟨hg,fun hz => (mem_sdiff.mp
      (R.zone_sub_residue hd.sub (ht.2.1.trans inter_subset_right) hz)).2 (R.zone_in hm)⟩
  have hx := (G.mem_cutTips.mp (hs.tip_mem hle)).1
  have hv := card_le_one_iff.mp (hd.zone_exit_le h ht hn hx) (he i hi rfl) (he j hj eq)
  obtain ⟨_,ho⟩ := hs.order
  have hy : y i = y j := by rw [hs.direct i hi hle,hs.direct j hj (eq.symm ▸ hle),eq]
  exact congrArg (fun v : ℕ => v/2) (ho.uniq i (hs.size ▸ hi) j (hs.size ▸ hj) hv hy) |>.trans hk

theorem root_not_active (hd : R.Region D) (h : LargeBad R)
    (ht : (R.skeleton D).Block T) (hn : 1 < T.card) (k : ℕ) {j : ℕ} (hj : j < l.roots.length) :
    l.atRoot j ∉ l.active k := by
  rw [Plan.active_iff_slot]
  rintro ⟨i,hi,_,he,hl⟩
  obtain ⟨ha,hb⟩ := hs.direct_edge hi (he.symm ▸ hl)
  rw [he] at ha
  have tip := hs.root_mem hj
  have hsub : u (l.atRoot j) ∈ R.zone T :=
    ((R.remainder D).mem_cutTips.mp tip).1
  obtain ⟨z,hz⟩ := ((R.remainder D).mem_cutTips.mp tip).2
  obtain ⟨hz,ho⟩ := mem_sdiff.mp hz
  obtain ⟨_,hz,hm⟩ := G.restrict_mem.mp hz
  have hs' : d (i/2) ∉ R.zone T := fun hx =>
    (mem_sdiff.mp (R.zone_sub_residue hd.sub (ht.2.1.trans inter_subset_right) hx)).2 (R.zone_in hb)
  have eq := card_le_one_iff.mp (hd.zone_exit_le h ht hn hsub)
    (mem_sdiff.mpr ⟨hz,ho⟩) (mem_sdiff.mpr ⟨ha,hs'⟩)
  exact (mem_sdiff.mp hm).2 (eq.symm ▸ R.zone_in hb)

end Seat
end Chroma.Frame.Routes
end

/- SeatConcert -/
section
namespace Chroma.Frame.Routes
open Finset PortAtlas
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {D T : Finset V} {B : (R.remainder D).Branches (R.zone T)}
  {l : Plan} {u d y : ℕ → V} {s : Table} {f : ℕ → V} {p : List ℕ}
  {C A : ℕ → V → Hue} {F : ℕ → Hue}

def DiskGoal (R : G.Routes) (D : Finset V) (l : Plan) (d y : ℕ → V) (m : ℕ) : Prop :=
  ∀ k, ∀ t ∈ diskRows l.b k, t.marks.testBit m = true →
    ∀ z : ℕ → Hue, Ready l.b k t z →
      ∃ g, (∀ i < l.b, g (d (i/2)) = outColor k (i/2)) ∧
        ∀ q : V → Hue, (∀ i < l.b, q (y i) = z i) → G.OnPiece (R.zone D) g q

namespace Seat
variable (seat : R.Seat D T B l u d y)
include seat

theorem take_disk (hd : R.Region D) (h : LargeBad R) (bl : G.BelowLarge) :
    ∃ m < (marks l.b).length, G.MarksAt l.b d m ∧ R.DiskGoal D l d y m := by
  obtain ⟨label,hs⟩ := seat.order
  simp only [DiskGoal, seat.size]
  exact hd.disk_uniform h bl hs

theorem both_finite (hw : Tuning B l u C A F) (i : ℕ) (hi : i < l.b)
    (he : l.r ≤ l.atSlot i) :
    C (l.atSlot i - l.r) (y i) ≠ topHue ∧ A (l.atSlot i - l.r) (y i) ≠ topHue ∧
      C (l.atSlot i - l.r) (y i) ≠ A (l.atSlot i - l.r) (y i) := by
  obtain ⟨_,ho⟩ := seat.order
  have hb : l.atSlot i - l.r < l.roots.length := by have := seat.bound i hi; omega
  obtain ⟨hx,hy⟩ := seat.via i hi he
  obtain ⟨hd,hz⟩ := ho.edge i (seat.size ▸ hi)
  apply (hw _ hb).tips _ _ hy
  exact G.mem_cutTips.mpr ⟨hx,_,mem_sdiff.mpr ⟨G.symm (mem_sdiff.mp hz).1,
    Region.branch_avoids B (seat.root_mem hb) hd⟩⟩

theorem finish (hd : R.Region D) (h : LargeBad R) (ht : (R.skeleton D).Block T)
    (hn : 1 < T.card) (model : (G.restrict (R.zone T)).Models s f) (hs : WellFormed s)
    (hp : p.toFinset = R.portIndices T s f) (nd : p.Nodup) (hlen : p.length = l.r)
    (hu : ∀ i, u i = f (p.getD i 0)) (hw : Tuning B l u C A F)
    {ws : List Ink} (ink : ws.all (Ink.check s) = true)
    {m : ℕ} (disk : R.DiskGoal D l d y m) (win : l.Success p ws m) : G.Filled := by
  let w := fun i => C (l.atSlot i - l.r) (y i)
  let x := fun i => A (l.atSlot i - l.r) (y i)
  obtain ⟨k,_,ha,hgo⟩ := win
  obtain ⟨z,_,hz,t,ht',hm,e,he,hee,ready⟩ :=
    hgo F w x (fun j hj => (hw j hj).ban) (seat.both_finite hw)
  obtain ⟨c,hc,hq⟩ := hd.draw_plan h ht hn model hs hp nd hlen ink hz
  obtain ⟨g,hg,hp'⟩ := disk k t ht' hm _ ready
  have hc' (j : ℕ) (hj : j < l.r) : c (u j) = l.port k z j ∧
      c (u j) ≠ if j ∈ l.active k then 0 else topHue := by
    have hb : j < p.length := hlen.symm ▸ hj
    rw [hu,List.getD,List.getElem?_eq_getElem hb,Option.getD_some]
    exact ⟨Plan.port_eq (hc _ hb).1 (hc _ hb).2,(hc _ hb).2⟩
  suffices H : R.Concert D T B l u d y C A F c g e from H.filled seat hw
  refine ⟨fun j hj => (he j hj).1,?_,?_,?_,?_⟩
  · intro j hj
    obtain ⟨hv,hv'⟩ := hc' _ (seat.root_lt j hj)
    rw [ite_eq_right (seat.root_not_active hd h ht hn k hj)] at hv'
    exact ⟨hv',by rw [hv]; exact (he j hj).2.symm⟩
  · intro i hi hb hc0
    have hi' : i/2 = k := by
      by_contra heq
      rw [hg i hi,outColor,ite_eq_right heq] at hc0
      contradiction
    refine ⟨?_,?_⟩
    · rw [hg i hi,outColor,ite_eq_left hi']
      exact (hee i hi hb hi').symm
    intro j hj hb' _ hne
    have hj' : j/2 ≠ k := fun heq => hne (Plan.active_unique ha heq hi' hb' hb)
    rw [hg j hj,outColor,ite_eq_right hj']
  · intro q qr qd
    apply hq q
    intro j hj v hv
    have hj' : j < l.r := hlen ▸ hj
    have hu' : u j = f p[j] := by rw [hu]; simp [List.getD,hj]
    rw [← hu'] at hv
    rcases seat.hits j hj' v hv with ⟨i,hi,rfl,rfl⟩|⟨i,hi,rfl,rfl⟩
    · rw [ite_eq_right (seat.root_not_active hd h ht hn k hi)]
      exact qr i hi
    · simp only [qd i hi hj',hg i hi,outColor,seat.active_index hd h ht hn hi hj']
  intro q hq
  apply hp' q
  intro i hi
  rw [hq i hi, Plan.read]
  split
  next hm => exact (hc' _ hm).1
  rfl
end Seat
end Chroma.Frame.Routes
end

/- OSActual -/
section
namespace Chroma.OS
open Chroma.Frame Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes} {D : Finset V}
  {g : Core} {s : Source} {f : ℕ → V}

/-- Every classified region determines a listed core equipped with
lengths and satisfying the opening rules for that core. -/
theorem actual (h : LargeBad R) (kc : G.Below) (b : G.BelowLarge)
    (hr : ∀ Z, R.Region Z → ∀ T, (R.skeleton Z).Block T → 1 < T.card →
        (G.restrict (R.zone T)).OddRing)
    (hd : R.Region D) (hg : g ∈ ringCores) (hf : R.core.Models g.table f)
    (hx : s ∈ g.sources) (he : D = s.vertices.image f) :
    ∃ m t rs, (g,t,rs) ∈ ruleBook ∧ Possible g rs m ∧
      ∀ (i : ℕ) (hi : i < g.edges.length), ∃ l,
        G.Arm (f g.edges[i].1) (f g.edges[i].2) l ∧ l.length = armLength m t i := by
  rcases census hg with rfl|⟨hn,rs,hb,hc⟩
  · obtain ⟨m,hp,ha⟩ := first_weigh h kc b hr hd hf hx he
    exact ⟨m,64,laws0,List.mem_cons_self ..,hp,ha⟩
  have hD := large_source hf hn hx he
  have hs : G.ShortArms := by
    rcases hd.shape with ⟨x,y,l,hd,p,_⟩|⟨hs,_⟩
    · rw [hd,card_pair p.ne] at hD
      omega
    exact hs
  have w : Indexed R g f := ⟨hf,hc.1⟩
  obtain ⟨m,hm,_,ha⟩ := w.weigh (t := 0) (fun i hi l p => by simpa using hs p)
  exact ⟨m,0,rs,hb,⟨hm,⟨s,hx,source_short h hd hs hg hf hx he ha⟩,
    fun _ he' => hc.holds h kc hr hs hf ha he'⟩,ha⟩

end Chroma.OS
end

/- OSResolved -/
section
namespace Chroma.OS
open Chroma.Frame Finset

/-- If all nonsingleton blocks left by every admissible opening expand
to odd rings, one of the certified colorings fills the original frame. -/
theorem resolved {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
    (h : LargeBad R) (kc : G.Below) (b : G.BelowLarge)
    (hr : ∀ D, R.Region D → ∀ T, (R.skeleton D).Block T → 1 < T.card →
        (G.restrict (R.zone T)).OddRing) : False := by
  obtain ⟨D,hd⟩ := h.region
  obtain ⟨g,hg,f,hf,s,hx,he⟩ := hd.os_class h kc (hr D hd)
  obtain ⟨m,t,rs,hb,hp,ha⟩ := actual h kc b hr hd hg hf hx he
  exact h.bad (filled_of_possible hb hp h.linked h.size h.joints h.simple hf ha)

end Chroma.OS
end

/- KCLast -/
section
/-! Final alternatives for a non-circular block. -/
namespace Chroma.Frame
open Finset PortAtlas
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {D T : Finset V}

def ShowPlans : Prop :=
  ∀ {l : Plan} {p : List ℕ} {ws : List Ink} {m r d : ℕ},
    l.Win p ws m → l ∈ plans r d → l.Success p ws m

def ShowBare (V : Type) [DecidableEq V] : Prop :=
  ∀ {G : Frame V} {R : G.Routes} {D T : Finset V}
      {B : (R.remainder D).Branches (R.zone T)}
      {l : Plan} {F d y : ℕ → V} {C A : ℕ → V → Hue} {f : ℕ → Hue} {m : ℕ},
    let u := fun j => F ([2,3,4,5].getD j 0)
    R.Region D → LargeBad R → (R.skeleton D).Block T → 1 < T.card →
    (G.restrict (R.zone T)).Models specT2x2 F →
    R.Seat D T B l u d y → Routes.Tuning B l u C A f →
    G.MarksAt l.b d m → (l,m) ∈ barePlans →
    ∃ c g e, R.Concert D T B l u d y C A f c g e

theorem Routes.Region.odd_node (hd : R.Region D) (h : LargeBad R)
    (kc : G.Below) (b : G.BelowLarge) (ht : (R.skeleton D).Block T) (hn : 1 < T.card)
    (ok : ShowPlans) (last : ShowBare V) :
    (G.restrict (R.zone T)).OddRing := by
  by_contra hr
  obtain ⟨t,hm,a,ha,F,p,model,hp,hidx,nd,len⟩ := hd.zone_atlas h kc b ht hn hr
  have eq : (if R.crossing D = 4 then 2 else 1) = t := by
    rcases hm with ⟨rfl,_,he,_⟩|⟨rfl,_,_,_,hm|hm⟩
    · rw [ite_eq_left he]
    · rw [hm.cross]; decide
    · rw [hm.cross]; decide
  obtain ⟨ws,hw,ink⟩ := chart_of_diagram ha
  obtain ⟨B⟩ := hd.branches h kc ht hn
  have h4 := hd.four_of_nonring h kc b ht hn hr
  have num := slot_numbers hd h ht hn model hidx len
  obtain ⟨l,hl,d,y,seat⟩ := hd.seat h kc ht hn hr h4 B num
  rw [eq] at hl
  obtain ⟨C,A,f,tune⟩ := seat.tuning hd h kc ht hr
  obtain ⟨m,hm,marksHere,work⟩ := seat.take_disk hd h b
  rcases win_or_bare hw hp hl hm with hw' | ⟨_,_,rfl,rfl,hb⟩
  · exact h.bad (seat.finish hd h ht hn model (checked_diagrams _ ha).1 hidx nd
      (len.trans seat.card.symm) (fun _ => rfl) tune ink work (ok hw' hl))
  · obtain ⟨c,g,e,go⟩ := last hd h ht hn model seat tune marksHere hb
    exact h.bad (go.filled seat tune)

theorem finish_large (ok : ShowPlans) (last : ShowBare V) : LargeStep V :=
  fun _ _ kc b h => OS.resolved h kc b (fun _ hd _ ht hn => hd.odd_node h kc b ht hn ok last)

theorem all_marked_of_plans (ok : ShowPlans) (last : ShowBare V) (H : Frame V) : H.KC :=
  (kc_induct (marked_cut_step V) (finish_large ok last) H).1

theorem level_of_plans (ok : ShowPlans) (last : ShowBare V) (h : G.Least) : G.Level := by
  have hkc : ∀ H : Frame V, H.KC := all_marked_of_plans ok last
  have two := twoMark_of_kc hkc
  exact (h.crown (h.cubic two) (h.triple two) (fun H _ => hkc H)).level

end Chroma.Frame
end

/- KCReady -/
section
namespace Chroma.Frame

theorem bare_available (V : Type) [DecidableEq V] : ShowBare V := by
  intro G R D T B l F d y C A f m u hd h ht hn hm hs hw hmark hb
  exact hd.bare_concert h ht hn hm hs hw hmark hb

theorem classified_if_plans {V : Type} [DecidableEq V] (ok : ShowPlans) (H : Frame V) :
    H.KC := all_marked_of_plans ok (bare_available V) H

theorem level_if_plans {V : Type} [DecidableEq V] {G : Frame V}
    (ok : ShowPlans) (h : G.Least) : G.Level :=
  level_of_plans ok (bare_available V) h
end Chroma.Frame
end

/- BlockAdj -/
section
/-! Two neighbouring blocks cannot both be points or both be triangles.
The statement also covers an unrestricted choice of the vertex set B. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G H : Frame V} {B D E : Finset V} {x y : V}

private theorem Block.triple_boundary (b : H.Block D) (s : D.card = 3) :
    H.boundary D = 3 := by
  have size : (H.restrict D).verts.card = 3 := by rw [H.restrict_verts b.2.1,s]
  rw [← H.holes_restrict b.2.1,holes]
  trans ∑ _ ∈ (H.restrict D).verts, (1 : ℕ)
  · refine sum_congr rfl fun u hu => ?_
    have lo := b.2.2.1.degree (by omega) hu
    have hi := card_lt_card (show (H.restrict D).nb u ⊂ (H.restrict D).verts from
      ⟨(H.restrict D).nb_sub u,fun sub => (H.restrict D).loop u (sub hu)⟩)
    omega
  simp [size]

theorem LongStage.block_distinct (h : G.LongStage) (sub : B ⊆ G.verts)
    (hl : (G.restrict B).Linked 1) (bad : ¬ (G.restrict B).Filled)
    (b₁ : (G.restrict B).Block D) (b₂ : (G.restrict B).Block E)
    (dx : x ∈ D) (ey : y ∈ E) (sep : Disjoint D E) (a : y ∈ G.nb x)
    (sz : D.card = 1 ∨ D.card = 3) : E.card ≠ D.card := by
  intro same
  rcases sz with one|three
  · have strict : B ⊂ G.verts := by
      refine ⟨sub,fun back => ?_⟩
      obtain rfl := Subset.antisymm sub back
      rw [G.restrict_self] at b₁ b₂
      have linked : G.Linked 2 := fun U hu hn => le_trans (by decide) (h.linked U hu hn)
      exact disjoint_left.mp sep dx
        (((linked.block_eq b₁).trans (linked.block_eq b₂).symm) ▸ dx)
    have edge := G.restrict_mem.mpr ⟨(mem_inter.mp (b₁.2.1 dx)).2,a,(mem_inter.mp (b₂.2.1 ey)).2⟩
    obtain ⟨v,rfl⟩ := card_eq_one.mp (same.trans one)
    obtain ⟨u,rfl⟩ := card_eq_one.mp one
    obtain rfl := mem_singleton.mp dx
    obtain rfl := mem_singleton.mp ey
    exact hl.noAdjacentSingletons (h.shade strict).live bad b₁ b₂ edge
  have td := b₁.triple_boundary three
  have te := b₂.triple_boundary (same.trans three)
  rw [G.boundary_restrict (b₁.2.1.trans inter_subset_right)] at td
  rw [G.boundary_restrict (b₂.2.1.trans inter_subset_right)] at te
  exact h.toLevel.no_triangle_pair (b₁.2.1.trans inter_subset_left)
    (b₂.2.1.trans inter_subset_left) sep three (same.trans three) td te dx ey a

end Chroma.Frame
end

/- LowCycles -/
section
namespace Chroma.Frame.Low
open Finset OS
variable {V : Type} [DecidableEq V] {G : Frame V} {f : ℕ → V}

private theorem cycle_copy {s : Table} (h : G.Circuit s.length f)
    (a : ∀ i < s.length, ∀ j ∈ typed s i,
      j < s.length ∧ (j = roll s.length i ∨ i = roll s.length j)) : G.Copy s f := by
  refine ⟨?_,h.inj,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact G.src (h.edge i (mem_range.mp hi))
  intro i hi x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  obtain ⟨hj',e|e⟩ := a i hi j hj
  · rw [e]
    exact h.edge i hi
  rw [e]
  exact G.symm (h.edge j hj')

theorem copy3 (h : G.Circuit 3 f) : G.Copy [[2,1],[0,2],[1,0]] f :=
  cycle_copy h (by decide +kernel)

theorem copy5 (h : G.Circuit 5 f) : G.Copy [[4,1],[0,2],[1,3],[2,4],[3,0]] f :=
  cycle_copy h (by decide +kernel)

theorem small (h : G.High) (hh : ¬ 22 ≤ G.verts.card) : G.verts.card ≤ 20 := by
  have e := h.cubic.cross_parity (Subset.refl G.verts)
  have z : G.cross G.verts = 0 := sum_eq_zero fun i _ => by
    rw [sdiff_eq_empty_iff_subset.mpr (G.nb_sub i),card_empty]
  omega

end Chroma.Frame.Low
end

/- LowNet -/
section
/-! An incomplete cubic graph. A new neighbour is either an already numbered
vertex or the next fresh number. When a row needs several new neighbours,
the previously numbered ones can be taken in increasing order first. -/
namespace Chroma.Frame.Low
open Finset

structure Net where
  n : ℕ
  row : ℕ → List ℕ

def net (s : Table) : Net := ⟨s.length, fun i => s[i]?.getD []⟩

def Net.add (N : Net) (i j : ℕ) : Net :=
  ⟨max N.n (j+1),fun k => if k = i then j :: N.row k else
    if k = j then i :: N.row k else N.row k⟩

def Net.targets (N : Net) (i lo : ℕ) : List ℕ :=
  (List.range (N.n+1)).filter fun j =>
    decide (lo ≤ j ∧ j < 20 ∧ j ≠ i ∧ j ∉ N.row i ∧ (N.row j).length < 3)

variable {V : Type} {G : Frame V} {f : ℕ → V} {N : Net} {s : Table}

structure Lab (G : Frame V) (N : Net) (f : ℕ → V) : Prop where
  inj : ∀ ⦃i j⦄, i < N.n → j < N.n → f i = f j → i = j
  verts : ∀ i < N.n, f i ∈ G.verts
  row : ∀ ⦃i j⦄, j ∈ N.row i →
    i < N.n ∧ j < N.n ∧ i ∈ N.row j ∧ f j ∈ G.nb (f i)
  nd : ∀ i, (N.row i).Nodup

def Rows (s : Table) : Prop :=
  ∀ i < s.length, (net s |>.row i).Nodup ∧
    ∀ j ∈ (net s).row i, j < s.length ∧ i ∈ (net s).row j

instance (s : Table) : Decidable (Rows s) := by unfold Rows; infer_instance

theorem label [DecidableEq V] (hr : Rows s) (m : G.Copy s f) : Lab G (net s) f := by
  have small (i j) (h : j ∈ (net s).row i) : i < s.length := by
    by_contra! h'
    simp [net,List.getElem?_eq_none h'] at h
  refine ⟨fun _ _ hi hj => m.inj (mem_range.mpr hi) (mem_range.mpr hj),
    fun i hi => m.verts (mem_image_of_mem f (mem_range.mpr hi)),?_,?_⟩
  · intro i j h
    have hi := small i j h
    obtain ⟨hj,he⟩ := (hr i hi).2 j h
    exact ⟨hi,hj,he,m.nb i hi (mem_image_of_mem f (List.mem_toFinset.mpr h))⟩
  intro i
  by_cases h : i < s.length
  · exact (hr i h).1
  simp [net,List.getElem?_eq_none (Nat.le_of_not_gt h)]

/-- The open row has no missing neighbour with a label below lo. -/
def Bound (G : Frame V) (N : Net) (f : ℕ → V) (i lo : ℕ) : Prop :=
  lo ≤ N.n ∧ ∀ j < N.n, f j ∈ G.nb (f i) → j ∉ N.row i → lo ≤ j

namespace Lab

theorem grow (m : Lab G N f) {i j : ℕ} (hj : j ≤ N.n) (hi : i < N.n) (ne : j ≠ i) (new : j ∉ N.row i)
    {g : ℕ → V} (same : ∀ a < N.n, g a = f a)
    (diff : ∀ a < N.n, g j = f a → j = a) (edge : g j ∈ G.nb (f i)) :
    Lab G (N.add i j) g := by
  have nd : i ∉ N.row j := fun e => new (m.row e).2.2.1
  have ij : g j ∈ G.nb (g i) := by rwa [same _ hi]
  have row (k l : ℕ) (hk : l ∈ N.row k) : l ∈ (N.add i j).row k := by
    simp only [Net.add]
    split_ifs <;> simp [hk]
  have n : N.n ≤ (N.add i j).n := le_max_left _ _
  have small (k : ℕ) (hk : k < (N.add i j).n) : k < N.n ∨ k = j := by
    change k < max N.n (j+1) at hk
    omega
  constructor
  · intro a b ha hb e
    rcases small _ ha with a'|rfl <;> rcases small _ hb with b'|rfl
    · rw [same _ a',same _ b'] at e
      exact m.inj a' b' e
    · exact (diff _ a' (e.symm.trans (same _ a'))).symm
    · exact diff _ b' (e.trans (same _ b'))
    rfl
  · intro a ha
    rcases small _ ha with a'|rfl
    · rw [same _ a']
      exact m.verts a a'
    exact G.sub edge
  · intro a b h
    have hi' := hi.trans_le n
    have hj' : j < (N.add i j).n := (Nat.lt_succ_self j).trans_le (le_max_right _ _)
    have old (e : b ∈ N.row a) :
        a < (N.add i j).n ∧ b < (N.add i j).n ∧ a ∈ (N.add i j).row b ∧
          g b ∈ G.nb (g a) := by
      obtain ⟨ha,hb,rev,ab⟩ := m.row e
      exact ⟨ha.trans_le n,hb.trans_le n,row _ _ rev,by rwa [same _ ha,same _ hb]⟩
    simp only [Net.add] at h
    split_ifs at h with e e'
    · rcases List.mem_cons.mp h with rfl|h
      · subst a
        exact ⟨hi',hj',by simp [Net.add,ne],ij⟩
      exact old h
    · rcases List.mem_cons.mp h with rfl|h
      · subst a
        exact ⟨hj',hi',by simp [Net.add],G.symm ij⟩
      exact old h
    exact old h
  intro a
  simp only [Net.add]
  split_ifs with h h'
  · subst a; exact List.nodup_cons.mpr ⟨new,m.nd _⟩
  · subst a; exact List.nodup_cons.mpr ⟨nd,m.nd _⟩
  exact m.nd _

variable [DecidableEq V] {i j lo : ℕ}

theorem count (m : Lab G N f) (i : ℕ) :
    ((N.row i).toFinset.image f).card = (N.row i).length := by
  rw [card_image_of_injOn,List.toFinset_card_of_nodup (m.nd i)]
  intro a ha b hb
  exact m.inj (m.row (List.mem_toFinset.mp ha)).2.1 (m.row (List.mem_toFinset.mp hb)).2.1

theorem sub (m : Lab G N f) (i : ℕ) : (N.row i).toFinset.image f ⊆ G.nb (f i) := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact (m.row (List.mem_toFinset.mp hj)).2.2.2

theorem card (m : Lab G N f) : N.n ≤ G.verts.card := by
  have sub : (range N.n).image f ⊆ G.verts := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact m.verts j (mem_range.mp hj)
  have inj : Set.InjOn f (↑(range N.n) : Set ℕ) :=
    fun _ hi _ hj => m.inj (mem_range.mp hi) (mem_range.mp hj)
  simpa only [card_image_of_injOn inj,card_range] using card_le_card sub

theorem space (m : Lab G N f) (e : f j ∈ G.nb (f i))
    (hj : j < N.n) (new : j ∉ N.row i) : (N.row i).length < 3 := by
  rw [← m.count i]
  apply lt_of_lt_of_le _ (G.bound (f i))
  apply card_lt_card
  refine ⟨m.sub i,fun h => ?_⟩
  obtain ⟨k,hk,eq⟩ := mem_image.mp (h e)
  replace hk := List.mem_toFinset.mp hk
  exact new (m.inj (m.row hk).2.1 hj eq ▸ hk)

theorem extend (m : Lab G N f) (cub : G.Cubic) (cap : G.verts.card ≤ 20)
    (hi : i < N.n) (free : (N.row i).length < 3) (low : Bound G N f i lo) :
    ∃ j ∈ N.targets i lo, ∃ g, Lab G (N.add i j) g ∧ Bound G (N.add i j) g i (j+1) := by
  let S := (range N.n).filter (fun j => f j ∈ G.nb (f i) ∧ j ∉ N.row i)
  by_cases hs : S.Nonempty
  · let j := S.min' hs
    obtain ⟨hj,e,fresh⟩ := mem_filter.mp (S.min'_mem hs)
    replace hj := mem_range.mp hj
    have ne : j ≠ i := fun h => G.ne e (congrArg f h.symm)
    have openj := m.space (G.symm e) hi (fun h => fresh (m.row h).2.2.1)
    refine ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true
      ⟨low.2 j hj e fresh,hj.trans_le (m.card.trans cap),ne,fresh,openj⟩⟩,
      f,m.grow hj.le hi ne fresh (fun _ _ => rfl) (fun _ h => m.inj hj h) e,
      le_max_right _ _,?_⟩
    intro k hk ed hn
    change k < max N.n (j+1) at hk
    have hk' : k < N.n := by omega
    simp [Net.add] at hn
    have : j ≤ k := S.min'_le _ (mem_filter.mpr ⟨mem_range.mpr hk',ed,hn.2⟩)
    omega
  have small : ((N.row i).toFinset.image f).card < (G.nb (f i)).card := by
    rwa [m.count,cub _ (m.verts _ hi)]
  obtain ⟨y,ey,new⟩ := exists_mem_notMem_of_card_lt_card small
  have diff (a : ℕ) (ha : a < N.n) : y ≠ f a := by
    intro h
    rw [h] at ey new
    exact hs ⟨a,mem_filter.mpr ⟨mem_range.mpr ha,ey,
      fun e => new (mem_image_of_mem f (List.mem_toFinset.mpr e))⟩⟩
  let g := Function.update f N.n y
  have same (k : ℕ) (hk : k < N.n) : g k = f k := Function.update_of_ne hk.ne _ _
  have gy : g N.n = y := Function.update_self _ _ _
  have nn : N.n ∉ N.row i := fun h => lt_irrefl _ (m.row h).2.1
  have h := m.grow (le_refl N.n) hi hi.ne' nn same
    (fun a ha eq => (diff _ ha (gy.symm.trans eq)).elim) (gy.symm ▸ ey)
  have size := h.card.trans cap
  change max N.n (N.n+1) ≤ 20 at size
  have empty : N.row N.n = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun _ h => lt_irrefl _ (m.row h).1
  refine ⟨N.n,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true
    ⟨low.1,by omega,hi.ne',nn,by simp [empty]⟩⟩,g,h,le_max_right _ _,?_⟩
  intro k hk e hn
  change k < max N.n (N.n+1) at hk
  simp [Net.add] at hn
  have hk' : k < N.n := by omega
  rw [same _ hi,same _ hk'] at e
  exact (hs ⟨_,mem_filter.mpr ⟨mem_range.mpr hk',e,hn.2⟩⟩).elim

end Lab
end Chroma.Frame.Low
end

/- LowRead -/
section
namespace Chroma.Frame.Low

/-- The first three stamps need only the forward directions of their arcs.
The last consists of two triangles joined by one edge. -/
def stamp : ℕ → Table
  | 3 => [[1],[2],[0]]
  | 4 => [[1],[2],[3],[0]]
  | 6 => [[1],[2],[3],[4],[5],[0]]
  | _ => [[1,2],[0,2],[0,1,3],[2,4,5],[3,5],[3,4]]

def index (z i : ℕ) : ℕ := (z >>> (5*i)) % 32

def Maps (N : Net) (s : Table) (p : ℕ → ℕ) : Prop :=
  ∀ i < s.length, p i < N.n ∧ (∀ j < i, p j ≠ p i) ∧
    ∀ j ∈ (net s).row i, p j ∈ N.row (p i)

instance (N : Net) (s : Table) (p : ℕ → ℕ) : Decidable (Maps N s p) := by
  unfold Maps
  infer_instance

def Painted (N : Net) (c : ℕ → Hue) : Prop :=
  0 < N.n ∧ ∀ i < N.n, (N.row i).length = 3 ∧
    c i ∉ (N.row i).toFinset.image c ∧ ((N.row i).toFinset.image c).card = 2

instance (N : Net) (c : ℕ → Hue) : Decidable (Painted N c) := by
  unfold Painted
  infer_instance

/-- A leaf certifies a colouring, a forbidden stamp, or a previously
excluded subgraph. Flag b adds the prohibition of triangles. -/
def leaf (b : Bool) (A : List Table) (N : Net) (z : ℕ) : Bool :=
  let k := z % 256
  let w := z / 256
  if k = 0 then decide (Painted N (pickHue w))
  else if k < 8 then decide (((k = 3 ∧ b = true) ∨ k = 4 ∨ k = 6 ∨ k = 7) ∧
    Maps N (stamp k) (index w))
  else match A[k-8]? with
    | none => false
    | some s => decide (Maps N s (index w))

inductive Tree where
  | z (code : ℕ)
  | s (i : ℕ) (children : List Tree)

def sweep (go : ℕ → Tree → Bool) : List ℕ → List Tree → Bool
  | [], _ => true
  | _::_, [] => false
  | j::js, t::ts => go j t && sweep go js ts

def replay (b : Bool) (A : List Table) : ℕ → Net → ℕ → ℕ → Tree → Bool
  | 0, _, _, _, _ => false
  | _+1, N, _, _, .z z => leaf b A N z
  | d+1, N, a, lo, .s i ts =>
    decide (i < N.n ∧ (N.row i).length < 3 ∧ (lo = 0 ∨ i = a)) &&
    sweep (fun j => replay b A d (N.add i j) i (if (N.row i).length < 2 then j+1 else 0))
      (N.targets i lo) ts

def check (b : Bool) (A : List Table) (s : Table) (t : Tree) : Bool :=
  decide (Rows s) && replay b A 32 (net s) 0 0 t

end Chroma.Frame.Low
end

/- LowLeaf -/
section
namespace Chroma.Frame.Low
open Finset Chroma.OS

variable {V : Type} [DecidableEq V] {G : Frame V} {N : Net}
  {f : ℕ → V} {s : Table} {b : Bool} {A : List Table}

structure Rules (G : Frame V) (b : Bool) : Prop extends G.High where
  cap : G.verts.card ≤ 20
  free4 : ¬ G.HasCircuit 4
  free6 : ¬ G.HasCircuit 6
  free3 : b = true → ¬ G.HasCircuit 3

def Done (G : Frame V) (A : List Table) : Prop :=
  ∀ s ∈ A, ∀ f, ¬ G.Copy s f

theorem Lab.copy (m : Lab G N f) {p : ℕ → ℕ} (h : Maps N s p) :
    G.Copy s (f ∘ p) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact m.verts _ (h _ (mem_range.mp hi)).1
  · intro i hi j hj e
    replace hi := mem_range.mp hi
    replace hj := mem_range.mp hj
    have he := m.inj (h _ hi).1 (h _ hj).1 e
    rcases lt_trichotomy i j with l|l|l
    · exact ((h _ hj).2.1 _ l he).elim
    · exact l
    exact ((h _ hi).2.1 _ l he.symm).elim
  intro i hi x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact (m.row ((h _ hi).2.2 _ (List.mem_toFinset.mp hj))).2.2.2

private theorem double (h : G.High) (m : G.Copy (stamp 7) f) : False := by
  let T := stamp 7
  let S := (range T.length).image f
  have ok : WellFormed T := by unfold WellFormed T; decide +kernel
  have six : S.card = 6 := by
    unfold S T
    rw [card_image_of_injOn m.inj,card_range]; rfl
  have low := (h.tight S m.verts six.ge (by omega)).trans (G.cross_le_boundary S)
  change 5 ≤ (∑ x ∈ (range T.length).image f, (3 - (G.nb x ∩ S).card)) at low
  rw [sum_image m.inj] at low
  have hi : (∑ i ∈ range T.length, (3 - (typed T i).card)) < 5 := by
    unfold T
    decide +kernel
  apply hi.not_ge
  refine low.trans (sum_le_sum ?_)
  intro i him
  have hlt := mem_range.mp him
  apply Nat.sub_le_sub_left
  rw [← m.card hlt ok]
  exact card_le_card (subset_inter (m.nb _ hlt) (image_mono f (ok i hlt)))

private theorem arcs : ∀ k < 8, k = 3 ∨ k = 4 ∨ k = 6 →
    (stamp k).length = k ∧ ∀ i < k, roll k i ∈ typed (stamp k) i := by decide +kernel

theorem Rules.forbid (h : Rules G b) {k : ℕ} (m : G.Copy (stamp k) f)
    (hk : (k = 3 ∧ b = true) ∨ k = 4 ∨ k = 6 ∨ k = 7) : False := by
  by_cases e : k = 7
  · subst k; exact double h.toHigh m
  obtain ⟨len,ar⟩ := arcs k (by omega) (by omega)
  have cyc : G.HasCircuit k := by
    refine ⟨f,by omega,len ▸ m.inj,fun i hi =>
      m.nb i (by omega) (mem_image_of_mem f (ar i hi))⟩
  rcases hk with ⟨rfl,hb⟩|rfl|rfl|rfl
  · exact h.free3 hb cyc
  · exact h.free4 cyc
  · exact h.free6 cyc
  exact e rfl

theorem Lab.paint (m : Lab G N f) (h : G.High) {c : ℕ → Hue} (hc : Painted N c) : False := by
  have inj : Set.InjOn f (↑(range N.n) : Set ℕ) :=
    fun _ hi _ hj => m.inj (mem_range.mp hi) (mem_range.mp hj)
  let S := (range N.n).image f
  have sub : S ⊆ G.verts := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact m.verts _ (mem_range.mp hi)
  have full (i : ℕ) (hi : i < N.n) : G.nb (f i) = (N.row i).toFinset.image f :=
    (eq_of_subset_of_card_le (m.sub i) (by rw [m.count,(hc.2 _ hi).1]; exact G.bound _)).symm
  have eq : S = G.verts := by
    by_contra ne
    have low := h.linked _ (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)
      ⟨f 0,mem_image_of_mem f (mem_range.mpr hc.1)⟩
    have zero : G.cross S = 0 := by
      refine sum_eq_zero ?_
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      rw [full _ (mem_range.mp hi)]
      apply card_eq_zero.mpr
      apply sdiff_eq_empty_iff_subset.mpr
      exact image_mono f (fun _ hj => mem_range.mpr (m.row (List.mem_toFinset.mp hj)).2.1)
    omega
  let p := c ∘ Function.invFunOn f (↑(range N.n) : Set ℕ)
  have recover (i : ℕ) (hi : i < N.n) : p (f i) = c i :=
    congrArg c (inj.leftInvOn_invFunOn (mem_range.mpr hi))
  have done (x : V) (hx : x ∈ G.verts) :
      p x ∉ (G.nb x).image p ∧ ((G.nb x).image p).card = 2 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (eq.symm ▸ hx : x ∈ S)
    replace hi := mem_range.mp hi
    have read : (G.nb (f i)).image p = (N.row i).toFinset.image c := by
      rw [full _ hi,image_image]
      exact image_congr fun j hj => recover j (m.row (List.mem_toFinset.mp hj)).2.1
    rw [read,recover _ hi]
    exact (hc.2 _ hi).2
  exact h.least.bad ⟨p,fun x y e ha =>
    (done x (G.src e)).1 (mem_image.mpr ⟨y,e,ha.symm⟩),fun x hx _ => (done x hx).2⟩

theorem Rules.stop (h : Rules G b) (old : Done G A)
    (m : Lab G N f) {z : ℕ} (hz : leaf b A N z) : False := by
  unfold leaf at hz
  dsimp only at hz
  split at hz
  · exact m.paint h.toHigh (of_decide_eq_true hz)
  split at hz
  · obtain ⟨hk,hp⟩ := of_decide_eq_true hz
    exact h.forbid (m.copy hp) hk
  split at hz
  · contradiction
  next s e =>
    exact old s (List.mem_of_getElem? e) _ (m.copy (of_decide_eq_true hz))

end Chroma.Frame.Low
end

/- LowBatch -/
section
namespace Chroma.Frame.Low

def batch (b : Bool) : List Table → List (Table × Tree) → Bool
  | _, [] => true
  | A, (s,t)::l => check b A s t && batch b (A ++ [s]) l

def push (A : List Table) (l : List (Table × Tree)) : List Table := A ++ l.map Prod.fst

private theorem hit {go : ℕ → Tree → Bool} {js : List ℕ} {ts : List Tree} {j : ℕ}
    (h : sweep go js ts) (hj : j ∈ js) : ∃ t, go j t := by
  induction js generalizing ts with
  | nil => contradiction
  | cons i js ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      rw [sweep,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hj with rfl|k
      · exact ⟨t,h.1⟩
      exact ih h.2 k

variable {V : Type} [DecidableEq V] {G : Frame V} {N : Net}
  {f : ℕ → V} {s : Table} {b : Bool} {A : List Table} {t : Tree}

theorem empty (G : Frame V) : Done G [] := by simp [Done]

private theorem reject (h : Rules G b) (old : Done G A)
    {d a lo : ℕ} (m : Lab G N f) (low : Bound G N f a lo)
    (hc : replay b A d N a lo t) : False := by
  induction d generalizing N f a lo t with
  | zero => contradiction
  | succ d ih =>
    cases t with
    | z z => exact h.stop old m hc
    | s i ts =>
      rw [replay,Bool.and_eq_true,decide_eq_true_eq] at hc
      obtain ⟨⟨hi,free,eq⟩,hs⟩ := hc
      have r : Bound G N f i lo := by
        rcases eq with rfl|rfl
        · exact ⟨Nat.zero_le _,fun _ _ _ _ => Nat.zero_le _⟩
        exact low
      obtain ⟨j,hj,g,m',r'⟩ := m.extend h.cubic h.cap hi free r
      obtain ⟨t,ht⟩ := hit hs hj
      apply ih m' _ ht
      split
      · exact r'
      exact ⟨Nat.zero_le _,fun _ _ _ _ => Nat.zero_le _⟩

theorem Rules.exclude (h : Rules G b) (old : Done G A) (hc : check b A s t) :
    ∀ f, ¬ G.Copy s f := by
  intro f m
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact reject h old (label hc.1 m) ⟨Nat.zero_le _,fun _ _ _ _ => Nat.zero_le _⟩ hc.2

theorem Rules.push_done (h : Rules G b) (old : Done G A) {l : List (Table × Tree)}
    (hc : batch b A l) : Done G (push A l) := by
  induction l generalizing A with
  | nil => simpa [push] using old
  | cons q l ih =>
    obtain ⟨s,t⟩ := q
    rw [batch,Bool.and_eq_true] at hc
    have done : Done G (A ++ [s]) := by
      intro r hr
      rcases List.mem_append.mp hr with hr|hr
      · exact old r hr
      rw [List.mem_singleton.mp hr]
      exact h.exclude old hc.1
    simpa [push] using ih done hc.2

end Chroma.Frame.Low
end

/- LowPack -/
section
/-! Decode literal input for the finite growth checks. Every edge and
witness in a decoded table is checked by the same verifier. -/
namespace Chroma.Frame.Low

def graph (n w : ℕ) : Table :=
  (List.range n).map fun i =>
    ([0,1,2].filterMap fun j =>
      let x := index w (3*i+j)
      if x = 0 then none else some (x-1))

def forest : ℕ → ℕ → List Tree
  | 0,_ => []
  | n+1,w =>
    let k := w % 8
    let d := w >>> 3
    if k = 1 then
      let l := (d >>> 5) % 32
      let ts := forest n (d >>> 10)
      .s (d % 32) (ts.take l) :: ts.drop l
    else
      let b := if k = 2 then 108 else if k = 0 then 40 else 5 * min k 6
      let a := d % (1 <<< b)
      .z (if k = 2 then a else a*256+k) :: forest n (d >>> b)

def readTree (n w : ℕ) : Tree := (forest n w).headD (.z 0)

end Chroma.Frame.Low
end

/- LowFiveA -/
section
namespace Chroma.Frame.Low.Five
def l0 : List (Table × Tree) := [
(graph 18 743820087548859008492009533501741968064645866903924958510503571706165588777076902,readTree 1 341768745504),
(graph 18 695677173651255810036634923206952825293435878968260235005208032275620531898534,readTree 30 712994332182462141583120382627058513384537051984639270656468747585812383544966859983103292251090651007960682389614356251685864249943639327343532803740339942029696229387195171294722816633459819444580697217),
(graph 19 20869208272088263417186838738397143583967831013136957319859968999519057714166991014,readTree 41 36531002790574267701622100554367611948597487761959665326193924636763137577069485379677256501415066206869740144740216164104803889426950717678569063082650004846773158002878030964921304899743586703416219848843691447977235427132950931230069242764690842897817126179095953),
(graph 17 28846765515996640109896269133963578893949922027461810497943892614639356070,readTree 11 26961859358678246029450879400285789968197997395159868338582956894557640114789912568439709007678311229710569972918087970726657913942426969),
(graph 20 1120093368753669760550382189324113150051512917831029503630115709731220582515497023932582,readTree 11 8193859682107622682809861449785550199453073463988653116939639501213648025),
(graph 20 1120091471616977254671426448397352444034921389830545219676157827304692454470255209973926,readTree 7 58513939639950663703532387362693333735086269404464273),
(graph 20 1120093368754567318859289383793082528945358558885655963951329302473224039480630609021094,readTree 16 11753487390894898526016851746492465377866198691782324506767173478265053392206705755638446723058038538556454651217),
(graph 20 1246073579813840228715772519722010624521957166118332107246295121274676532685706989913082022,readTree 1 6206692536864),
(graph 20 38945754238185601544120957907639739995741014504869044609603629473087478444810585012275366,readTree 2 13012879276112891292694086184306950489),
(graph 18 927257823662674691436101610234916238855590828526279090033608404309053141256358,readTree 24 2416873177864796356439998668882720964646667796280417150433860856661282072256830375202368061297874775026242359925994527801444626020227820759768477924140934647474236796107673813902083441),
(graph 20 1209410037492475176584383966002458157027095022356831983225672043855832127872469711554726,readTree 7 1919964195511722010747514709703420821554591632644218013273),
(graph 20 960439185860401392796377882706506591712815816298367730478415497764453277097539661039782,readTree 13 649122470858376645528202263174103447764844207531674344022425730650315969267945361026024261338433),
(graph 19 27958117592051438733068681590979415861691694966200131036026017283570929023335651444902,readTree 7 580393810071666422966719441627978105155634126074161003208557869486713685526103665),
(graph 20 1232457109037007345989452404608176758520141581608488430912561044635585622793763473111484582,readTree 5 23241514756113619205460138508814107737),
(graph 20 1209410037492475176607024468027454763784844122360113739229735228844614591189651570395302,readTree 14 5884698964207973840304886067777506409600713331064260728493628457248711314285672511929559074348543627675568751937),
(graph 20 1209410037492475176585070146223675220470414743749554609190044014785093475228526147111078,readTree 7 580276286049529481759253879648054800606234411212622624695732439700828914895996529),
(graph 20 898273781309178062504301446925481934036965884990966906146571917408261664679136305973414,readTree 7 1714917660913227221244729856144445550896352845408310118041),
(graph 19 26560853529047336655543406901377205442900204534659376776552351356134970291526142118,readTree 26 519203979359669510293925068748531896539624764539773795785254133419403392770641546967562868524515659474033497817389726609246880148396753757411114582351980758295833968977289),
(graph 20 38436774048769995325285555344646196542002425282291276500898734197102925328488574183901350,readTree 2 6380405263963130151556262547554255241),
(graph 18 927268148697013845484879752679821707629646164605590156514029010539241041922214,readTree 53 44924084577612468180360384520599576815604776855090923872525130125688393532547107921454164541665499839445545026573742764970522158083495902787361164312535119843032073838011019229421394587889706678974807395630756363639231821686357932337350005931113535393701916009134553093085602471996996629573156311211624064383802006203439367681023724744456259161539414391612837276796353869889955313529714194338336672101699302400051055321378874011539594361626984789516529674489011136065),
(graph 19 29900786484276891755941913228036843784204539330024719048738233031209093477262989559974,readTree 63 3614527242713231640308179082610507167087162517957373461771116858440359094751309114449787958621377702405466301642067615120734155778289063281577952546562528370430105587282730300073478309247603415482362725870611508048909418849724838362385380373149672776701692477573342674807154739978418211481867518037167072810203710632296601879638030235540264654730142312192530510229197242998655346942774663781586522900456367689)]
def p0 := push [] l0
theorem ok0 : batch true [] l0 = true := by decide +kernel
def l1 : List (Table × Tree) := [
(graph 20 1211049164370274457817029206478825635538655532321127513955666047357191308876657846487206,readTree 10 863196781363229013820694716013620985122089174296317846996105),
(graph 20 38448126490553047522354210264816759115932003674297833285389654711354021502647790546028710,readTree 5 832694185338370546128793317488293102721),
(graph 20 38448126490553049289201275036472035638894982642555984140958464907461138128718210165737638,readTree 13 628625093250782499599095970845805557936930545905538783555440120486683657876320544031219696961),
(graph 20 1211352735795891295886257015447763239156998699504861447279676358654639062983806427695270,readTree 10 275107591138423540569245547812424929926062282879015232932034206852300656277459578907260869526921),
(graph 20 1211352706384700629607943377860732648392927588113379197202756230532731639682453485226150,readTree 36 390715360437490526713227298629211228075977111352571168361098589946375278624047888843802445492124504322330262780694563415602010466969043088609001506666611688881088117568859744147570646393837256782257256385875531990430150686182054824682628695379465076020204089410900245744324786069064442157188697),
(graph 19 28457990216252675102678906853065209260405837854862860315017794005921660847521106086,readTree 45 1396364333141111246956204708489514102754972087390463542715435591347114508181356022591742145199729474815056495736697696189195707939897315054867163516677848261340311181977675958246009131796067925930873171008070052032364171227168217802839544999487742626754014254326855977078900245849523584005422274784524483710288000993016226431509341776850371850538250639145654558343821935922918607819714706089960262432155973160874906157608765724023595332720940343683595994243903966138205044073998723419215216119565840360471359347988365936889658012272123545265743923939217),
(graph 20 1246065809145653466986040193330170486557797397128346205366770884660295995336386955774888102,readTree 2 6219469845064086385510627310851539305),
(graph 20 38937983569998839814388631509120765790929055679081101115941684442451801000804834866464934,readTree 8 4860141686252953566635320931991341900725071315485021509250972316370480756162424117691457),
(graph 20 1230524457061131512814364844546867989002061155330481708521814396851321720824564012492884134,readTree 6 200990192604696824797345578419806035817632990569),
(graph 20 1203582030815797713301771482934857686170105241022382481554159214754442783790202696861862,readTree 160 15898282761993723282237654396533311556086267345116094638712344051643728549891504940525390612715298398246459094986131886159460617601206544468286509347330560267462862644405244683734077372738388288737787446924381590689660417188749140881400027545882769094003676438991702372089112418513069503195878167351262233624465047292904365285383341123698263617738169111640125583654482607657837257518160418967013122888669488902426548992080749107419242797857360497708123201704338842847464404259242584706882490505935739202810952007825953688270754230496187002726846906181891792552205156236884473721631579910304808439651843641717859576854710409524085343055027871916125720319456070854165992125457761800412063788072073944593742447421183190494862291699600705449083974230903049149906176389490352155612661797558739782676478194071647389059119547885323419207971447263039310610948672937556433764241389485667045578726984845946246914567497172038387901088246995887093220466360178387208528885991893344486323198653839778071919144443188121749525364818439488090625819111531888849258285155971343252472280593536297275194174499915298785774294333328105972325726779214652627193743786628288426066105400106747793271124943124736057469535387939726003103561)]
def p1 := push p0 l1
theorem ok1 : batch true p0 l1 = true := by decide +kernel
def l2 : List (Table × Tree) := [
(graph 15 21391765284604035856823305715504825278895970388895503129234475174,readTree 167 76790952525492011836782540157383780851253370673440377948714777147792700892185326542895729628200750916833097392926730017310970439679826564228951815785730467531576339397214277100449444119940230204778223693586676806833764255375964117445086438292759618621793391954003885253211621434077007409778912448083572605358821975787124959459451508408532776075295318255478926179527924042787806097266064028925032939985770297729400666285515798038031618906329409105206779586619306596599577242079233551877321248360302172331499491986416000990919120127752881578606008411841217432170438933967743370448549784978231224119480684039383105534320935396887846592921047423582720227699488015348026631084909155644281643356680561123513563182204495134808815727672067305942344624899609329611745024223842553132721717713403918148782722940596708157578305995505653140297436631606256793886431809503579819811141253664630370694558101411827690481671448741534409462784954373747414607773755929401040885671074203248349995194650623766918868791881047812755933740158451914648522238595028007435075880584707765481211632424407543564078143162976479535746649345544877700414418837743385179990762032750337704169885755251134592977514043134644693535271011622246816625340476705026325409132024395358730135192596998098785677008012362375126904399109228156915823711724096598931297516888061396732664309801350720780333785968407647992418002590634037335480632595038562505029393832303568522887223624532244931251928916452968792996966915844164825977692237922157225889559350000492945618191856701358742318799239099226028767036458247839000016878282327599013679589772284449687240267710714006418410850401055752594084848787230554129069249715846879979775074405916229199130617296643658592930458122743619846957032084925306882351206710505719094446904417658954900866035755433352611508245569560286459135518252722212258452778839754529),
(graph 18 1013778112361251197831204017603901140432804790777022700096906190065947794475174,readTree 129 117953472737367987210199534796592714603694871702246504734609824034001633128715385802147548036137010398568167921307887170055392967770863640539334744223279732322799337641324867110559895485454408611068393624115401137143298937176585778292104904844170336200514792771030217100608963688836074801712058499836769273897570816359522491213337565865930020811402786512984383704989972268346476881317825631212140679805791586931922266034904073752577366427126711958321595290651683000414053364067718522078424542089561236446050288197465961354452456931233033756667922998922721919358899817656004294377548995267388946473286352571976877789163880811711765902343791845144725470234633233304360345529517016636157012771659559760400976850644813742497939749905117532558045800338707593285565649857003613457766336172497191832318882672144159507669751063955601720867848096611444598142461910908526022295440755383420608467307965083040239577266790511762506155313693932252089356676417361),
(graph 20 1191986757563068651017565987993632015569144414500757425022080475647171386923635428559014,readTree 17 1008273835438551601461164602287262404842748176200828095968075965886701500754625788547063979088390410386376008479558413989294944142313849790466708035402857490802067009),
(graph 20 1191986757563125190123637250787621359883128887332354473144277382643280644229953547143334,readTree 34 447210317303172328782565536672301286351317447901780725004747428377894047031756011247787488590401748359483490634310752145789805094921717316406992502910568594526900626570492885456070253637391506267368341360227897648761709681982687777687105)]
def p2 := push p1 l2
theorem ok2 : batch true p1 l2 = true := by decide +kernel
def l3 : List (Table × Tree) := [
(graph 18 1013834651467324106129750683123942030605486287764346561678903891074012365195430,readTree 168 512492793549191088388315617314668013240366909560955014382476022022534232673597387286924409440839561115787295649762155804526340820502937736188906962849359798973486880657208226358406964959523951653920240517398974524579672778104528272600814825667682201946595218165219347819895320529543606136943072727876660461589387853761093482729364845712600743538741826559380284118182990714840096211217632248767363217210363280193438832574963122823376224625940607185337585913620531524786215815057873088383071806640351555950492490371113184357142351775370204376997028897487412660788306175272943376522539550691475782035300980288006362564390570253926926926039647107017016261814659590790290577166027402245218736686875054022826003457693842159226954502956091982584082415357075040323501801172116086097907977866272386020926651056225746947123361300791235578867250807957383175903508408814782449121792054589168281930745766717200243650113486872081117694784712264796685651158108280497303655870831075669170482892300027077787791757118668967091733443707520998591073976904247291851889314555258225701332880379399142898196893684495665666086643902811121994039829790627677458808469325550032671388821501248532647206088128450934507775079948248217201831618196259648187046038381372717082012847363666935747957568508756779586527301716485458220730481),
(graph 20 38576282955331429097158481235698002693787842301077785886129034467708657232599473903372454,readTree 4 29292045991800200309235279122605782394986812239659857),
(graph 20 1214874820046207605235389843668086684086772710592408975388980037943633037624033427327142,readTree 51 1969805229358004674058809668722681805017561273931407545266337858482253407326400581516847462192154159518554776493144389935645675780238478593335793205217072353767721014612940912080601424984373403480180031880129018979406515018603691500083452581608139973624579375548611444667807395499036401466940353433628355919621937957314555432955672883254767143757661867972358188149364173828790662869893591241766799497844054023490910830672199781902234749919548154365729),
(graph 20 1152698033016820157546640730248553553927279253560664208961497729440841382184622296139942,readTree 51 82262904730986536167673559710674702944455114087000853162885552549693206178003005950805688596021259367039119635537991553921751386738403726413437794837634015237463986240339314593882313882706725074372853736619637385373427071360372882006549019288131037804703890418778287413653167054546407147119075365714671853415502338563670774256728556336817263794783934054157932696628613816382139790086029352810891041),
(graph 19 33280413327576774019254288997395922068393076544767789702289288844657160476654307494,readTree 14 50411520852264470939200715173032815844895215056235122224508899400015911198439027618382906615028663942493392067932605470375708641425),
(graph 20 1119010562682723789335577891759269669774889108212930301263758880724550492551272931526822,readTree 16 124973458527646454139629853036793823880832179432345583283734994993807606214225917516554293081211451658148675027001123380996270268794015643830307702929),
(graph 20 1119010503396721790485206168822617609141539139615844228305379800326558543689267379964070,readTree 16 1328842950306889984116941695223063666811376843712302292006299624565100829685582347571286350577746988673355039347307043969062751146368535588530833330389940931043248372173229025470487775265),
(graph 19 32252294971468405113323501672861717746404404716532161684945922665729285155710306470,readTree 16 3602787963777464345746192996410651538108277773454588292471667494068081833738532055516436299851810518405856019902732138560030758809571665942294587929381257)]
def p3 := push p2 l3
theorem ok3 : batch true p2 l3 = true := by decide +kernel
end Chroma.Frame.Low.Five
end

/- TenCage -/
section
namespace Chroma.Ten
open Finset
variable {V : Type} [DecidableEq V]

def Core.width (P : Core) (i : ℕ) : ℕ :=
  if P.depth i = 1 then 2 else if P.depth i = 2 then 4 else 1

def Core.cells (P : Core) : Finset (ℕ × ℕ) :=
  (range P.rows.length).biUnion fun i => (range (P.width i)).image (Prod.mk i)

def Core.inner (P : Core) (i j : ℕ) : Finset (ℕ × ℕ) :=
  if j = 0 then ((typed P.rows i).image fun k => (k,0)) ∪
    (if 1 < P.width i then {(i,1)} else ∅)
  else if j = 1 then insert (i,0) (if P.depth i = 2 then {(i,2),(i,3)} else ∅)
  else {(i,1)}

structure Cage (G : Frame V) (P : Core) (S : Finset V) (f : ℕ × ℕ → V) : Prop where
  sound : P.Sound
  sub : S ⊆ G.verts
  cover : S = P.cells.image f
  inj : Set.InjOn f (↑P.cells : Set (ℕ × ℕ))
  adj : ∀ i < P.rows.length, ∀ j < P.width i,
    G.nb (f (i,j)) ∩ S = (P.inner i j).image f

structure Extra (G : Frame V) (P : Core) (v : ℕ → V) (i j t : ℕ) (w : ℕ → V) : Prop where
  left : P.Port i
  right : P.Port j
  ne : i ≠ j
  pos : 0 < t
  first : w 0 = v i
  last : w t = v j
  inj : Set.InjOn w (↑(range (t+1)) : Set ℕ)
  edge : ∀ k < t, w (k+1) ∈ G.nb (w k)
  outside : ∀ k, 0 < k → k < t → ∀ a < P.rows.length, w k ≠ v a
  fresh : t = 1 → j ∉ typed P.rows i

def Peace (G : Frame V) (P : Core) (v : ℕ → V) : Prop :=
  ∀ i j t w, Extra G P v i j t w → P.depth i + P.depth j + 2 ≤ t

def Straight (G : Frame V) (P : Core) (v : ℕ → V) : Prop :=
  ∀ i < P.rows.length, P.depth i = 2 → ∀ x ∈ G.nb (v i),
    x ∉ (typed P.rows i).image v → ¬ G.HasTri x

end Chroma.Ten
end

/- CageFill -/
section
/-! Extending a marked complement through a versatile core.
The parameter of a Y is a forbidden hue. On a Z, the two leaves each
forbid one hue and the parameter is a hue allowed by both. -/

namespace Chroma.Ten
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {P : Core} {S : Finset V}
    {f : ℕ × ℕ → V} {q g : V → Hue} {i j : ℕ}

namespace CageFill

private theorem coord : (i,j) ∈ P.cells ↔ i < P.rows.length ∧ j < P.width i := by
  simp [Core.cells]

private theorem pos (P : Core) (i : ℕ) : 0 < P.width i := by
  unfold Core.width
  split_ifs <;> decide

private def Good (G : Frame V) (S : Finset V) (g : V → Hue) (x : V) :=
  (G.nb x ⊆ S ∨ g x = topHue) ∧ g x ∉ (G.nb x).image g ∧ ((G.nb x).image g).card = 2

private theorem finite_exit (hq : (G.restrict (G.verts \ S)).Marked q)
    {x y : V} (hx : x ∈ S) (hy : y ∈ G.nb x \ S) : q y ≠ topHue :=
  (hq.at_exit (mem_sdiff.mpr ⟨G.sub (mem_sdiff.mp hy).1,(mem_sdiff.mp hy).2⟩)
    (G.symm (mem_sdiff.mp hy).1) (fun h => (mem_sdiff.mp h).2 hx)).1

private theorem leaf (hc : G.Cubic) (hq : (G.restrict (G.verts \ S)).Marked q)
    {x y : V} (hx : x ∈ S) (hn : G.nb x ∩ S = {y}) :
    ∃ b : Hue, b ≠ topHue ∧ ∀ g : V → Hue, (∀ v ∉ S, g v = q v) →
      g x = topHue → g y ≠ topHue → g y ≠ b → Good G S g x := by
  have hy : y ∈ G.nb x := (mem_inter.mp (show y ∈ G.nb x ∩ S by rw [hn]; simp)).1
  have far (v : V) (hv : v ∈ G.nb x) (h : v ≠ y) : v ∉ S :=
    fun hs => h (mem_singleton.mp (hn ▸ (mem_inter.mpr ⟨hv,hs⟩ : v ∈ G.nb x ∩ S)))
  obtain ⟨b,hb,hw⟩ := Frame.sight_ban hc hy q (fun v hv he =>
    finite_exit hq hx (mem_sdiff.mpr ⟨hv,far v hv he⟩))
  refine ⟨b,hb,fun g ho ht hf ha => ⟨.inr ht,?_,hw g hf ha
    (fun v hv he => ho v (far v hv he))⟩⟩
  intro h
  obtain ⟨v,hv,he⟩ := mem_image.mp h
  by_cases h : v = y
  · exact hf ((congrArg g h.symm).trans (he.trans ht))
  have hs := far v hv h
  exact finite_exit hq hx (mem_sdiff.mpr ⟨hv,hs⟩) ((ho v hs).symm.trans (he.trans ht))

private def arm (d : ℕ) (b : Hue) (j : ℕ) : Hue :=
  if j = 1 then (if d = 1 then topHue else b) else topHue

variable (z : Cage G P S f)
include z

private theorem cell (hi : i < P.rows.length) (hj : j < P.width i) : f (i,j) ∈ S := by
  rw [z.cover]
  exact mem_image_of_mem _ (coord.mpr ⟨hi,hj⟩)

/-- Only depth zero has a direct exit from the root. -/
private theorem root_degree (hc : G.Cubic) (hi : i < P.rows.length) :
    (G.nb (f (i,0)) \ S).card = if P.depth i = 0 then 1 else 0 := by
  let T := (typed P.rows i).image fun k => (k,0)
  have hs : T ⊆ P.cells := by
    intro p hp
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
    exact coord.mpr ⟨mem_range.mp (z.sound.wf _ hi hk),pos _ _⟩
  have ht : T.card = if P.depth i < 3 then 2 else 3 :=
    (card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)).trans (z.sound.sizes _ hi)
  have h := card_sdiff_add_card_inter (G.nb (f (i,0))) S
  rw [hc _ (z.sub (cell z hi (pos _ _))),z.adj _ hi 0 (pos _ _),Core.inner,ite_eq_left rfl] at h
  by_cases hw : 1 < P.width i
  · have hs' := insert_subset (coord.mpr ⟨hi,hw⟩) hs
    rw [ite_eq_left hw,union_singleton,card_image_of_injOn (z.inj.mono (coe_subset.mpr hs')),
      card_insert_of_notMem (show (i,1) ∉ T by simp [T]),ht] at h
    unfold Core.width at hw
    split_ifs at hw h ⊢ <;> omega
  rw [ite_eq_right hw,union_empty,card_image_of_injOn (z.inj.mono (coe_subset.mpr hs)),ht] at h
  unfold Core.width at hw
  split_ifs at hw h ⊢ <;> omega

/-- A Z stem sees the finite root and two infinite leaves. -/
private theorem stem (hi : i < P.rows.length) (hd : P.depth i = 2)
    (h0 : g (f (i,0)) ≠ topHue) (h1 : g (f (i,1)) ≠ topHue)
    (hne : g (f (i,0)) ≠ g (f (i,1)))
    (h2 : g (f (i,2)) = topHue) (h3 : g (f (i,3)) = topHue) :
    Good G S g (f (i,1)) := by
  have hw : P.width i = 4 := by simp [Core.width,hd]
  let A : Finset (ℕ × ℕ) := {(i,0),(i,2),(i,3)}
  have hs : A ⊆ P.cells := by simp [A,insert_subset_iff,coord,hi,hw]
  have he : G.nb (f (i,1)) ∩ S = A.image f := by
    rw [z.adj _ hi 1 (by omega)]
    simp [Core.inner,A,hd]
  have hfull : G.nb (f (i,1)) ∩ S = G.nb (f (i,1)) := by
    apply eq_of_subset_of_card_le inter_subset_left
    rw [he,card_image_of_injOn (z.inj.mono (coe_subset.mpr hs)),show A.card = 3 by simp [A]]
    exact G.bound _
  refine ⟨.inl (inter_eq_left.mp hfull),?_⟩
  rw [← hfull,he]
  simp only [A,image_insert,image_singleton,h2,h3,insert_eq_of_mem (mem_singleton_self topHue),
    mem_insert,mem_singleton,card_pair h0]
  exact ⟨fun h => h.elim hne.symm h1,trivial⟩

private theorem parameter (hc : G.Cubic) (hq : (G.restrict (G.verts \ S)).Marked q)
    (i : ℕ) (hp : P.Port i) :
    ∃ b : Hue, b ≠ topHue ∧
      (P.depth i = 0 → (G.nb (f (i,0)) \ S).image q = {b}) ∧
      ∀ g : V → Hue, (∀ v ∉ S, g v = q v) → g (f (i,0)) ≠ topHue → g (f (i,0)) ≠ b →
        (∀ j, 0 < j → j < P.width i → g (f (i,j)) = arm (P.depth i) b j) →
        ∀ j, 0 < j → j < P.width i → Good G S g (f (i,j)) := by
  obtain ⟨hi,hp⟩ := hp
  by_cases h0 : P.depth i = 0
  · obtain ⟨v,hv⟩ := card_eq_one.mp (show (G.nb (f (i,0)) \ S).card = 1 by
      rw [root_degree z hc hi,ite_eq_left h0])
    have hw : P.width i = 1 := by simp [Core.width,h0]
    exact ⟨q v,finite_exit hq (cell z hi (pos _ _)) (by rw [hv]; simp),
      fun _ => by rw [hv,image_singleton],fun _ _ _ _ _ _ _ _ => by omega⟩
  by_cases h1 : P.depth i = 1
  · have hw : P.width i = 2 := by simp [Core.width,h1]
    have ht : 1 < P.width i := by omega
    obtain ⟨b,hb,h⟩ := leaf hc hq (cell z hi ht) (y := f (i,0)) (by
      rw [z.adj _ hi _ ht]
      simp [Core.inner,h1])
    refine ⟨b,hb,fun he => (h0 he).elim,fun g ho hf ha hg j hj hj' => ?_⟩
    obtain rfl : j = 1 := by omega
    exact h g ho (by rw [hg _ hj hj']; simp [arm,h1]) hf ha
  have hd : P.depth i = 2 := by omega
  have hw : P.width i = 4 := by simp [Core.width,hd]
  have endLeaf (j : ℕ) (hj : 2 ≤ j) (hj' : j < P.width i) :=
    leaf hc hq (cell z hi hj') (y := f (i,1)) (by
      rw [z.adj _ hi _ hj']
      simp [Core.inner,show j ≠ 0 by omega,show j ≠ 1 by omega])
  obtain ⟨u,_,hu⟩ := endLeaf 2 le_rfl (by omega)
  obtain ⟨v,_,hv⟩ := endLeaf 3 (by decide) (by omega)
  obtain ⟨b,hb,hbu,hbv⟩ := sight_avoid u v
  refine ⟨b,hb,fun he => (h0 he).elim,fun g ho hf ha hg j hj hj' => ?_⟩
  have e1 : g (f (i,1)) = b := by rw [hg 1 (by decide) (by omega)]; simp [arm,hd]
  have e2 : g (f (i,2)) = topHue := by rw [hg 2 (by decide) (by omega)]; rfl
  have e3 : g (f (i,3)) = topHue := by rw [hg 3 (by decide) (by omega)]; rfl
  rcases show j = 1 ∨ j = 2 ∨ j = 3 by omega with rfl | rfl | rfl
  · exact stem z hi hd hf (by rwa [e1]) (by rwa [e1]) e2 e3
  · exact hu g ho e2 (by rwa [e1]) (by rwa [e1])
  exact hv g ho e3 (by rwa [e1]) (by rwa [e1])

private theorem root (hc : G.Cubic) (hi : i < P.rows.length)
    {c e : ℕ → Hue} (hl : LegalOn P.rows c)
    (hp : P.Port i → (c i = topHue ↔ P.depth i = 0) ∧ c i ≠ e i ∧
      (insert (if P.depth i = 1 then topHue else e i) ((typed P.rows i).image c)).card = 2)
    (ho : ∀ v ∉ S, g v = q v) (hn : ∀ k < P.rows.length, g (f (k,0)) = c k)
    (ha : 1 < P.width i → g (f (i,1)) = arm (P.depth i) (e i) 1)
    (he : P.Port i → P.depth i = 0 → (G.nb (f (i,0)) \ S).image q = {e i}) :
    Good G S g (f (i,0)) := by
  let D := (typed P.rows i).image c
  have hrow : ((((typed P.rows i).image fun k => (k,0)).image f).image g) = D := by
    rw [image_image,image_image]
    exact image_congr fun k hk => hn k (mem_range.mp (z.sound.wf _ hi hk))
  have hv : (G.nb (f (i,0)) ∩ S).image g =
      if 1 < P.width i then insert (if P.depth i = 1 then topHue else e i) D else D := by
    rw [z.adj _ hi _ (pos _ _),Core.inner,ite_eq_left rfl]
    split
    · rename_i hw
      rw [union_singleton,image_insert,image_insert,hrow,ha hw]
      rfl
    rw [union_empty,hrow]
  obtain ⟨hx,hy⟩ := hl _ hi
  by_cases hd : P.depth i = 0
  · have hport : P.Port i := ⟨hi,by omega⟩
    obtain ⟨ht,hne,hc'⟩ := hp hport
    have hseen : (G.nb (f (i,0))).image g = insert (e i) D := by
      have hw : ¬ 1 < P.width i := by simp [Core.width,hd]
      have hf : (G.nb (f (i,0)) \ S).image g = {e i} :=
        (image_congr fun v hv => ho v (mem_sdiff.mp hv).2).trans (he hport hd)
      rw [ite_eq_right hw] at hv
      rw [← union_singleton,← hv,← hf,← image_union]
      congr 1
      ext
      simp only [mem_union,mem_inter,mem_sdiff]
      tauto
    rw [ite_eq_right (show P.depth i ≠ 1 by omega)] at hc'
    unfold Good
    rw [hseen,hn _ hi]
    exact ⟨.inr (ht.mpr hd),fun h => (mem_insert.mp h).elim hne hx,hc'⟩
  have hs : G.nb (f (i,0)) ⊆ S :=
    sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by rw [root_degree z hc hi,ite_eq_right hd]))
  rw [inter_eq_left.mpr hs] at hv
  refine ⟨.inl hs,?_⟩
  rw [hv,hn _ hi]
  by_cases ht : P.depth i < 3
  · obtain ⟨htop,hne,hc'⟩ := hp ⟨hi,ht⟩
    have hw : 1 < P.width i := by unfold Core.width; split_ifs <;> omega
    rw [ite_eq_left hw]
    refine ⟨fun h => ?_,hc'⟩
    have h' := (mem_insert.mp h).resolve_right hx
    split at h'
    · exact hd (htop.mp h')
    exact hne h'
  have hw : ¬ 1 < P.width i := by unfold Core.width; split_ifs <;> omega
  rw [ite_eq_right hw]
  exact ⟨hx,hy (by rw [z.sound.sizes _ hi,ite_eq_right ht])⟩

private theorem extend (hc : G.Cubic) (hq : (G.restrict (G.verts \ S)).Marked q)
    (ho : ∀ v ∉ S, g v = q v)
    (hh : ∀ i < P.rows.length, ∀ j < P.width i, Good G S g (f (i,j))) : G.Filled := by
  have ok (v : V) (hv : v ∈ G.verts) (hn : v ∉ G.verts \ S) : Good G S g v := by
    have hs : v ∈ S := by_contra fun h => hn (mem_sdiff.mpr ⟨hv,h⟩)
    rw [z.cover] at hs
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hs
    exact hh i (coord.mp hij).1 j (coord.mp hij).2
  refine ⟨g,hq.extend_top (fun _ h => ho _ (mem_sdiff.mp h).2) ?_ ?_⟩
  · intro v hv x hx hn
    exact (ok x (G.sub hx) hn).1.resolve_left (fun h => (mem_sdiff.mp hv).2 (h (G.symm hx)))
  intro v hv hn
  obtain ⟨_,ht,hh⟩ := ok v hv hn
  rw [Frame.Local,ite_eq_left (hc _ hv)]
  exact ⟨fun x hx he => ht (mem_image.mpr ⟨x,hx,he.symm⟩),hh⟩

end CageFill
open CageFill

theorem Cage.fill (z : Cage G P S f) (hc : G.Cubic) (h : P.Versatile)
    (hz : (G.restrict (G.verts \ S)).Filled) : G.Filled := by
  classical
  obtain ⟨q,hq⟩ := hz
  choose! e he hi0 hrest using parameter z hc hq
  obtain ⟨c,hl,hp⟩ := h e he
  let a (p : ℕ × ℕ) := if p.2 = 0 then c p.1 else arm (P.depth p.1) (e p.1) p.2
  let g (v : V) := if v ∈ S then a (Function.invFunOn f (↑P.cells : Set (ℕ × ℕ)) v) else q v
  have ho (v : V) (hv : v ∉ S) : g v = q v := ite_eq_right hv
  have hin (i : ℕ) (hi : i < P.rows.length) (j : ℕ) (hj : j < P.width i) :
      g (f (i,j)) = a (i,j) :=
    (ite_eq_left (cell z hi hj)).trans
      (congrArg a (z.inj.leftInvOn_invFunOn (coord.mpr ⟨hi,hj⟩)))
  have hn (i : ℕ) (hi : i < P.rows.length) : g (f (i,0)) = c i := hin i hi 0 (pos _ _)
  refine CageFill.extend z hc hq ho (fun i hi j hj => ?_)
  have ha (k : ℕ) (hk : 0 < k) (hk' : k < P.width i) :
      g (f (i,k)) = arm (P.depth i) (e i) k :=
    (hin _ hi _ hk').trans (ite_eq_right (Nat.ne_of_gt hk))
  rcases Nat.eq_zero_or_pos j with rfl | hj'
  · exact root z hc hi hl (hp i) ho hn (ha 1 (by decide)) (hi0 i)
  have hs : P.depth i ≠ 0 ∧ P.depth i < 3 := by
    unfold Core.width at hj
    split_ifs at hj <;> omega
  have hport : P.Port i := ⟨hi,hs.2⟩
  obtain ⟨ht,he,_⟩ := hp i hport
  exact hrest i hport g ho (by rw [hn _ hi]; exact mt ht.mp hs.1)
    (by rwa [hn _ hi]) ha j hj' hj

end Chroma.Ten
end

/- CagePlace -/
section
/-! Extend a copy of the core to the induced subgraph used for recolouring.
Short paths in the exterior separate all distinct branches. -/
namespace Chroma.Ten
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {P : Core} {v : ℕ → V}

namespace CagePlace
variable {x y z : V} {t n i j k l : ℕ} {w : ℕ → V}

structure Setup (G : Frame V) (P : Core) (v : ℕ → V) : Prop where
  cubic : G.Cubic
  sound : P.Sound
  copy : G.Copy P.rows v
  peace : Peace G P v
  straight : Straight G P v

def Outside (P : Core) (v : ℕ → V) (x : V) : Prop :=
  ∀ a < P.rows.length, x ≠ v a

structure Path (G : Frame V) (x y : V) (t : ℕ) (w : ℕ → V) : Prop where
  first : w 0 = x
  last : w t = y
  inj : ∀ a ≤ t, ∀ b ≤ t, w a = w b → a = b
  edge : ∀ a < t, w (a+1) ∈ G.nb (w a)

def Reach (G : Frame V) (P : Core) (v : ℕ → V) (i : ℕ) (x : V) (n : ℕ) : Prop :=
  ∃ t ≤ n, ∃ w, Path G (v i) x t w ∧ ∀ a, 0 < a → a ≤ t → Outside P v (w a)

omit [DecidableEq V] in
theorem Path.append (p : Path G x y t w) (e : z ∈ G.nb y)
    (new : ∀ a ≤ t, w a ≠ z) :
    Path G x z (t+1) (fun a => if a ≤ t then w a else z) := by
  refine ⟨by simp [p.first], by simp, ?_, ?_⟩
  · intro a ha b hb eq
    split_ifs at eq with h g g
    · exact p.inj _ h _ g eq
    · exact (new _ h eq).elim
    · exact (new _ g eq.symm).elim
    omega
  intro a ha
  rw [ite_eq_left (show a ≤ t by omega)]
  split
  · exact p.edge _ (by omega)
  rw [show a = t by omega, p.last]
  exact e

omit [DecidableEq V] in
theorem start : Reach G P v i (v i) 0 :=
  ⟨0,le_rfl,fun _ => v i,⟨rfl,rfl,by intros; omega,by intros; omega⟩,by intros; omega⟩

omit [DecidableEq V] in
theorem Reach.mono (r : Reach G P v i x t) (h : t ≤ n) : Reach G P v i x n := by
  obtain ⟨u,hu,q⟩ := r
  exact ⟨u,hu.trans h,q⟩

/- A repeated vertex allows truncation in place of the final step. -/
omit [DecidableEq V] in
theorem Reach.step (r : Reach G P v i x n) (o : Outside P v y) (e : y ∈ G.nb x) :
    Reach G P v i y (n+1) := by
  obtain ⟨t,ht,w,p,f⟩ := r
  by_cases seen : ∃ a ≤ t, w a = y
  · obtain ⟨a,ha,eq⟩ := seen
    exact ⟨a,by omega,w,⟨p.first,eq,
      fun b hb c hc => p.inj b (hb.trans ha) c (hc.trans ha),
      fun b hb => p.edge b (hb.trans_le ha)⟩,fun b hb hb' => f b hb (hb'.trans ha)⟩
  refine ⟨t+1,by omega,_,p.append e (fun a ha eq => seen ⟨a,ha,eq⟩),?_⟩
  intro a ha _
  split
  · exact f a ha (by assumption)
  exact o

namespace Setup
variable (s : Setup G P v)
include s

theorem actual (hi : i < P.rows.length) : v i ∈ G.verts :=
  s.copy.verts (mem_image_of_mem v (mem_range.mpr hi))

theorem count (hi : i < P.rows.length) :
    ((typed P.rows i).image v).card = if P.depth i < 3 then 2 else 3 := by
  rw [← s.sound.sizes i hi]
  exact card_image_of_injOn (s.copy.inj.mono
    (show ↑(typed P.rows i) ⊆ (↑(range P.rows.length) : Set ℕ) from s.sound.wf i hi))

theorem port (hi : i < P.rows.length) (e : x ∈ G.nb (v i))
    (extra : x ∉ (typed P.rows i).image v) : P.Port i := by
  refine ⟨hi,?_⟩
  by_contra h
  have full := eq_of_subset_of_card_le (s.copy.nb i hi)
    (by rw [s.count hi,ite_eq_right h]; exact G.bound _)
  exact extra (full.symm ▸ e)

theorem port_out (hi : i < P.rows.length) (e : x ∈ G.nb (v i))
    (o : Outside P v x) : P.Port i := by
  apply s.port hi e
  intro h
  obtain ⟨a,ha,eq⟩ := mem_image.mp h
  exact o a (mem_range.mp (s.sound.wf i hi ha)) eq.symm

theorem distance (hi : P.Port i) (hj : P.Port j) (ne : i ≠ j)
    (r : Reach G P v i x n) (e : v j ∈ G.nb x)
    (new : x = v i → j ∉ typed P.rows i) :
    P.depth i + P.depth j + 2 ≤ n + 1 := by
  obtain ⟨t,ht,w,p,f⟩ := r
  have unseen (a : ℕ) (ha : a ≤ t) : w a ≠ v j := by
    rcases Nat.eq_zero_or_pos a with rfl | pos
    · intro eq
      exact ne (s.copy.inj (mem_range.mpr hi.1) (mem_range.mpr hj.1) (p.first.symm.trans eq))
    exact f a pos ha j hj.1
  have b := p.append e unseen
  apply le_trans (b := t+1) _ (Nat.succ_le_succ ht)
  apply s.peace i j _ (fun a => if a ≤ t then w a else v j)
  refine ⟨hi,hj,ne,by omega,b.first,b.last,?_,b.edge,?_,?_⟩
  · intro a ha d hd
    exact b.inj _ (Nat.le_of_lt_succ (mem_range.mp ha)) _
      (Nat.le_of_lt_succ (mem_range.mp hd))
  · intro a h h'
    have ha := Nat.le_of_lt_succ h'
    rw [ite_eq_left ha]
    exact f a h ha
  intro eq
  apply new
  have last := p.last
  rw [show t = 0 by omega] at last
  exact last.symm.trans p.first

theorem induced (hi : i < P.rows.length) (hj : j < P.rows.length)
    (e : v j ∈ G.nb (v i)) : j ∈ typed P.rows i := by
  by_contra h
  have a := s.port hi e (by
    intro m
    obtain ⟨k,hk,hv⟩ := mem_image.mp m
    have eq := s.copy.inj (s.sound.wf i hi hk) (mem_range.mpr hj) hv
    exact h (eq ▸ hk))
  have b := s.port hj (G.symm e) (by
    intro m
    obtain ⟨k,hk,hv⟩ := mem_image.mp m
    have eq := s.copy.inj (s.sound.wf j hj hk) (mem_range.mpr hi) hv
    exact h (s.sound.flip j hj i (eq ▸ hk)))
  have := s.distance a b (fun eq => G.ne e (congrArg v eq)) start e (fun _ => h)
  omega

end Setup

/-- An added vertex and its one- or two-edge attachment. -/
structure Branch (G : Frame V) (P : Core) (v : ℕ → V) (i : ℕ) (x : V) : Prop where
  port : P.Port i
  out : Outside P v x
  via : (0 < P.depth i ∧ x ∈ G.nb (v i)) ∨
    (P.depth i = 2 ∧ ∃ z, Outside P v z ∧ z ∈ G.nb (v i) ∧ x ∈ G.nb z)

omit [DecidableEq V] in
theorem Branch.reach (b : Branch G P v i x) : Reach G P v i x (P.depth i) := by
  rcases b.via with ⟨h,e⟩ | ⟨h,z,o,e,f⟩
  · exact (start.step b.out e).mono h
  exact ((start.step o e).step b.out f).mono h.ge

omit [DecidableEq V] in
theorem Branch.actual (b : Branch G P v i x) : x ∈ G.verts := by
  rcases b.via with ⟨_,e⟩ | ⟨_,_,_,_,e⟩ <;> exact G.sub e

namespace Setup
variable (s : Setup G P v)
include s

theorem anchor (b : Branch G P v i x) (hj : j < P.rows.length)
    (e : v j ∈ G.nb x) : i = j := by
  by_contra ne
  have := s.distance b.port (s.port_out hj (G.symm e) b.out) ne b.reach e
    (fun eq => (b.out i b.port.1 eq).elim)
  omega

theorem separate (a : Branch G P v i x) (b : Branch G P v j y)
    (e : x = y ∨ y ∈ G.nb x) : i = j := by
  by_contra ne
  have r : Reach G P v i y (P.depth i + 1) := by
    rcases e with rfl | e
    · exact a.reach.mono (by omega)
    exact a.reach.step b.out e
  rcases b.via with ⟨h,f⟩ | ⟨h,z,o,f,g⟩
  · have := s.distance a.port b.port ne r (G.symm f) (fun eq => (b.out i a.port.1 eq).elim)
    omega
  have := s.distance a.port b.port ne (r.step o (G.symm g)) (G.symm f)
    (fun eq => (o i a.port.1 eq).elim)
  omega

end Setup

theorem active : 1 < P.width i ↔ P.depth i = 1 ∨ P.depth i = 2 := by
  unfold Core.width
  split_ifs <;> omega

theorem levels (h : j < P.width i) (hj : 1 < j) :
    P.depth i = 2 ∧ (j = 2 ∨ j = 3) := by
  unfold Core.width at h
  split_ifs at h <;> omega

structure Fan (G : Frame V) (P : Core) (v : ℕ → V) (i : ℕ) (x a b : V) : Prop where
  edge : x ∈ G.nb (v i)
  out : Outside P v x
  left : a ∈ G.nb x ∧ a ≠ v i
  right : b ∈ G.nb x ∧ b ≠ v i
  apart : a ≠ b

theorem Setup.fan (s : Setup G P v) (hi : i < P.rows.length) (hw : 1 < P.width i) :
    ∃ x a b, Fan G P v i x a b := by
  have hd : P.depth i < 3 := by have := active.mp hw; omega
  have diff : (G.nb (v i) \ (typed P.rows i).image v).card = 1 := by
    rw [card_sdiff_of_subset (s.copy.nb i hi),s.cubic _ (s.actual hi),
      s.count hi,ite_eq_left hd]
  obtain ⟨x,hx⟩ := card_eq_one.mp diff
  obtain ⟨e,hn⟩ := mem_sdiff.mp (hx.symm ▸ mem_singleton_self x :
    x ∈ G.nb (v i) \ (typed P.rows i).image v)
  have hpair : ((G.nb x).erase (v i)).card = 2 := by
    rw [card_erase_of_mem (G.symm e),s.cubic _ (G.sub e)]
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp hpair
  have ha : a ∈ (G.nb x).erase (v i) := by rw [eq]; simp
  have hb : b ∈ (G.nb x).erase (v i) := by rw [eq]; simp
  refine ⟨x,a,b,e,?_,(mem_erase.mp ha).symm,(mem_erase.mp hb).symm,ne⟩
  intro j hj h
  subst x
  exact hn (mem_image_of_mem v (s.induced hi hj e))

structure Layout (G : Frame V) (P : Core) (v : ℕ → V) (f : ℕ × ℕ → V) : Prop
    extends Setup G P v where
  root : ∀ i, f (i,0) = v i
  fan : ∀ i < P.rows.length, 1 < P.width i →
    Fan G P v i (f (i,1)) (f (i,2)) (f (i,3))

theorem Setup.layout (s : Setup G P v) : ∃ f, Layout G P v f := by
  let _ : Nonempty V := ⟨v 0⟩
  have h (i : ℕ) (hi : i < P.rows.length) (hw : 1 < P.width i) := s.fan hi hw
  choose! X A B hv using h
  refine ⟨fun z => if z.2 = 0 then v z.1 else if z.2 = 1 then X z.1
    else if z.2 = 2 then A z.1 else B z.1, s, fun _ => rfl, ?_⟩
  exact hv

namespace Layout
variable {f : ℕ × ℕ → V} (s : Layout G P v f)
include s

theorem hub (hi : i < P.rows.length) (hw : 1 < P.width i) :
    Branch G P v i (f (i,1)) := by
  have t := s.fan i hi hw
  have := active.mp hw
  exact ⟨⟨hi,by omega⟩,t.out,.inl ⟨by omega,t.edge⟩⟩

theorem son (hi : i < P.rows.length) (hj : j < P.width i) (hl : 1 < j) :
    f (i,j) ∈ G.nb (f (i,1)) ∧ f (i,j) ≠ v i := by
  have t := s.fan i hi (hl.trans hj)
  rcases (levels hj hl).2 with rfl | rfl
  · exact t.left
  exact t.right

theorem branch (hi : i < P.rows.length) (hj : j < P.width i) (hj' : 0 < j) :
    Branch G P v i (f (i,j)) := by
  rcases (show 1 ≤ j from hj').eq_or_lt with eq | h
  · subst j
    exact s.hub hi hj
  have b := s.hub hi (h.trans hj)
  have t := s.fan i hi (h.trans hj)
  obtain ⟨e,ne⟩ := s.son hi hj h
  refine ⟨b.port,?_,.inr ⟨(levels hj h).1,_,t.out,t.edge,e⟩⟩
  intro a ha eq
  rw [eq] at e
  have hia := s.toSetup.anchor b ha e
  exact ne (eq.trans (congrArg v hia.symm))

theorem apart (hi : i < P.rows.length) (hj : j < P.width i)
    (hk : k < P.rows.length) (hl : l < P.width k)
    (e : f (i,j) = f (k,l) ∨ f (k,l) ∈ G.nb (f (i,j))) :
    i = k ∨ (j = 0 ∧ l = 0) := by
  rcases Nat.eq_zero_or_pos j with rfl | h
  · rcases Nat.eq_zero_or_pos l with rfl | g
    · exact .inr ⟨rfl,rfl⟩
    have b := s.branch hk hl g
    rw [s.root] at e
    rcases e with e | e
    · exact (b.out i hi e.symm).elim
    exact .inl (s.toSetup.anchor b hi (G.symm e)).symm
  have a := s.branch hi hj h
  rcases Nat.eq_zero_or_pos l with rfl | g
  · rw [s.root] at e
    rcases e with e | e
    · exact (a.out k hk e).elim
    exact .inl (s.toSetup.anchor a hk e)
  exact .inl (s.toSetup.separate a (s.branch hk hl g) e)

end Layout

theorem cell : (i,j) ∈ P.cells ↔ i < P.rows.length ∧ j < P.width i := by
  simp [Core.cells]

def Spokes (j l : ℕ) : Prop := (j = 1 ∧ l ≠ 1) ∨ (j ≠ 1 ∧ l = 1)

theorem inner (hj : j < P.width i) :
    (k,l) ∈ P.inner i j ↔
      (j = 0 ∧ l = 0 ∧ k ∈ typed P.rows i) ∨ (k = i ∧ l < P.width i ∧ Spokes j l) := by
  rcases Nat.eq_zero_or_pos j with rfl | h
  · have im : (k,l) ∈ ((typed P.rows i).image fun a => (a,0)) ↔
        l = 0 ∧ k ∈ typed P.rows i := by simp [eq_comm,and_comm]
    rw [Core.inner,ite_eq_left rfl,mem_union,im]
    apply or_congr (by simp)
    by_cases hw : 1 < P.width i <;> simp [hw,Spokes] <;> omega
  rcases (show 1 ≤ j from h).eq_or_lt with eq | g
  · subst j
    rcases active.mp hj with h | h <;> simp [Core.inner,Core.width,h,Spokes] <;> omega
  simp [Core.inner,h.ne',g.ne',Spokes]
  omega

namespace Layout
variable {f : ℕ × ℕ → V} (s : Layout G P v f)
include s

theorem spoke (hi : i < P.rows.length) (hw : 1 < P.width i) (hj : j < P.width i)
    (h : j ≠ 1) : f (i,j) ∈ G.nb (f (i,1)) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj'
  · rw [s.root]
    exact G.symm (s.fan i hi hw).edge
  exact (s.son hi hj (by omega)).1

theorem touching (hi : i < P.rows.length) (hj : j < P.width i) (hl : l < P.width i) :
    f (i,l) ∈ G.nb (f (i,j)) ↔ Spokes j l := by
  constructor
  · intro e
    have ne : j ≠ l := by rintro rfl; exact G.loop _ e
    by_cases h : j = 1
    · exact .inl ⟨h,by omega⟩
    by_cases g : l = 1
    · exact .inr ⟨h,g⟩
    have hw : 1 < P.width i := by omega
    have hd : P.depth i = 2 := by
      by_cases b : 1 < j
      · exact (levels hj b).1
      exact (levels hl (by omega)).1
    have t := s.fan i hi hw
    have hn := s.straight i hi hd _ t.edge (by
      intro m
      obtain ⟨a,ha,eq⟩ := mem_image.mp m
      exact t.out a (mem_range.mp (s.sound.wf i hi ha)) eq.symm)
    exact (hn ⟨_,s.spoke hi hw hj h,_,s.spoke hi hw hl g,e⟩).elim
  rintro (⟨rfl,h⟩ | ⟨h,rfl⟩)
  · exact s.spoke hi hj hl h
  exact G.symm (s.spoke hi hl hj h)

theorem same (hi : i < P.rows.length) (hj : j < P.width i) (hl : l < P.width i)
    (e : f (i,j) = f (i,l)) : j = l := by
  by_contra ne
  have hw : 1 < P.width i := by omega
  by_cases h : j = 0
  · subst j
    exact (s.branch hi hl (by omega)).out i hi (e.symm.trans (s.root _))
  by_cases g : l = 0
  · subst l
    exact (s.branch hi hj (by omega)).out i hi (e.trans (s.root _))
  by_cases a : j = 1
  · exact G.ne ((s.touching hi hj hl).mpr (.inl ⟨a,by omega⟩)) e
  by_cases b : l = 1
  · exact G.ne ((s.touching hi hj hl).mpr (.inr ⟨a,b⟩)) e
  have t := s.fan i hi hw
  rcases (levels hj (by omega)).2 with rfl | rfl <;>
    rcases (levels hl (by omega)).2 with rfl | rfl
  · exact ne rfl
  · exact t.apart e
  · exact t.apart e.symm
  exact ne rfl

theorem inj : Set.InjOn f (↑P.cells : Set (ℕ × ℕ)) := by
  rintro ⟨i,j⟩ ha ⟨k,l⟩ hb e
  obtain ⟨hi,hj⟩ := cell.mp ha
  obtain ⟨hk,hl⟩ := cell.mp hb
  rcases s.apart hi hj hk hl (.inl e) with rfl | ⟨rfl,rfl⟩
  · rw [s.same hi hj hl e]
  rw [s.root,s.root] at e
  rw [s.copy.inj (mem_range.mpr hi) (mem_range.mpr hk) e]

theorem sub : P.cells.image f ⊆ G.verts := by
  intro x hx
  obtain ⟨⟨i,j⟩,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨hi,hj⟩ := cell.mp ha
  rcases Nat.eq_zero_or_pos j with rfl | h
  · rw [s.root]
    exact s.toSetup.actual hi
  exact (s.branch hi hj h).actual

theorem edge_iff (hi : i < P.rows.length) (hj : j < P.width i) :
    (k,l) ∈ P.inner i j ↔ (k,l) ∈ P.cells ∧ f (k,l) ∈ G.nb (f (i,j)) := by
  rw [inner hj,cell]
  constructor
  · rintro (⟨rfl,rfl,hk⟩ | ⟨rfl,hl,sp⟩)
    · rw [s.root,s.root]
      refine ⟨⟨mem_range.mp (s.sound.wf i hi hk),?_⟩,s.copy.nb i hi (mem_image_of_mem _ hk)⟩
      unfold Core.width
      split_ifs <;> omega
    exact ⟨⟨hi,hl⟩,(s.touching hi hj hl).mpr sp⟩
  rintro ⟨⟨hk,hl⟩,e⟩
  rcases s.apart hi hj hk hl (.inr e) with rfl | ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,hl,(s.touching hi hj hl).mp e⟩
  rw [s.root,s.root] at e
  exact .inl ⟨rfl,rfl,s.toSetup.induced hi hk e⟩

theorem adj (hi : i < P.rows.length) (hj : j < P.width i) :
    G.nb (f (i,j)) ∩ P.cells.image f = (P.inner i j).image f := by
  ext x
  constructor
  · intro h
    obtain ⟨e,b⟩ := mem_inter.mp h
    obtain ⟨⟨k,l⟩,m,rfl⟩ := mem_image.mp b
    exact mem_image_of_mem _ ((s.edge_iff hi hj).mpr ⟨m,e⟩)
  intro h
  obtain ⟨⟨k,l⟩,m,rfl⟩ := mem_image.mp h
  obtain ⟨b,e⟩ := (s.edge_iff hi hj).mp m
  exact mem_inter.mpr ⟨e,mem_image_of_mem _ b⟩

end Layout
end CagePlace

theorem place (hc : G.Cubic) (p : P.Sound) (c : G.Copy P.rows v)
    (q : Peace G P v) (h : Straight G P v) :
    ∃ S f, Cage G P S f ∧ ∀ i < P.rows.length, f (i,0) = v i := by
  obtain ⟨f,s⟩ := CagePlace.Setup.layout ⟨hc,p,c,q,h⟩
  exact ⟨_,f,⟨p,s.sub,rfl,s.inj,fun _ hi _ hj => s.adj hi hj⟩,fun i _ => s.root i⟩

end Chroma.Ten
end

/- OctGrowDef -/
section
namespace Chroma.Oct

def earIndex (n i j t k : ℕ) : ℕ :=
  if k = 0 then i else if k = t then j else n + (k-1)

/-- Append neighbours to the old rows. List each new row in path order. -/
def addEar (R : Table) (i j t : ℕ) : Table :=
  if t = 0 then R else
    let e := earIndex R.length i j t
    R.mapIdx (fun a r =>
      if a = i then r ++ [e 1] else if a = j then r ++ [e (t-1)] else r) ++
    (List.range (t-1)).map (fun k => [e k, e (k+2)])

/-- Attach an outside triangle by one edge. -/
def addTri (R : Table) (i : ℕ) : Table :=
  let n := R.length
  R.mapIdx (fun a r => if a = i then r ++ [n] else r) ++
    [[i,n+1,n+2],[n,n+2],[n,n+1]]

end Chroma.Oct
end

/- OctPlugDef -/
section
namespace Chroma.Oct

/-- Add a single point or a triangle on three old vertices in increasing order. -/
def addPlug (R : Table) (i j k : ℕ) (tri : Bool) : Table :=
  let n := R.length
  let y := if tri then n+1 else n
  let z := if tri then n+2 else n
  R.mapIdx (fun a r =>
    if a = i then r ++ [n] else if a = j then r ++ [y] else if a = k then r ++ [z] else r) ++
  (if tri then [[i,y,z],[j,n,z],[k,n,y]] else [[i,j,k]])

end Chroma.Oct
end

/- OctGrow -/
section
/-! An arbitrary core copy gives either a placed cage, an extra short ear,
or a disjoint triangle attached at a depth-two port. -/
namespace Chroma.Oct
open Ten Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {P : Core} {v : ℕ → V}

namespace Growth
variable {i j t : ℕ} {w : ℕ → V}

def extend (n : ℕ) (v w : ℕ → V) (k : ℕ) : V :=
  if k < n then v k else w (k - n)

omit [DecidableEq V] in
theorem old {n k : ℕ} (h : k < n) : extend n v w k = v k := ite_eq_left h

omit [DecidableEq V] in
theorem new (n k : ℕ) : extend n v w (n + k) = w k := by simp [extend]

/-- Verify the old and new rows separately, reusing all old adjacencies. -/
theorem enlarge (h : P.Sound) (c : G.Copy P.rows v)
    (f : ℕ → List ℕ → List ℕ) (T : Table) (u : ℕ → V)
    (hv : ∀ a < T.length, u a ∈ G.verts)
    (hf : ∀ a < T.length, ∀ b < P.rows.length, u a ≠ v b)
    (hu : ∀ a < T.length, ∀ b < T.length, u a = u b → a = b)
    (hr : ∀ a < P.rows.length, ∀ b ∈ f a (P.rows[a]?.getD []),
       b ∈ P.rows[a]?.getD [] ∨ extend P.rows.length v u b ∈ G.nb (v a))
    (hs : ∀ a < T.length, ∀ b ∈ T[a]?.getD [],
       extend P.rows.length v u b ∈ G.nb (u a)) :
    G.Copy (P.rows.mapIdx f ++ T) (extend P.rows.length v u) := by
  have len : (P.rows.mapIdx f ++ T).length = P.rows.length + T.length := by simp
  constructor
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    rw [mem_range,len] at ha
    by_cases h₁ : a < P.rows.length
    · rw [old h₁]
      exact c.verts (mem_image_of_mem _ (mem_range.mpr h₁))
    rw [extend,ite_eq_right h₁]
    exact hv _ (by omega)
  · intro a ha b hb he
    have h₁ := mem_range.mp ha
    have h₂ := mem_range.mp hb
    rw [len] at h₁ h₂
    unfold extend at he
    split_ifs at he with p q q
    · exact c.inj (mem_range.mpr p) (mem_range.mpr q) he
    · exact (hf _ (by omega) _ p he.symm).elim
    · exact (hf _ (by omega) _ q he).elim
    have := hu _ (by omega) _ (by omega) he
    omega
  intro a ha x hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
  rw [len] at ha
  rw [typed,List.mem_toFinset] at hb
  by_cases h₁ : a < P.rows.length
  · rw [List.getElem?_append_left (by simpa using h₁),List.getElem?_mapIdx,
        List.getElem?_eq_getElem h₁] at hb
    rw [old h₁]
    rcases hr _ h₁ b (by rw [List.getElem?_eq_getElem h₁]; exact hb) with e | e
    · have m : b ∈ typed P.rows a := List.mem_toFinset.mpr e
      rw [old (mem_range.mp (h.wf _ h₁ m))]
      exact c.nb _ h₁ (mem_image_of_mem _ m)
    exact e
  rw [List.getElem?_append_right (by simp; omega),List.length_mapIdx] at hb
  rw [show extend P.rows.length v u a = u (a - P.rows.length) from ite_eq_right h₁]
  exact hs _ (by omega) b hb

omit [DecidableEq V] in
theorem along (e : Extra G P v i j t w) {k : ℕ} (hk : k ≤ t) :
    extend P.rows.length v (fun a => w (a+1)) (earIndex P.rows.length i j t k) = w k := by
  unfold earIndex
  split
  · subst k
    exact (old e.left.1).trans e.first.symm
  split
  · subst k
    exact (old e.right.1).trans e.last.symm
  rw [new]
  exact congrArg w (by omega)

theorem copyEar (h : P.Sound) (c : G.Copy P.rows v) (e : Extra G P v i j t w) :
    ∃ u, G.Copy (addEar P.rows i j t) u := by
  have ht := e.pos
  rw [addEar,ite_eq_right ht.ne']
  refine ⟨_,enlarge h c _ _ (fun a => w (a+1)) ?_ ?_ ?_ ?_ ?_⟩
  · intro a ha
    simp only [List.length_map,List.length_range] at ha
    exact G.sub (e.edge _ (by omega))
  · intro a ha
    simp only [List.length_map,List.length_range] at ha
    exact e.outside _ (by omega) (by omega)
  · intro a ha b hb he
    simp only [List.length_map,List.length_range] at ha hb
    exact Nat.succ.inj (e.inj (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) he)
  · intro a ha b hb
    split_ifs at hb with h₁ h₂
    · rcases List.mem_append.mp hb with m | m
      · exact .inl m
      right
      rw [List.mem_singleton.mp m,along e ht,h₁,← e.first]
      exact e.edge 0 ht
    · rcases List.mem_append.mp hb with m | m
      · exact .inl m
      right
      rw [List.mem_singleton.mp m,along e (by omega),h₂,← e.last]
      have := e.edge (t-1) (by omega)
      rw [Nat.sub_add_cancel ht] at this
      exact G.symm this
    exact .inl hb
  intro a ha b hb
  simp only [List.length_map,List.length_range] at ha
  rw [List.getElem?_map,List.getElem?_eq_getElem (by simpa using ha),List.getElem_range] at hb
  simp at hb
  rcases hb with rfl | rfl
  · rw [along e (by omega)]
    exact G.symm (e.edge a (by omega))
  rw [along e (by omega)]
  exact e.edge (a+1) (by omega)

omit [DecidableEq V] in
theorem reverse (h : P.Sound) (e : Extra G P v i j t w) :
    Extra G P v j i t (fun k => w (t-k)) := by
  refine ⟨e.right,e.left,e.ne.symm,e.pos,e.last,by simpa using e.first,?_,?_,?_,?_⟩
  · intro a ha b hb eq
    have he := e.inj (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) eq
    have := mem_range.mp ha
    have := mem_range.mp hb
    omega
  · intro k hk
    have q := e.edge (t-(k+1)) (by omega)
    rw [show t-(k+1)+1 = t-k by omega] at q
    exact G.symm q
  · intro k h₁ h₂
    exact e.outside _ (by omega) (by omega)
  exact fun ht m => e.fresh ht (h.flip _ e.right.1 _ m)

theorem copyTri (h : P.Sound) (c : G.Copy P.rows v) (hi : i < P.rows.length)
    {x y z : V} (ex : x ∈ G.nb (v i)) (ey : y ∈ G.nb x) (ez : z ∈ G.nb x)
    (eyz : z ∈ G.nb y) (ox : CagePlace.Outside P v x) (oy : CagePlace.Outside P v y)
    (oz : CagePlace.Outside P v z) :
    ∃ r, G.Copy (addTri P.rows i) r := by
  let u : ℕ → V := fun a => if a = 0 then x else if a = 1 then y else z
  have hx : extend P.rows.length v u P.rows.length = x := new P.rows.length 0
  have hy : extend P.rows.length v u (P.rows.length+1) = y := new P.rows.length 1
  have hz : extend P.rows.length v u (P.rows.length+2) = z := new P.rows.length 2
  unfold addTri
  refine ⟨_,enlarge h c _ _ u ?_ ?_ ?_ ?_ ?_⟩
  · intro a ha
    change a < 3 at ha
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
    · exact G.sub ex
    · exact G.sub ey
    exact G.sub ez
  · intro a ha
    change a < 3 at ha
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
    · exact ox
    · exact oy
    exact oz
  · intro a ha b hb
    change a < 3 at ha
    change b < 3 at hb
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl <;>
      simp [u,G.ne ey,G.ne ez,G.ne eyz,(G.ne ey).symm,(G.ne ez).symm,(G.ne eyz).symm]
  · intro a ha b hb
    split at hb
    · rcases List.mem_append.mp hb with m | m
      · exact .inl m
      right
      subst a
      rw [List.mem_singleton.mp m,hx]
      exact ex
    exact .inl hb
  intro a ha b hb
  change a < 3 at ha
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · simp at hb
    rcases hb with rfl | rfl | rfl
    · rw [old hi]
      exact G.symm ex
    · rw [hy]
      exact ey
    rw [hz]
    exact ez
  · simp at hb
    rcases hb with rfl | rfl
    · rw [hx]
      exact G.symm ey
    rw [hz]
    exact eyz
  simp at hb
  rcases hb with rfl | rfl
  · rw [hx]
    exact G.symm ez
  rw [hy]
  exact G.symm eyz

/-- Ignore the second layer to apply the separation lemmas before knowing
whether triangles occur there. The induced core and its ports are unchanged. -/
def shallow (P : Core) : Core :=
  ⟨P.rows,P.types.map (fun d => if d = 2 then 1 else d)⟩

theorem shDepth (P : Core) (i : ℕ) :
    (shallow P).depth i = if P.depth i = 2 then 1 else P.depth i := by
  simp only [shallow,Core.depth,List.getElem?_map]
  let f := fun d : ℕ => if d = 2 then 1 else d
  have aux (o : Option ℕ) : (o.map f).getD 3 = f (o.getD 3) := by cases o <;> rfl
  exact aux P.types[i]?

theorem shPort (h : (shallow P).Port i) : P.Port i := by
  have := h.2
  rw [shDepth] at this
  exact ⟨h.1,by split at this <;> omega⟩

theorem separate (hc : G.Cubic) (h : P.Sound) (c : G.Copy P.rows v)
    (p : Peace G P v) : CagePlace.Setup G (shallow P) v := by
  refine ⟨hc,⟨h.live,h.wf,?_,h.flip⟩,c,?_,?_⟩
  · intro a ha
    change (typed P.rows a).card = _
    rw [h.sizes a ha,shDepth]
    split_ifs <;> omega
  · intro a b l r e
    have := p a b l r ⟨shPort e.left,shPort e.right,e.ne,e.pos,e.first,e.last,
      e.inj,e.edge,e.outside,e.fresh⟩
    rw [shDepth,shDepth]
    split_ifs <;> omega
  intro a _ hd
  rw [shDepth] at hd
  split at hd <;> omega

theorem attached (hc : G.Cubic) (h : P.Sound) (c : G.Copy P.rows v)
    (p : Peace G P v) (hi : i < P.rows.length) (d : P.depth i = 2)
    {x : V} (ex : x ∈ G.nb (v i)) (miss : x ∉ (typed P.rows i).image v)
    (tri : G.HasTri x) : ∃ u, G.Copy (addTri P.rows i) u := by
  have s := separate hc h c p
  have ox : CagePlace.Outside P v x := by
    intro a ha eq
    subst x
    exact miss (mem_image_of_mem v (s.induced hi ha ex))
  have dx : (shallow P).depth i = 1 := by rw [shDepth,d]; rfl
  have branch : CagePlace.Branch G (shallow P) v i x :=
    ⟨⟨hi,by omega⟩,ox,.inl ⟨by omega,ex⟩⟩
  have count : ((typed P.rows i).image v).card = 2 := by
    have he := s.count (i := i) hi
    rw [dx] at he
    exact he
  have full := eq_of_subset_of_card_le (insert_subset ex (c.nb i hi))
    (by rw [card_insert_of_notMem miss,count]; exact G.bound _)
  have oldNeighbor {a : V} (ha : a ∈ G.nb x) {k : ℕ} (hk : k < P.rows.length)
      (he : a = v k) : a = v i := by
    rw [he] at ha
    exact he.trans (congrArg v (s.anchor branch hk ha).symm)
  have blocked {a : V} (ha : a ∈ G.nb x) (e : a ∈ G.nb (v i)) : False := by
    have ne := G.ne e
    rw [← full] at e
    rcases mem_insert.mp e with rfl | m
    · exact G.loop _ ha
    obtain ⟨k,hk,he⟩ := mem_image.mp m
    exact ne (oldNeighbor ha (mem_range.mp (h.wf i hi hk)) he.symm).symm
  obtain ⟨y,ey,z,ez,eyz⟩ := tri
  refine copyTri h c hi ex ey ez eyz ox ?_ ?_
  · intro k hk he
    rw [oldNeighbor ey hk he] at eyz
    exact blocked ez eyz
  intro k hk he
  rw [oldNeighbor ez hk he] at eyz
  exact blocked ey (G.symm eyz)

end Growth

theorem grow (hc : G.Cubic) (h : P.Sound) (c : G.Copy P.rows v) :
    (∃ S f, Cage G P S f) ∨
    (∃ i j t, P.Port i ∧ P.Port j ∧ i < j ∧ 0 < t ∧ t < P.depth i + P.depth j + 2 ∧
      (t = 1 → j ∉ typed P.rows i) ∧ ∃ w, G.Copy (addEar P.rows i j t) w) ∨
    (∃ i < P.rows.length, P.depth i = 2 ∧ ∃ w, G.Copy (addTri P.rows i) w) := by
  by_cases p : Peace G P v
  · by_cases s : Straight G P v
    · obtain ⟨S,f,q,_⟩ := place hc h c p s
      exact .inl ⟨S,f,q⟩
    unfold Straight at s
    push Not at s
    obtain ⟨i,hi,d,x,ex,miss,tri⟩ := s
    exact .inr (.inr ⟨i,hi,d,Growth.attached hc h c p hi d ex miss tri⟩)
  unfold Peace at p
  push Not at p
  obtain ⟨i,j,t,w,e,short⟩ := p
  right
  left
  rcases lt_or_gt_of_ne e.ne with lt | gt
  · exact ⟨i,j,t,e.left,e.right,lt,e.pos,short,e.fresh,Growth.copyEar h c e⟩
  have r := Growth.reverse h e
  exact ⟨j,i,t,r.left,r.right,gt,r.pos,by omega,r.fresh,Growth.copyEar h c r⟩

end Chroma.Oct
end

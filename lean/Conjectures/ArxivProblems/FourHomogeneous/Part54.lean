import Conjectures.ArxivProblems.FourHomogeneous.Part26
import Conjectures.ArxivProblems.FourHomogeneous.Part29
import Conjectures.ArxivProblems.FourHomogeneous.Part31
import Conjectures.ArxivProblems.FourHomogeneous.Part32
import Conjectures.ArxivProblems.FourHomogeneous.Part34
import Conjectures.ArxivProblems.FourHomogeneous.Part38
import Conjectures.ArxivProblems.FourHomogeneous.Part39
import Conjectures.ArxivProblems.FourHomogeneous.Part40
import Conjectures.ArxivProblems.FourHomogeneous.Part41
import Conjectures.ArxivProblems.FourHomogeneous.Part42
import Conjectures.ArxivProblems.FourHomogeneous.Part44
import Conjectures.ArxivProblems.FourHomogeneous.Part45
import Conjectures.ArxivProblems.FourHomogeneous.Part47
import Conjectures.ArxivProblems.FourHomogeneous.Part50

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- BoundedEnd -/
section
namespace Chroma.Frame
open Finset Short

variable {V : Type} [DecidableEq V] {G : Frame V} {s : Table}

def WidthFive (s : Table) : Prop :=
  s.length = 11 ∧ WellFormed s ∧ (∑ i ∈ range s.length, (3 - (typed s i).card)) = 5

theorem High.no_eleven (h : G.High) (hw : WidthFive s) (hd : Mix.Distinct s) :
    ¬ G.Appears s := by
  rintro ⟨S,hs,hm⟩
  have he := hm.verts_card.trans hw.1
  rw [G.restrict_verts hs] at he
  have hg := (hm.holes hw.2.1).trans hw.2.2
  rw [G.holes_restrict hs,h.cubic.boundary hs] at hg
  exact h.least.bad (hd.fill hm hs h.cubic (h.freedom hs (by omega))
    (h.short_exterior hs (by omega) he.le hg.le)).paint

theorem High.no_triSplit (h : G.High) : G.Avoids triSplit := by
  have ht : ∀ s ∈ triSplit, WidthFive s := by unfold WidthFive WellFormed; decide +kernel
  exact fun t hm => h.no_eleven (ht t hm) (triSplit_distinct t hm)

theorem High.hex_ends (h : G.High) :
    G.Avoids [hexR46,hexR47,hexR58,hexP2478,hexP2748] := by
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact h.no_eleven (by unfold WidthFive WellFormed; decide +kernel) hexR46_distinct
  · exact h.no_eleven (by unfold WidthFive WellFormed; decide +kernel) hexR47_distinct
  · exact h.no_eleven (by unfold WidthFive WellFormed; decide +kernel) hexR58_distinct
  · exact h.no_strong hexP2478_strong (by decide)
  exact h.no_strong hexP2748_strong (by decide)

def ManySplit (G : Frame V) (s : Table) : Prop :=
  ∀ S ⊆ G.verts, ∀ f, (G.restrict S).Models s f → ∀ B, G.SplitBad S B s →
    4 ≤ G.cross B → False

theorem High.splitEnd (h : G.High) (hn : s = start6 → ¬ G.HasCircuit 4)
    (hm : G.ManySplit s) : G.SplitEnd s := by
  intro S hs f m B p
  by_cases hb : 4 ≤ G.cross B
  · exact (hm S hs f m B p hb).elim
  have := p.lower
  rcases p.three_cases h hs m (by omega) hn with ⟨t,ht,ha⟩ | e
  · exact (h.no_triSplit t ht ha).elim
  exact e

theorem High.four_if (h : G.High) (hp : G.ManySplit start4) (hq : G.ManySplit start41) :
    ¬ G.HasCircuit 4 :=
  h.four_done openNineOK
    (h.splitEnd (fun e => ((by decide : start4 ≠ start6) e).elim) hp)
    (h.splitEnd (fun e => ((by decide : start41 ≠ start6) e).elim) hq)

theorem High.long_if (h : G.High) (hu : G.Avoids tubeList)
    (hp : G.ManySplit start4) (hq : G.ManySplit start41)
    (hr : ¬ G.HasCircuit 4 → G.ManySplit start6) : G.LongStage := by
  have h4 := h.four_if hp hq
  have a := h.six_stage h4
  have he := a.triple_start openTenOK (h.splitEnd (fun _ => h4) (hr h4))
  exact a.long hu (a.no_ordinary he h.hex_ends)

end Chroma.Frame
end

/- SplitReady -/
section
namespace Chroma.Frame
open Finset Short

variable {V : Type} [DecidableEq V] {G : Frame V}
    {S B : Finset V} {R W : Table} {f g : ℕ → V} {p : List ℕ} {i : ℕ}

structure Feed (G : Frame V) (S B : Finset V) (R W : Table) (f g : ℕ → V)
    (p : List ℕ) : Prop where
  high : G.High
  sub : S ⊆ G.verts
  model : (G.restrict S).Models R f
  side : G.SplitBad S B R
  lower : 4 ≤ G.cross B
  book : W ∈ Short.forests (R == start6) (G.cross B)
  other : (G.restrict B).Models W g
  cable : Cable G R W f g p

theorem SplitBad.feed (b : G.SplitBad S B R) (h : G.High) (hs : S ⊆ G.verts)
    (mr : (G.restrict S).Models R f) (hb : 4 ≤ G.cross B)
    (hf : R = start6 → ¬ G.HasCircuit 4) : ∃ W g p, G.Feed S B R W f g p := by
  obtain ⟨W,hw,g,mg⟩ := b.forests h hf
  have := b.upper
  have wf := forest_wf (by split at this <;> omega) hw
  obtain ⟨p,hp⟩ := b.cable h.cubic hs mr mg wf
  exact ⟨W,g,p,h,hs,mr,b,hb,hw,mg,hp⟩

namespace Feed
variable (a : G.Feed S B R W f g p)
include a

theorem upper : G.cross B ≤ 6 := by
  have ht := a.side.upper
  split at ht <;> omega

theorem well : WellFormed W := forest_wf (a.upper.trans (by decide)) a.book

theorem length : p.length = G.cross B := by
  have ht : ∀ m : Bool, ∀ k ≤ 6, ∀ s ∈ Short.forests m k, (OS.slots s).length = k := by
    decide +kernel
  exact a.cable.len.trans (ht _ _ a.upper _ a.book)

theorem outer_count (hi : i < R.length) :
    (G.nb (f i) ∩ ((G.verts \ S) \ B)).card + p.count i + (typed R i).card = 3 := by
  have hb : (G.nb (f i) ∩ (G.verts \ S)) ∩ B = G.nb (f i) ∩ B := by
    rw [inter_assoc,inter_eq_right.mpr a.side.sub.1]
  have h := card_sdiff_add_card_inter (G.nb (f i) ∩ (G.verts \ S)) B
  rw [hb,a.cable.count a.other hi,← inter_sdiff_assoc,inter_eq_left.mpr (G.nb_sub _)] at h
  rw [← inter_sdiff_assoc,← inter_sdiff_assoc,inter_eq_left.mpr (G.nb_sub _),h]
  exact a.model.far_count a.high.cubic (primary_size _ a.side.primary).1 hi

theorem ends (hi : i ∈ p) : i < R.length ∧ (typed R i).card ≠ 3 := by
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hi
  have h : p[k] < R.length := by simpa [List.getD,hk] using a.cable.in_range hk
  refine ⟨h,?_⟩
  have := List.count_pos_iff.mpr (List.getElem_mem hk)
  have := a.outer_count h
  omega

theorem unique (hu : G.cross B ≤ 5) : p.Nodup := by
  apply List.nodup_iff_count_le_one.mpr
  intro i
  by_cases hi : i ∈ p
  · have hx := (a.ends hi).1
    rw [← a.cable.count a.other hx]
    exact a.side.single_cap a.high hu (a.model.on_shore hx)
  rw [List.count_eq_zero_of_not_mem hi]
  decide

theorem reject {y : ℕ} {z : Finset Hue} {r : ℕ → ℕ}
    (hz : G.Supplies ((G.verts \ S) \ B) f R y z r) (he : Reply R W p y z r) : False :=
  a.high.least.bad (a.side.plug a.high.cubic a.sub a.model a.other a.well a.cable hz he).paint

theorem shared (hi : i < R.length) (he : (typed R i).card = 1) (hc : p.count i = 1)
    (hr : ∀ x : Hue, x = 1 ∨ x = topHue → ∀ r, Reply R W p i {x} r) : False := by
  have := a.outer_count hi
  obtain ⟨x,hx,r,hz,_⟩ := a.side.supply a.high a.sub a.model a.lower hi (by omega)
  exact a.reject hz (hr x hx r)

end Feed
end Chroma.Frame
end

/- SplitRims -/
section
namespace Chroma.Frame.Feed
open Finset Short OS
variable {V : Type} [DecidableEq V] {G : Frame V} {S B : Finset V}
    {R W : Table} {f g : ℕ → V} {p : List ℕ} {u v i j : ℕ}

private theorem perm_ends {l t : List ℕ} (hn : l.Nodup) (ht : t.Nodup) (hs : l ⊆ t)
    (he : l.length = t.length) : l.Perm t := by
  have h : l.toFinset = t.toFinset := by
    apply eq_of_subset_of_card_le
    · intro i hi
      exact List.mem_toFinset.mpr (hs (List.mem_toFinset.mp hi))
    rw [List.toFinset_card_of_nodup ht,List.toFinset_card_of_nodup hn,he]
  exact (List.perm_ext_iff_of_nodup hn ht).mpr fun i => by
    rw [← List.mem_toFinset,← List.mem_toFinset (l := t),h]

theorem data4 (a : G.Feed S B start4 W f g p) :
    (G.nb (f 0) ∩ ((G.verts \ S) \ B)).card + G.cross B = 5 ∧
      (∀ k ∈ [4,6,7,8], (G.nb (f k) ∩ ((G.verts \ S) \ B)).card = 1) ∧
      (G.cross B = 4 ∧ p.Perm [4,6,7,8] ∨ G.cross B = 5 ∧ p.Perm [0,4,6,7,8]) := by
  obtain ⟨h0,hs⟩ := a.side.mixed4 a.high a.sub a.model a.lower
  have hA := a.outer_count (i := 0) (by decide)
  rw [← a.cable.count a.other (by decide : 0 < start4.length)] at hA
  change _ + _ + 2 = 3 at hA
  have he : ∀ i ∈ [4,6,7,8], i < start4.length ∧ (typed start4 i).card = 1 := by decide
  have hc (i : ℕ) (hi : i ∈ [4,6,7,8]) : p.count i = 1 :=
    (a.cable.count a.other (he i hi).1).symm.trans (hs i hi)
  refine ⟨by omega,fun i hi => ?_,?_⟩
  · have hx := a.outer_count (he i hi).1
    rw [hc i hi,(he i hi).2] at hx
    omega
  have ht := a.length
  have hle : G.cross B ≤ 5 := a.side.upper
  have hge := a.lower
  have hm : ∀ k ∈ [4,6,7,8], k ∈ p :=
    fun k hk => List.count_pos_iff.mp ((hc k hk).symm ▸ (by decide : 0 < 1))
  rcases (show G.cross B = 4 ∨ G.cross B = 5 by omega) with hb|hb
  · left
    refine ⟨hb, (perm_ends (by decide : List.Nodup [4,6,7,8]) (a.unique hle) ?_ ?_).symm⟩
    · exact fun {k} hk => hm k hk
    · change 4 = _
      omega
  right
  refine ⟨hb,(perm_ends (by decide : List.Nodup [0,4,6,7,8]) (a.unique hle) ?_ ?_).symm⟩
  · intro k hk
    rcases List.mem_cons.mp hk with h|h
    · subst k
      rw [← List.count_pos_iff,← a.cable.count a.other (by decide : 0 < start4.length)]
      omega
    exact hm k h
  · change 5 = _
    omega

variable (a : G.Feed S B R W f g p)
include a

theorem at_gate (hi : i ∈ gateSet p u) :
    g ((slots W).getD i 0) ∈ G.nb (f u) ∩ B := by
  obtain ⟨hl,he⟩ := mem_gateSet.mp hi
  have ha := a.cable.neighbour hl
  rw [he] at ha
  exact mem_inter.mpr ⟨ha,a.other.on_shore (a.cable.left.far_lt i hl)⟩

theorem gates_diff (h : G.MixPair B f u v) (hb : G.cross B = 6) (hi : i ∈ gateSet p u)
    (hj : j ∈ gateSet p v) : (slots W).getD i 0 ≠ (slots W).getD j 0 :=
  fun e => h.different hb _ (a.at_gate hi) _ (a.at_gate hj) (congrArg g e)

theorem gates_clear (h : G.MixPair B f u v) (hi : i ∈ gateSet p u)
    (hj : j ∈ gateSet p v) (he : (slots W).getD j 0 ∈ typed W ((slots W).getD i 0)) :
    Disjoint (typed W ((slots W).getD i 0)) (typed W ((slots W).getD j 0)) := by
  have ui := a.cable.left.far_lt i (mem_gateSet.mp hi).1
  have vj := a.cable.left.far_lt j (mem_gateSet.mp hj).1
  refine disjoint_left.mpr ?_
  intro k ho hp
  have hk := mem_range.mp (a.well _ ui ho)
  exact h.clear _ (a.at_gate hi) _ (a.at_gate hj) ((a.other.ambient_adj a.well ui vj).mpr he)
    (g k) (a.other.on_shore hk) ((a.other.ambient_adj a.well ui hk).mpr ho)
    ((a.other.ambient_adj a.well vj hk).mpr hp)

end Chroma.Frame.Feed
end

/- SplitOuter -/
section
namespace Chroma.Frame
open Finset Short
variable {V : Type} [DecidableEq V] {G : Frame V} {S B : Finset V}
    {W : Table} {f g : ℕ → V} {p : List ℕ} {u v : ℕ}

theorem Feed.no_outer (a : G.Feed S B start6 W f g p) (m : G.MixPair B f u v)
    (hp : (u = 6 ∧ v = 7) ∨ (u = 8 ∧ v = 9)) : False := by
  have hs : ∀ i ∈ p, i ∈ [2,5,6,7,8,9] := by
    intro i hi
    exact (by decide +kernel :
      ∀ j < start6.length, (typed start6 j).card ≠ 3 → j ∈ [2,5,6,7,8,9])
      i (a.ends hi).1 (a.ends hi).2
  have small : ∀ i ∈ [6,7,8,9], i < start6.length ∧ (typed start6 i).card = 1 := by decide
  have hu : u ∈ [6,7,8,9] := by rcases hp with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have hv : v ∈ [6,7,8,9] := by rcases hp with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  have lu := (a.cable.count a.other (small u hu).1).symm.trans m.left
  have lv := (a.cable.count a.other (small v hv).1).symm.trans m.right
  have cap : ∀ i ∈ [2,5], ∀ j ∈ [6,7,8,9],
      p.count i + p.count j ≤ if G.cross B = 6 then 3 else 2 := by
    intro i hi j hj
    have hc := a.side.mixed6_cap a.high a.sub a.model i hi j hj
    rw [a.cable.count a.other ((by decide : ∀ i ∈ [2,5], i < start6.length) _ hi),
      a.cable.count a.other (small _ hj).1] at hc
    exact hc
  obtain ⟨y,hy,hr⟩ := reply_hex a.book a.lower a.upper a.cable.len a.length hs hp lu lv
    (fun e _ h₁ _ h₂ => a.gates_diff m e h₁ h₂) (fun _ h₁ _ h₂ => a.gates_clear m h₁ h₂) cap
  rcases hy with rfl | rfl
  · exact a.shared (small _ hu).1 (small _ hu).2 lu hr
  exact a.shared (small _ hv).1 (small _ hv).2 lv hr

end Chroma.Frame
end

/- SplitBent -/
section
namespace Chroma.Frame
open Finset Short
variable {V : Type} [DecidableEq V] {G : Frame V} {S B : Finset V}
    {W : Table} {f g : ℕ → V} {p : List ℕ}

theorem Feed.no_bent (a : G.Feed S B start41 W f g p) : False := by
  have hu : G.cross B ≤ 5 := a.side.upper
  have := a.lower
  have hn := a.unique hu
  have hp : ∀ i ∈ p, i ∈ [5,7,8,9,10] := by
    intro i hi
    exact (by decide +kernel :
      ∀ j < start41.length, (typed start41 j).card ≠ 3 → j ∈ [5,7,8,9,10])
      i (a.ends hi).1 (a.ends hi).2
  have step (y : ℕ) (h : p.count y = 1) (he : y = 7 ∨ y = 8 ∧ G.cross B = 4 ∧ 7 ∉ p) :
      False := by
    have ht : y = 7 ∨ y = 8 := he.imp id And.left
    have hy : y ∈ p := List.count_pos_iff.mp (by omega)
    apply a.shared (i := y) (by rcases ht with rfl|rfl <;> decide)
      (by rcases ht with rfl|rfl <;> decide) h
    exact fun _ hx r => reply41 r (b := G.cross B) a.book (by omega) a.cable.len hn hp ⟨hy,he⟩ hx
  rcases a.side.mixed41 a.high a.sub a.model a.lower with h | ⟨e,h7,h8⟩
  · exact step 7 ((a.cable.count a.other (by decide : 7 < start41.length)).symm.trans h) (.inl rfl)
  rw [a.cable.count a.other (by decide : 7 < start41.length)] at h7
  exact step 8 ((a.cable.count a.other (by decide : 8 < start41.length)).symm.trans
    (h8 _ (by decide))) (.inr ⟨rfl,e,fun h => (List.count_pos_iff.mpr h).ne' h7⟩)

theorem High.many41 (h : G.High) : G.ManySplit start41 := by
  intro S hs f m B b hb
  obtain ⟨_,_,_,a⟩ := b.feed h hs m hb (fun e => ((by decide : start41 ≠ start6) e).elim)
  exact a.no_bent

end Chroma.Frame
end

/- SplitFound -/
section
namespace Chroma.Frame
open Finset Short
variable {V : Type} [DecidableEq V] {G : Frame V} {S B : Finset V}
    {W : Table} {f g : ℕ → V} {p : List ℕ}

theorem High.many6 (h : G.High) (h4 : ¬ G.HasCircuit 4) : G.ManySplit start6 := by
  intro S hs f m B b hb
  obtain ⟨_,_,_,a⟩ := b.feed h hs m hb (fun _ => h4)
  rcases b.mixed6 h hs m hb with v|v
  · exact a.no_outer v (.inl ⟨rfl,rfl⟩)
  exact a.no_outer v (.inr ⟨rfl,rfl⟩)

theorem High.long_of_square (h : G.High) (hs : G.ManySplit start4) (ht : G.Avoids tubeList) :
    G.LongStage := h.long_if ht hs h.many41 h.many6

def HasReturn (G : Frame V) (Z : Finset V) (W : Table) (p : List ℕ) (f : ℕ → V) : Prop :=
  ∃ y z r, G.Supplies Z f start4 y z r ∧ Reply start4 W p y z r

theorem Feed.no_return (a : G.Feed S B start4 W f g p)
    (h : G.HasReturn ((G.verts \ S) \ B) W p f) : False := by
  obtain ⟨_,_,_,hz,he⟩ := h
  exact a.reject hz he

theorem four_order (hp : p.Perm [4,6,7,8]) :
    ∃ i j k l, p = [i,j,k,l] ∧ i ≠ j ∧ k ≠ l := by
  have hn := hp.length_eq
  have hm := hp.nodup_iff.mpr (by decide)
  match p with
  | [i,j,k,l] =>
    refine ⟨i,j,k,l,rfl,?_⟩
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hm
    exact ⟨hm.1.1,hm.2.2.1⟩
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at hn

end Chroma.Frame
end

/- DozenMark -/
section
namespace Chroma.Frame
open Finset Space
variable {V : Type} [DecidableEq V] {G : Frame V} {S B T : Finset V}
  {d : ℕ → ℕ} {v : ℕ → V} {a : V → Tag} {l : List ℕ}

theorem TileAscent.test12 (s : G.TileAscent 12 v d S T a) (hf : G.NoEvenBelow 12)
    (hb : G.EndShore S B 9) {i j t : ℕ}
    (h : G.Visits S B (fun x => (a x).root) i j t) : Dozen.Allow d i j t := by
  obtain ⟨u,hu,x,hx,w,hw,y,hy,ne,rfl,rfl,p⟩ := h
  have hs : ∀ z ∈ B, z ∉ S := fun _ hz => (mem_sdiff.mp (hb.sub hz)).2
  obtain ⟨xe,xs⟩ := mem_inter.mp hx
  obtain ⟨ye,ys⟩ := mem_inter.mp hy
  have xt := s.spec.exit xe (hs _ hu) xs
  have yt := s.spec.exit ye (hs _ hw) ys
  refine ⟨?_,?_⟩
  · have hg := s.spaced s.spec.seed.cyc s.spec.cycle hf p xs ys
      (G.symm xe) (G.symm ye) ne (fun h => hs _ h xs) (fun h => hs _ h ys)
      (fun _ h h' => (hs _ h h').elim)
    unfold Spaced at hg ⊢
    simp only [s.height _ xt,s.height _ yt] at hg
    exact hg
  rintro ⟨he,hd,rfl⟩
  have eq := s.same_tip xt yt he hd
  obtain ⟨z,rfl,rfl,_,_,hz⟩ := p
  rw [← eq] at ye
  exact s.spec.seed.free3 (Moore.three (hz 0 (by decide)) ye (G.symm xe))

private theorem mark_diff {i j : ℕ} (hl : l ∈ charts12) (hi : i < 12) (hj : j < 12)
    (hd : Tiled 12 (fun i => l.getD i 0))
    (h : Dozen.Allow (fun i => l.getD i 0) i j 0) :
    (i + l.getD i 0) % 2 ≠ (j + l.getD j 0) % 2 := by
  intro e
  have h1 := hd.small i hi
  have h2 := hd.small j hj
  have hm := arcGap_mod (by decide : 12 % 2 = 0) hi hj
  have hh := Space.gap_half hi hj
  have hg : ((l.getD i 0 + 1) + (l.getD j 0 + 1) + 0 + arcGap 12 i j) % 2 = 1 ∨
      12 ≤ l.getD i 0 + 1 + (l.getD j 0 + 1) + 0 + arcGap 12 i j := h.1
  exact charts12_opposite l hl i hi j hj (by omega) ⟨by omega,by omega⟩

theorem EndShore.no_point12 (hb : G.EndShore S B 9) (hc : G.Cubic) (hl : l ∈ charts12)
    (hd : Tiled 12 (fun i => l.getD i 0)) {f : V → ℕ}
    (tr : G.Tracker S B (fun i => l.getD i 0) f)
    (h : (G.restrict B).verts.card = 1) : False := by
  rw [G.restrict_verts (hb.sub.trans sdiff_subset)] at h
  obtain ⟨z,hz⟩ := card_eq_one.mp h
  have zb : z ∈ B := by rw [hz]; simp
  have far (x : V) (hx : x ∈ G.nb z) : x ∈ S :=
    hb.outside _ zb x hx (by rw [hz,mem_singleton]; exact (G.ne hx).symm)
  have pair (x : V) (hx : x ∈ G.nb z) (y : V) (hy : y ∈ G.nb z) (hxy : x ≠ y) :=
    mark_diff hl (tr.range_lt _ (far x hx)) (tr.range_lt _ (far y hy)) hd
      (tr.test ⟨z,zb,x,mem_inter.mpr ⟨hx,far x hx⟩,z,zb,y,mem_inter.mpr ⟨hy,far y hy⟩,
        .inr hxy,rfl,rfl,fun _ => z,rfl,rfl,fun _ _ => zb,by intro i hi j hj; omega,by simp⟩)
  obtain ⟨u,w,y,uw,uy,wy,eq⟩ := card_eq_three.mp (hc z (mem_sdiff.mp (hb.sub zb)).1)
  have hu : u ∈ G.nb z := by rw [eq]; simp
  have hw : w ∈ G.nb z := by rw [eq]; simp
  have hy : y ∈ G.nb z := by rw [eq]; simp
  have := pair u hu w hw uw
  have := pair u hu y hy uy
  have := pair w hw y hy wy
  omega

theorem LongStage.three_lengths (h : G.LongStage) (ht : ¬ G.HasCircuit 3) :
    G.HasCircuit 8 ∨ G.HasCircuit 10 ∨
      (G.NoEvenBelow 12 ∧ ∃ v l, l ∈ charts12 ∧ ∃ S T a,
        G.TileAscent 12 v (fun i => l.getD i 0) S T a) := by
  obtain ⟨n,hn,hle,he,hc,hf⟩ := h.first_range ht
  rcases (show n=8 ∨ n=10 ∨ 12 ≤ n by omega) with rfl|rfl|hg
  · exact .inl hc
  · exact .inr (.inl hc)
  obtain ⟨w,c,r,b,g⟩ := h.template ht hg he hc hf
  obtain ⟨d,hd,hp,h12⟩ := r.finite_tiling hg hle he b
  have eq := g d hd hp
  subst n
  obtain ⟨v,l,hl,cv,htile,hworks⟩ := c.standard_twelve hd hp (h12 rfl)
  obtain ⟨S,T,b⟩ := h.tile_spec ht le_rfl (by decide) cv htile hworks
  exact .inr (.inr ⟨hf,v,l,hl,S,T,b.ascent⟩)

end Chroma.Frame
end

/- SplitFinal -/
section
namespace Chroma.Frame
open Finset Short
variable {V : Type} [DecidableEq V] {G : Frame V} {S B : Finset V}
    {W : Table} {f g : ℕ → V} {p : List ℕ}

theorem Feed.no_square (a : G.Feed S B start4 W f g p) : False := by
  obtain ⟨hz,hc,⟨hb,hp⟩|⟨hb,hp⟩⟩ := a.data4
  · have hw : W ∈ Short.forests false 4 := by rw [← hb]; exact a.book
    have h0 : (G.nb (f 0) ∩ ((G.verts \ S) \ B)).card = 1 := by omega
    obtain ⟨i,j,k,l,rfl,hij,hkl⟩ := four_order hp
    have hi : i ∈ [4,6,7,8] := hp.subset (by simp)
    have hj : j ∈ [4,6,7,8] := hp.subset (by simp)
    have hk : k ∈ [4,6,7,8] := hp.subset (by simp)
    have hl : l ∈ [4,6,7,8] := hp.subset (by simp)
    by_cases hd : (G.restrict ((G.verts \ S) \ B)).Filled
    · obtain ⟨y,hy,r,hs,hr⟩ := a.side.supply4_one a.high a.sub a.model hd hc h0 hi hj hij
      exact a.reject hs (reply4_leaf hw hp hy hr)
    have he : ∀ x ∈ [0,4,6,7,8], (G.nb (f x) ∩ ((G.verts \ S) \ B)).card = 1 := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · exact h0
      exact hc _ h
    obtain ⟨y,hy,⟨r,hs⟩|hs⟩ := a.side.supply5 a.high a.sub a.model hb hd he hk hl hkl
    · exact a.reject hs (reply4_top hw hp hy r)
    exact a.reject hs (reply4_one hw hp hy)
  have hw : W ∈ Short.forests false 5 := by rw [← hb]; exact a.book
  have h0 : (G.nb (f 0) ∩ ((G.verts \ S) \ B)).card = 0 := by omega
  have he : G.cross ((G.verts \ S) \ B) = 4 := by
    have ha : G.cross B + G.cross ((G.verts \ S) \ B) = 9 := a.side.sum
    omega
  have hd := a.side.four_good he
  rcases a.side.supply4_zero a.high a.sub a.model hd hc h0 with ⟨r,_,hr,h1,h2⟩|h1
  · rcases reply5_shift hw hp hr with ha|ha
    · exact a.reject h1 ha
    exact a.reject h2 ha
  exact a.reject h1 (reply5_one hw hp)

theorem High.many4 (h : G.High) : G.ManySplit start4 := by
  intro S hs f m B b hb
  obtain ⟨_,_,_,a⟩ := b.feed h hs m hb (fun e => ((by decide : start4 ≠ start6) e).elim)
  exact a.no_square

theorem High.four_free (h : G.High) : ¬ G.HasCircuit 4 :=
  h.four_if h.many4 h.many41

theorem High.triple_start (h : G.High) : G.TripleStart :=
  (h.six_stage h.four_free).triple_start openTenOK
    (h.splitEnd (fun _ => h.four_free) (h.many6 h.four_free))

theorem High.six_only_tubes (h : G.High) (hc : G.HasCircuit 6) :
    ∃ t ∈ tubeList, G.Appears t := by
  have a := h.six_stage h.four_free
  obtain ⟨w,hw⟩ := a.three_tubes (a.no_ordinary h.triple_start h.hex_ends) hc
  exact hw.classify a

end Chroma.Frame
end

/- Evens -/
section
namespace Chroma.Frame
open Short
variable {V : Type} [DecidableEq V] {G : Frame V}

theorem High.long (h : G.High) : G.LongStage :=
  h.long_of_square h.many4 (h.no_tubes tubeList_strong)

theorem Least.long (h : G.Least) : G.LongStage := h.high.long

theorem cubic_evens [Fintype V] (A : SimpleGraph V) [DecidableRel A.Adj]
    (h3 : A.IsRegularOfDegree 3)
    (h : ∃ f : V → ℕ, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2)
    (hn : ¬ ∃ f : V → Fin 4, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2) :
    ∃ H : Frame V, H.LongStage ∧ ∃ n : ℕ, 8 ≤ n ∧ n % 2 = 0 ∧ H.HasCircuit n ∧
      ∀ m < n, m % 2 = 0 → ¬ H.HasCircuit m := by
  obtain ⟨H,hH⟩ := high_reduction A h3 h hn
  exact ⟨H,hH.long,hH.long.shortest⟩

theorem four_of_long [Fintype V] (hl : ∀ H : Frame V, H.LongStage → False)
    (A : SimpleGraph V) [DecidableRel A.Adj]
    (h3 : A.IsRegularOfDegree 3)
    (h : ∃ f : V → ℕ, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2) :
    ∃ f : V → Fin 4, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2 :=
  four_of_level (fun H e => hl H e.high.long) A h3 h

end Chroma.Frame
end

/- DozenEnd -/
section
namespace Chroma.Frame
open Finset Space Dozen
variable {V : Type} [DecidableEq V] {G : Frame V} {S B T : Finset V}
  {v : ℕ → V} {a : V → Tag} {l : List ℕ} {n k : ℕ}

theorem EndShore.no_twelve (hb : G.EndShore S B 9) (h : G.LongStage)
    (hf : G.NoEvenBelow 12) (hl : l ∈ charts12)
    (s : G.TileAscent 12 v (fun i => l.getD i 0) S T a) : False := by
  have tr : G.Tracker S B (fun i => l.getD i 0) (fun x => (a x).root) :=
    ⟨fun _ hx => (s.bounds _ hx).1,s.test12 hf hb,s.tracked_pairs h hf hb⟩
  have mk := s.spec.seed.tiled
  have low {j n : ℕ} {u : ℕ → V} (c : (G.restrict B).Circuit n u)
      (odd : Odd n) (hs : n < 9+j) (hj : j ≤ 1) : Dozen.Shape n := by
    have := c.size
    have ne : n ≠ 3 := by
      intro e
      subst n
      exact s.spec.seed.free3 (HasCircuit.lift_restrict
        (show (G.restrict B).HasCircuit 3 from ⟨u,c⟩))
    unfold Dozen.Shape
    obtain ⟨_,_⟩ := odd
    omega
  rcases hb.shape with hz|⟨u,w,p⟩|⟨_,q,u,w,ho,hs,cu,_,p⟩|
    ⟨A,D,⟨q,u,w,ho,hs,cu,ha,p⟩,⟨r,y,z,hr,hs',cy,hd,p'⟩,hdis⟩
  · exact hb.no_point12 h.cubic hl mk tr hz
  · obtain ⟨L,m⟩ := hb.recorded h.cubic tr mk.small p
    exact no_line hl (m.valid tr (.inl rfl)) (m.line_ok tr)
  · obtain ⟨L,m⟩ := hb.recorded h.cubic tr mk.small p
    exact candidates_full hl (low cu ho hs (by decide)) (m.valid tr (.inr ⟨le_rfl,cu⟩))
  obtain ⟨L,m⟩ := hb.recorded h.cubic tr mk.small p
  obtain ⟨K,g⟩ := hb.recorded h.cubic tr mk.small p'
  rw [ha,hd] at hdis
  exact no_pair hl (low cu ho hs le_rfl) (low cy hr hs' le_rfl)
    (m.valid tr (.inr ⟨Nat.sub_le _ _,cu⟩)) (g.valid tr (.inr ⟨Nat.sub_le _ _,cy⟩))
    (m.pair_ok g tr cu cy hdis)

theorem LongStage.plain_cases (h : G.LongStage) (ht : ¬ G.HasCircuit 3) :
    G.HasCircuit 8 ∨ G.HasCircuit 10 := by
  rcases h.three_lengths ht with e|e|⟨hf,v,l,hl,S,T,a,s⟩
  · exact .inl e
  · exact .inr e
  obtain ⟨B,hb⟩ := h.lamp_end s.spec.patch s.spec.linked s.spec.contains hf (by decide : 9 ≤ 12-2)
  exact (hb.no_twelve h hf hl s).elim

end Chroma.Frame
end

/- Frontier -/
section
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V}

theorem LongStage.has_short (h : G.LongStage) :
    G.HasCircuit 3 ∨ G.HasCircuit 8 ∨ G.HasCircuit 10 := by
  by_cases ht : G.HasCircuit 3
  · exact .inl ht
  exact .inr (h.plain_cases ht)

theorem LongStage.near_or_ten (h : G.LongStage) (h8 : ¬ G.HasCircuit 8) :
    G.NoEvenBelow 10 ∧ (G.HasCircuit 10 ∨
      G.NoEvenBelow 12 ∧ ∃ n v, 11 ≤ n ∧ G.Near n v) := by
  obtain ⟨L,hl,he,hc,hf⟩ := h.shortest
  have ne : L ≠ 8 := fun e => h8 (e ▸ hc)
  refine ⟨fun k hk => hf k (by omega),?_⟩
  by_cases ht : L = 10
  · exact .inl (ht ▸ hc)
  have h12 : G.NoEvenBelow 12 := fun k hk => hf k (by omega)
  have h3 := h.has_short.resolve_right (by
    rintro (e|e)
    · exact h8 e
    exact h12 10 (by decide) (by decide) e)
  obtain ⟨n,v,hn⟩ := h.near h3
  have := hn.lower h h12
  exact .inr ⟨h12,n,v,by omega,hn⟩

theorem minimal_circuit [Fintype V] (A : SimpleGraph V) [DecidableRel A.Adj]
    (h3 : A.IsRegularOfDegree 3)
    (h : ∃ f : V → ℕ, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2)
    (hn : ¬ ∃ f : V → Fin 4, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2) :
    ∃ H : Frame V, H.LongStage ∧
      (H.HasCircuit 8 ∨ H.NoEvenBelow 10 ∧ (H.HasCircuit 10 ∨
        H.NoEvenBelow 12 ∧ ∃ n v, 11 ≤ n ∧ H.Near n v)) := by
  obtain ⟨H,e,_⟩ := cubic_evens A h3 h hn
  refine ⟨H,e,?_⟩
  by_cases h8 : H.HasCircuit 8
  · exact .inl h8
  exact .inr (e.near_or_ten h8)

end Chroma.Frame
end

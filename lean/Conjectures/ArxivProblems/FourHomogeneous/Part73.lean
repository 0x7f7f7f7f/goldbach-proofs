import Conjectures.ArxivProblems.FourHomogeneous.Part65
import Conjectures.ArxivProblems.FourHomogeneous.Part66
import Conjectures.ArxivProblems.FourHomogeneous.Part68

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- RootHubFast -/
section
namespace Chroma.Bare.Root

namespace Catalogue

def fives (i : ℕ) : List Request :=
  if active i then (slots5 i).map fun l => ⟨5,true,l⟩ else []

def nines (i : ℕ) : List Request :=
  if active i = true ∨ i ∈ [10,22,28,30] then
    (slots9 i).map fun l => ⟨9,active i,l⟩
  else []

private theorem fivesDone0 : Scope fives 0 := empty fives
private theorem fivesDone16 : Scope fives 16 :=
  more fives 0 16 fivesDone0
  [742,26,754,762,27,773,309,443,755,323,443,470,310,148,152,460,
   148,152,146,315,451,146,327,471,122,241,153,122,247,156] (by decide +kernel)
private theorem fivesDone32 : Scope fives 32 :=
  more fives 16 16 fivesDone16
  [743,751,756,763,770,774,744,444,452,461,465,775,745,316,154,764,
   328,154,190,242,124,199,248,124,237,192,453,237,192,330,435,445,
   318,765,445,331,144,149,197,144,466,472,436,229,454,436,229,454,
   437,446,455,437,446,455,746,123,757,238,123,245,238,123,245,766,
   123,776,438,447,120,246,201,120,311,242,124,324,248,124] (by decide +kernel)
private theorem fivesDone48 : Scope fives 48 :=
  more fives 32 16 fivesDone32
  [311,448,98,324,329,98,190,242,124,199,248,124,147,193,456,147,
   193,473,439,448,98,462,329,98,147,149,197,147,193,472,439,149,
   197,462,329,98,237,149,197,237,192,330,114,99,197,114,99,115,
   114,99,115,114,99,115,438,194,155,246,201,155,97,317,457,97,
   201,474,310,148,152,246,148,152,114,99,115,246,99,115,440,194,
   155,463,194,155,122,241,153,122,247,156,97,317,457,97,467,474] (by decide +kernel)
private theorem fivesDone64 : Scope fives 64 :=
  more fives 48 16 fivesDone48
  [122,241,319,122,247,332,97,317,319,97,467,332,97,195,320,97,
   195,333,97,195,320,97,195,333,97,195,320,97,771,333,97,316,
   154,97,328,154,97,192,453,97,192,330,114,99,153,114,99,156,
   114,99,115,114,99,115,190,99,115,199,99,115,191,100,321,200,
   100,321,312,100,198,312,100,202,313,196,98,325,196,98,313,752,
   758,325,196,98,313,196,98,325,196,98,310,148,152,460,148,152] (by decide +kernel)
private theorem fivesDone80 : Scope fives 80 :=
  more fives 64 16 fivesDone64
  [146,315,451,146,327,471,239,449,98,239,468,98,239,449,98,239,
   468,98,441,123,245,464,123,245,441,753,759,464,201,777,440,194,
   155,463,194,155,190,243,458,199,243,458,147,193,456,147,193,473,
   442,243,153,442,243,156,238,123,459,238,123,475,747,149,459,767,
   772,475,145,150,452,145,150,778,145,242,124,145,248,124,191,150,
   322,200,150,334,191,150,322,200,150,334,191,447,322,200,201,334] (by decide +kernel)
private theorem fivesDone96 : Scope fives 96 :=
  more fives 80 16 fivesDone80
  [122,241,153,122,247,156,748,151,121,461,151,121,314,151,198,326,
   151,202,314,151,198,326,151,202,314,149,198,326,466,202,240,444,
   121,240,465,121,191,450,121,200,469,121,240,450,198,240,469,202,
   749,100,153,768,100,156,309,100,321,323,100,470,435,100,318,312,
   100,331,190,100,760,199,100,779,311,316,154,324,328,154,146,315,
   319,146,327,332,750,244,318,769,244,331,309,244,761,323,244,780] (by decide +kernel)
private theorem ninesDone0 : Scope nines 0 := empty nines
private theorem ninesDone16 : Scope nines 16 :=
  more nines 0 16 ninesDone0
  [476,476,489,489,786,204,206,808,157,481,791,481,477,337,338,495,
   157,482,792,799,158,158,339,496] (by decide +kernel)
private theorem ninesDone32 : Scope nines 32 :=
  more nines 16 16 ninesDone16
  [157,157,793,800,158,158,794,801,781,157,795,802,158,158,490,497,
   335,483,491,341,478,157,478,803,203,102,104,208,782,102,104,804,
   101,102,104,106,203,102,104,208,125,103,105,126,125,103,105,126,
   101,204,206,106,101,787,796,106,101,116,117,106,479,788,490,497] (by decide +kernel)
private theorem ninesDone48 : Scope nines 48 :=
  more nines 32 16 ninesDone32
  [108,484,340,112,479,102,104,805,203,102,104,208,108,102,104,112,
   203,789,797,208,108,484,340,112,335,483,491,341,159,110,111,163,
   159,110,111,163,783,204,206,806,336,116,117,342,477,337,338,495,
   159,110,111,163,101,204,206,106,101,485,339,106,101,116,117,106] (by decide +kernel)
private theorem ninesDone64 : Scope nines 64 :=
  more nines 48 16 ninesDone48
  [784,485,339,496,336,116,117,342,101,116,117,106,101,116,117,106,
   101,116,117,106,336,116,117,342,335,116,117,341,159,110,111,163,
   159,110,111,163,159,110,111,163,160,161,162,164,160,161,162,164,
   108,102,104,112,108,102,104,112,108,102,104,112,108,337,338,112] (by decide +kernel)
private theorem ninesDone80 : Scope nines 80 :=
  more nines 64 16 ninesDone64
  [108,482,340,112,108,486,492,112,108,486,492,112,125,103,105,126,
   109,205,207,113,101,204,206,106,249,487,493,250,203,102,104,208,
   249,487,493,250,125,103,105,126,249,103,105,250,125,103,105,126,
   125,103,105,126,125,103,105,126,125,103,105,126,785,103,105,807] (by decide +kernel)
private theorem ninesDone96 : Scope nines 96 :=
  more nines 80 16 ninesDone80
  [109,110,111,113,109,110,111,113,109,110,111,113,109,110,111,113,
   109,790,798,113,109,205,207,113,109,205,207,113,109,205,207,113,
   160,161,162,164,160,161,162,164,160,161,162,164,160,161,162,164,
   109,205,207,113,249,103,105,250,480,488,494,498,480,488,494,498] (by decide +kernel)

end Catalogue

theorem hub5 {i : ℕ} {l : List ℕ} (hi : i < 96) (ha : active i = true)
    (hl : l ∈ slots5 i) (hc : clear (branch 5 (l.map item))) :
    ∃ k < 96, size k = 5 ∧ active k = true ∧ item k = branch 5 (l.map item) := by
  have m : ⟨5,true,l⟩ ∈ Catalogue.fives i := by
    rw [Catalogue.fives,ite_eq_left ha]
    exact List.mem_map.mpr ⟨l,hl,rfl⟩
  exact Catalogue.match_of_clear (Catalogue.fivesDone96 i hi _ m) hc

theorem hub5_only {i : ℕ} {l : List ℕ} (hi : i < 96) (ha : active i = true)
    (hl : l ∈ slots5 i) (hc : clear (branch 5 (l.map item))) :
    i = 7 ∧ (l = [10,7,2,4] ∨ l = [10,7,4,2]) := by
  obtain ⟨k,hk,hs,_,h⟩ := hub5 hi ha hl hc
  have counts : ∀ j ∈ List.range 96, size j = 5 → (item j).count = 8 := by decide +kernel
  have cases5 : ∀ j ∈ List.range 96, active j = true → ∀ a ∈ slots5 j,
      (branch 5 (a.map item)).count = 8 → j = 7 ∧ (a = [10,7,2,4] ∨ a = [10,7,4,2]) :=
    by decide +kernel
  apply cases5 i (List.mem_range.mpr hi) ha l hl
  rw [← h]
  exact counts k (List.mem_range.mpr hk) hs

theorem hub9 {i : ℕ} {l : List ℕ} (hi : i < 96) (ha : active i = true ∨ i ∈ [10,22,28,30])
    (hl : l ∈ slots9 i) (hc : clear (branch 9 (l.map item))) : False := by
  have m : ⟨9,active i,l⟩ ∈ Catalogue.nines i := by
    rw [Catalogue.nines,ite_eq_left ha]
    exact List.mem_map.mpr ⟨l,hl,rfl⟩
  obtain ⟨k,hk,hs,_⟩ := Catalogue.match_of_clear (Catalogue.ninesDone96 i hi _ m) hc
  have none9 : ∀ j ∈ List.range 96, size j ≠ 9 := by decide +kernel
  exact none9 k (List.mem_range.mpr hk) hs

end Chroma.Bare.Root
end

/- RootPin -/
section
namespace Chroma.Bare.Root

theorem no_edge {i : ℕ} (hi : i < 96) (hs : 3 ≤ size i) :
    ((item i).pin,13) ∉ (item i).edges := by
  have a : ∀ j ∈ List.range 96, 3 ≤ size j → ((item j).pin,13) ∉ (item j).edges :=
    by decide +kernel
  exact a i (List.mem_range.mpr hi) hs

theorem pin13 {i : ℕ} (hi : i < 96) : (item i).pin = 13 ↔ i = 7 := by
  have a : ∀ j ∈ List.range 96, (item j).pin = 13 ↔ j = 7 := by decide +kernel
  exact a i (List.mem_range.mpr hi)

private theorem put13 {s t : Shape} (hd : 0 < s.count)
    (he : (15,13) ∈ (put s 0 t).edges) : (15,13) ∈ s.edges ∨ t.pin = 13 := by
  simp only [put,List.mem_append,List.mem_singleton,Prod.mk.injEq] at he
  rcases he with (old | lift) | ⟨_,hit⟩
  · exact Or.inl old
  · obtain ⟨e,_,eq⟩ := List.mem_map.mp lift
    have eq1 : move s.count e.1 = 15 := congrArg Prod.fst eq
    unfold move at eq1
    split at eq1 <;> omega
  · right
    unfold move at hit
    split at hit <;> omega

theorem pair_edge {j k : ℕ} (hj : j < 96) (hk : k < 96)
    (he : ((branch 1 [item j,item k]).pin,13) ∈ (branch 1 [item j,item k]).edges) :
    j = 7 ∨ k = 7 := by
  change (15,13) ∈ (put (put (start 1) 0 (item j)) 0 (item k)).edges at he
  have pos : 0 < (put (start 1) 0 (item j)).count := by
    change 0 < 1 + (item j).count
    omega
  rcases put13 pos he with x | y
  · rcases put13 (by decide : 0 < (start 1).count) x with x | y
    · exact (by decide : (15,13) ∉ (start 1).edges) x |>.elim
    exact Or.inl ((pin13 hj).mp y)
  exact Or.inr ((pin13 hk).mp y)

end Chroma.Bare.Root
end

/- HighDivide -/
section
namespace Chroma.HighMark
open Finset Oct Divide
variable {V : Type} [DecidableEq V] {G : Frame V} {S A B : Finset V}
    {k : ℕ} {f : ℕ → V}

namespace CutRows

theorem size (p : Region G k S f) (lo : 79 ≤ k) (hi : k < 83) :
    4 ≤ S.card ∧ G.cross S = cap k + 4 ∧ 9 ≤ cap k := by
  have h : (G.restrict S).Has (row k) := ⟨f,p.chart⟩
  have eq := h.verts_card
  rw [G.restrict_verts p.sub] at eq
  rw [eq,p.slots_size]
  rcases (show k = 79 ∨ k = 80 ∨ k = 81 ∨ k = 82 from by omega) with
    rfl|rfl|rfl|rfl <;> decide +kernel

theorem lower (p : Region G k S f) (hs : 4 ≤ S.card) (a : Part G S A) :
    3 ≤ G.cross A := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  exact p.stage.linked A ⟨a.sub.trans sdiff_subset,fun h =>
    (mem_sdiff.mp (a.sub (h (p.sub hx)))).2 hx⟩ a.nonempty

theorem three (p : Region G k S f) (hs : 4 ≤ S.card) (a : Part G S A)
    (ha : G.cross A = 3) : Bad G A := by
  have sub := a.sub.trans sdiff_subset
  refine ⟨p.stage.linked.restrict_small_cross sub (by omega),
    p.stage.toLevel.bad_three sub (hs.trans (card_le_card ?_)) ha⟩
  exact fun _ hx => mem_sdiff.mpr ⟨p.sub hx,fun hy => (mem_sdiff.mp (a.sub hy)).2 hx⟩

/-- When the opposite side has three exits, take that side as the
candidate. Otherwise the first bad component already fits the cap. -/
theorem supply (p : Region G k S f) (lo : 79 ≤ k) (hi : k < 83)
    (dis : ¬ (G.restrict (G.verts \ S)).Linked 1) : ∃ A, Site G k S f A := by
  have unsettled : ¬ (Good G (G.verts \ S) ∨ Bad G (G.verts \ S)) :=
    fun h => h.elim p.bad (fun b => dis b.1)
  obtain ⟨A,_,a,c,b,sum⟩ := (Part.exterior p).peel p unsettled
  rw [G.cross_compl p.sub] at sum
  obtain ⟨hs,budget,high⟩ := size p lo hi
  have l := lower p hs c
  by_cases h : G.cross ((G.verts \ S) \ A) = 3
  · exact ⟨_,p,lo,hi,c,three p hs c h,l,by omega⟩
  exact ⟨A,p,lo,hi,a,b,lower p hs a,by omega⟩

theorem rest (G : Frame V) (S A : Finset V) :
    G.verts \ (S ∪ A) = (G.verts \ S) \ A := by
  ext x
  simp only [mem_sdiff,mem_union]
  tauto

theorem apart (h : B ⊆ (G.verts \ S) \ A) : Disjoint A B :=
  disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (h hy)).2 hx

theorem skip7 (r : Result G 79 S f A) : G.cross A ≠ 7 := by
  have ok : ∀ e ∈ mainBook 79, e.weight ≠ 7 := by decide +kernel
  obtain ⟨e,he,eq,_⟩ := r
  exact fun h => ok e he (eq.trans h)

end CutRows

theorem voidMid (p : Region G k S f) (hk : k = 80 ∨ k = 81)
    (solved : Solved G k S f) (dis : ¬ (G.restrict (G.verts \ S)).Linked 1) : False := by
  obtain ⟨A,a⟩ := CutRows.supply p (by omega) (by omega) dis
  obtain ⟨e,he,_⟩ := solved A a
  have eq : mainBook k = [] := by rcases hk with rfl|rfl <;> rfl
  rw [eq] at he
  contradiction

/-- Every other component is good. A second bad component would fit
the catalogue because the first one has at least four exits. -/
theorem good82 (p : Region G 82 S f) (solved : Solved G 82 S f)
    (dis : ¬ (G.restrict (G.verts \ S)).Linked 1) :
    ∃ A, Site G 82 S f A ∧ Result G 82 S f A ∧ Good G (G.verts \ (S ∪ A)) := by
  obtain ⟨A,a⟩ := CutRows.supply p (by decide) (by decide) dis
  have r := solved _ a
  obtain ⟨hs,budget,_⟩ := CutRows.size p a.lower a.upper
  have la : 4 ≤ G.cross A := by
    have ok : ∀ e ∈ mainBook 82, 4 ≤ e.weight := by decide +kernel
    obtain ⟨e,he,eq,_⟩ := r
    exact (ok e he).trans_eq eq
  refine ⟨A,a,r,?_⟩
  rw [CutRows.rest]
  have c := a.shore.complement a.fault dis
  have cut := a.shore.cut_rest p.sub
  have sub := c.sub.trans sdiff_subset
  by_contra h
  obtain ⟨B,ht,hn,hz,hl,hb,_⟩ := p.stage.linked.min_bad sub h
  have b := Part.of_closed (ht.trans c.sub) hn (Frame.closed_trans c.closed_cut ht hz)
  have part := G.cross_partition sub ht
  have t : Site G 82 S f B := ⟨p,a.lower,a.upper,b,⟨hl,hb⟩,CutRows.lower p hs b,by omega⟩
  obtain ⟨x,hx,y,hy,_,_,clear⟩ := Result.overlay_clear a t (CutRows.apart ht) r (solved B t)
  exact Bans.pair82 hx hy clear

/-- A second bad component in a proper part of the remainder must
have at least eight exits. The leftover three-exit part is itself bad. -/
theorem rem79 (solved : Solved G 79 S f) (dis : ¬ (G.restrict (G.verts \ S)).Linked 1)
    (a : Site G 79 S f A) (small : G.cross A ≤ 6) :
    Good G (G.verts \ (S ∪ A)) ∨ Bad G (G.verts \ (S ∪ A)) := by
  rw [CutRows.rest]
  by_contra h
  have p := a.toRegion
  obtain ⟨hs,budget,high⟩ := CutRows.size p a.lower a.upper
  have total : G.cross S = 14 := budget
  have cut := a.shore.cut_rest p.sub
  have low := a.low
  have u := a.shore.complement a.fault dis
  obtain ⟨B,ht,b,c,bad,sum⟩ := u.peel p h
  have lb := CutRows.lower p hs b
  have lc := CutRows.lower p hs c
  have large {T} (t : Part G S T) (sub : T ⊆ (G.verts \ S) \ A)
      (fault : Bad G T) (up : G.cross T ≤ cap 79) : 8 ≤ G.cross T := by
    have s : Site G 79 S f T := ⟨p,a.lower,a.upper,t,fault,CutRows.lower p hs t,up⟩
    have r := solved T s
    have ne := CutRows.skip7 r
    by_contra! lt
    obtain ⟨x,hx,y,hy,wx,wy,clear⟩ :=
      Result.overlay_clear a s (CutRows.apart sub) (solved A a) r
    exact Bans.pair79 hx hy (by omega) (by omega) clear
  have l := large b ht bad (by omega)
  have r := large c sdiff_subset (CutRows.three p hs c (by omega)) (by omega)
  omega

/-- In the absence of small obstructions the exterior consists of a
large bad component and its connected good complement. -/
theorem large79 (p : Region G 79 S f) (solved : Solved G 79 S f)
    (dis : ¬ (G.restrict (G.verts \ S)).Linked 1)
    (none : ∀ {A}, Site G 79 S f A → G.cross A ≤ 6 → False) :
    ∃ A, Site G 79 S f A ∧ 8 ≤ G.cross A ∧ Result G 79 S f A ∧
      Part G S (G.verts \ (S ∪ A)) ∧ Good G (G.verts \ (S ∪ A)) ∧
      (G.restrict (G.verts \ (S ∪ A))).Linked 1 := by
  obtain ⟨A,a⟩ := CutRows.supply p (by decide) (by decide) dis
  obtain ⟨hs,budget,high⟩ := CutRows.size p a.lower a.upper
  have total : G.cross S = 14 := budget
  have r := solved _ a
  have big : 8 ≤ G.cross A := by
    have := CutRows.skip7 r
    have noSmall : ¬ G.cross A ≤ 6 := none a
    omega
  have cut := a.shore.cut_rest p.sub
  have lower {T} (t : Part G S T) : 4 ≤ G.cross T := by
    have l := CutRows.lower p hs t
    by_contra! lt
    exact none ⟨p,a.lower,a.upper,t,CutRows.three p hs t (by omega),l,by omega⟩ (by omega)
  have b := a.shore.complement a.fault dis
  have sub := b.sub.trans sdiff_subset
  have conn : (G.restrict ((G.verts \ S) \ A)).Linked 1 := by
    intro T ht hn
    rw [G.restrict_verts sub] at ht
    by_contra! lt
    have hz : (G.restrict ((G.verts \ S) \ A)).cross T = 0 := by omega
    have l := lower (Part.of_closed (ht.1.trans b.sub) hn (Frame.closed_trans b.closed_cut ht.1 hz))
    have m := lower (Part.of_closed (sdiff_subset.trans b.sub) (sdiff_nonempty.mpr ht.2)
      (Frame.closed_trans b.closed_cut sdiff_subset (Frame.closed_sdiff sub ht.1 hz)))
    have := G.cross_partition sub ht.1
    omega
  refine ⟨A,a,big,r,?_⟩
  rw [CutRows.rest]
  refine ⟨b,?_,conn⟩
  by_contra h
  exact none ⟨p,a.lower,a.upper,b,⟨conn,h⟩,CutRows.lower p hs b,by omega⟩ (by omega)

end Chroma.HighMark
end

/- HighCenterLemmas -/
section
/-! Original marks in a component and in a rooted branch of its bridge tree. -/
namespace Chroma.HighMark
open Finset

variable {V : Type} [DecidableEq V] {G W : Frame V} {S B T L D : Finset V}
  {x p : V} {k : ℕ} {f : ℕ → V} {c : Bool}

omit [DecidableEq V] in
theorem load_mono (W : Frame V) (h : D ⊆ T) : load W D ≤ load W T :=
  sum_le_sum_of_subset h

theorem load_bridge (h : W.Bridge T x p) : load W T = (W.restrict T).holes - 1 := by
  rw [W.holes_restrict h.sub, W.boundary_eq T, h.cross_eq_one, Nat.add_sub_cancel_left]
  rfl

theorem Site.strict (s : Site G k S f B) : B ⊂ G.verts := by
  refine ⟨s.shore.sub.trans sdiff_subset, fun h => ?_⟩
  have zero : G.cross B = 0 :=
    Frame.cross_zero_iff_closed.mpr fun u _ => (G.nb_sub u).trans h
  have := s.low
  omega

theorem Site.verts (s : Site G k S f B) : (G.restrict B).verts = B :=
  G.restrict_verts s.strict.1

theorem Site.holes_eq (s : Site G k S f B) : (G.restrict B).holes = G.cross B := by
  rw [G.holes_restrict s.strict.1, s.stage.cubic.boundary s.strict.1]

theorem Site.load_eq (s : Site G k S f B) : load (G.restrict B) B = G.cross B := by
  have e := s.holes_eq
  unfold Frame.holes at e
  rwa [s.verts] at e

theorem Site.load_le (s : Site G k S f B) : (G.restrict B).holes ≤ cap k :=
  s.holes_eq.trans_le s.high

theorem Site.load_ge (s : Site G k S f B) (h : Little (G.restrict B) T x p) :
    2 ≤ load (G.restrict B) T := by
  have n := (s.stage.shade s.strict).p3 T h.1.ssub ⟨x, h.1.src⟩
  rw [load_bridge h.1, (G.restrict B).holes_restrict h.1.sub]
  omega

theorem Site.plain (s : Site G k S f B) (h : (G.restrict B).Block L) :
    L.card = 1 ∨ ((G.restrict B).restrict L).OddRing := by
  have n := s.high
  unfold cap at n
  exact s.stage.plain_blocks s.strict s.fault.1 s.fault.2 (by split at n <;> omega) L h

/-- The distinguished block and the domain whose marks are being distributed.
For a noncentral block the domain is the shore beyond its parent. -/
structure BaseAt (W : Frame V) (T : Finset V) (x p : V) (c : Bool) (L : Finset V) : Prop
    extends Place W T x p c where
  block : W.Block L
  root : x ∈ L
  half : ∀ D ⊆ T, ∀ a b, W.Bridge D a b → b ∈ L → 2 * load W D ≤ W.holes

theorem BaseAt.parent (d : BaseAt W T x p c L) (e : c = false) : W.Bridge T x p := by
  simpa only [e, Bool.false_eq_true, ite_false] using d.form

theorem BaseAt.whole (d : BaseAt W T x p c L) (e : c = true) : T = W.verts := by
  simpa only [e, ite_true] using d.form

theorem BaseAt.sub (d : BaseAt W T x p c L) : T ⊆ W.verts := by
  cases c
  · exact (d.parent rfl).sub
  · exact (d.whole rfl).subset

theorem BaseAt.inside (d : BaseAt W T x p c L) : L ⊆ T := by
  cases c
  · exact (d.parent rfl).block_subset d.block d.root d.mem
  · rw [d.whole rfl]
    exact d.block.2.1

theorem BaseAt.linked (d : BaseAt W T x p c L) (hl : W.Linked 1) :
    (W.restrict T).Linked 1 := by
  cases c
  · exact (d.parent rfl).left_linked hl
  · rwa [d.whole rfl, W.restrict_self]

theorem Site.central_base (s : Site G k S f B) :
    ∃ x p L, BaseAt (G.restrict B) B x p true L := by
  obtain ⟨L, block, half⟩ := s.fault.1.centroid (by rw [s.verts]; exact s.shore.nonempty)
  obtain ⟨x, hx⟩ := block.1
  have xb : x ∈ B := (mem_inter.mp (block.2.1 hx)).2
  refine ⟨x, x, L, ⟨xb, s.verts.symm⟩, block, hx, ?_⟩
  intro D _ a b h hb
  rw [load_bridge h]
  exact half D a b h hb

theorem Little.twig_base (h : Little W T x p) : ∃ L, BaseAt W T x p false L := by
  obtain ⟨L, ⟨block, hx⟩, _⟩ := W.unique_block (h.1.sub h.1.src)
  exact ⟨L, ⟨h.1.src, h.1⟩, block, hx, fun _ sub _ _ _ _ =>
    (Nat.mul_le_mul_left _ (load_mono W sub)).trans h.2⟩

end Chroma.HighMark
end

/- HighSeats -/
section
/-! List every free incidence of the chosen block in cyclic order.
A singleton has three independent incidences with the same source. -/
namespace Chroma.HighMark
open Finset OS

variable {V : Type} [DecidableEq V] {G W : Frame V} {S B T L : Finset V}
  {x p : V} {k q : ℕ} {f v z : ℕ → V} {c : Bool}

structure Seats (G : Frame V) (B L : Finset V) (x p : V) (c : Bool)
    (q : ℕ) (v z : ℕ → V) : Prop where
  size : 1 ≤ q
  odd : q % 2 = 1
  image : (range q).image v = L
  circle : q = 1 ∨ (G.restrict B).Circuit q v
  first : v 0 = x
  contact : ∀ i < arity q c, z i ∈ G.nb (v (site q c i))
  fresh : ∀ i < arity q c, z i ∉ L
  distinct : q = 1 → Set.InjOn z (↑(range (arity q c)) : Set ℕ)
  skip : ∀ i < arity q c, c = false → v (site q c i) = x → z i ≠ p
  all : ∀ a ∈ L, ∀ b ∈ G.nb a, b ∉ L → (c = false ∧ a = x ∧ b = p) ∨
    ∃ i < arity q c, v (site q c i) = a ∧ z i = b

private theorem site_bound (n : 1 ≤ q) {i : ℕ} (h : i < arity q c) : site q c i < q := by
  unfold arity at h
  unfold site
  split_ifs at * <;> omega

theorem Seats.mem (r : Seats G B L x p c q v z) (i : ℕ) (hi : i < arity q c) :
    v (site q c i) ∈ L := by
  rw [← r.image]
  exact mem_image_of_mem v (mem_range.mpr (site_bound r.size hi))

theorem Seats.unique (r : Seats G B L x p c q v z) {i j : ℕ} (hi : i < arity q c)
    (hj : j < arity q c) (h : v (site q c i) = v (site q c j)) (e : z i = z j) :
    i = j := by
  rcases r.circle with one | circ
  · exact r.distinct one (mem_range.mpr hi) (mem_range.mpr hj) e
  have eq := circ.inj (mem_range.mpr (site_bound r.size hi))
    (mem_range.mpr (site_bound r.size hj)) h
  have := circ.size
  unfold site at eq
  split_ifs at eq <;> omega

omit [DecidableEq V] in
private theorem list_finite (x : V) (D : Finset V) (n : ℕ) (hn : D.card = n) :
    ∃ z : ℕ → V, (∀ i < n, z i ∈ D) ∧ Set.InjOn z (↑(range n) : Set ℕ) ∧
      ∀ a ∈ D, ∃ i < n, z i = a := by
  let e : Fin n ≃ ↥D := (Fintype.equivFinOfCardEq ((Fintype.card_coe D).trans hn)).symm
  let z := fun i => if h : i < n then (e ⟨i,h⟩).val else x
  have at_i (i : ℕ) (hi : i < n) : z i = (e ⟨i,hi⟩).val := dite_eq_left hi
  refine ⟨z, fun i hi => (at_i i hi).symm ▸ (e ⟨i,hi⟩).property, ?_, ?_⟩
  · intro i hi j hj eq
    rw [at_i i (mem_range.mp hi), at_i j (mem_range.mp hj)] at eq
    exact congrArg Fin.val (e.injective (Subtype.ext eq))
  intro a ha
  obtain ⟨i, hi⟩ := e.surjective ⟨a,ha⟩
  exact ⟨i, i.isLt, (at_i _ i.isLt).trans (congrArg Subtype.val hi)⟩

private theorem BaseAt.one_seats (d : BaseAt (G.restrict B) T x p c L)
    (s : Site G k S f B) (one : L.card = 1) :
    ∃ q v z, Seats G B L x p c q v z := by
  have eq : L = {x} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr d.root)
    (by rw [one,card_singleton])).symm
  have count := s.stage.cubic x (mem_inter.mp (d.block.2.1 d.root)).1
  let D := if c then G.nb x else (G.nb x).erase p
  have member (a : V) : a ∈ D ↔ a ∈ G.nb x ∧ (c = false → a ≠ p) := by
    cases c <;> simp [D, and_comm]
  have card : D.card = arity 1 c := by
    cases c
    · have e := G.restrict_sub B _ (d.parent rfl).edge
      change ((G.nb x).erase p).card = 2
      rw [card_erase_of_mem e, count]
    · exact count
  obtain ⟨z, hz, inj, all⟩ := list_finite x D _ card
  refine ⟨1, fun _ => x, z, le_rfl, rfl, by rw [eq, range_one, image_singleton],
    .inl rfl, rfl, fun i hi => ((member _).mp (hz i hi)).1, ?_, fun _ => inj,
    fun i hi hc _ => ((member _).mp (hz i hi)).2 hc, ?_⟩
  · intro i hi u
    have h := ((member _).mp (hz i hi)).1
    rw [eq,mem_singleton] at u
    exact G.ne h u.symm
  intro a ha b hb _
  have hax : a = x := mem_singleton.mp (eq ▸ ha)
  rw [hax] at hb
  by_cases hp : c = false ∧ b = p
  · exact .inl ⟨hp.1, hax, hp.2⟩
  obtain ⟨i, hi, e⟩ := all b ((member b).mpr ⟨hb, fun hc e => hp ⟨hc,e⟩⟩)
  exact .inr ⟨i, hi, hax.symm, e⟩

/-- Reverse the order supplied by last_circuit so the parent comes first. -/
private theorem ring_start (r : W.OddRing) (hx : x ∈ W.verts) :
    ∃ q v, W.Circuit q v ∧ q % 2 = 1 ∧ v 0 = x ∧ (range q).image v = W.verts := by
  obtain ⟨l, h, all, odd⟩ := r
  obtain ⟨t, ht, eq, len⟩ := h.reroot (List.mem_toFinset.mp (all.symm ▸ hx))
  obtain ⟨u, hu, image, last⟩ := ht.last_circuit
  rw [List.length_cons] at len
  let q := t.length + 1
  let v := fun i => u (t.length - i)
  have lt (i : ℕ) : t.length - i < q := Nat.lt_succ_of_le (Nat.sub_le _ _)
  have circ : W.Circuit q v := by
    refine ⟨hu.size, ?_, ?_⟩
    · intro i hi j hj e
      have hit := hu.inj (mem_range.mpr (lt i)) (mem_range.mpr (lt j)) e
      have hi' : i < t.length+1 := mem_range.mp hi
      have hj' : j < t.length+1 := mem_range.mp hj
      omega
    intro i hi
    have e : roll (t.length+1) (t.length - roll q i) = t.length - i := by
      unfold roll q
      split_ifs <;> omega
    have edge := W.symm (hu.edge _ (lt (roll q i)))
    rw [e] at edge
    exact edge
  refine ⟨q, v, circ, by unfold q; rw [len]; exact Nat.odd_iff.mp odd, last, ?_⟩
  refine Eq.trans ?_ (image.symm.trans (eq.trans all))
  apply eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    exact mem_image_of_mem u (mem_range.mpr (lt i))
  rw [card_image_of_injOn hu.inj, card_image_of_injOn circ.inj]

private theorem BaseAt.ring_seats (d : BaseAt (G.restrict B) T x p c L)
    (s : Site G k S f B) (r : ((G.restrict B).restrict L).OddRing) :
    ∃ q v z, Seats G B L x p c q v z := by
  obtain ⟨q, v, circ, odd, first, im⟩ :=
    ring_start r (mem_inter.mpr ⟨d.block.2.1 d.root, d.root⟩)
  rw [(G.restrict B).restrict_verts d.block.2.1] at im
  have sub := d.block.2.1.trans inter_subset_right
  have slots (a : V) (ha : a ∈ L) : (G.nb a \ L).card = 1 := by
    have deg := r.degree (mem_inter.mpr ⟨d.block.2.1 ha,ha⟩)
    rw [G.restrict_restrict sub, G.restrict_nb ha] at deg
    have := card_sdiff_add_card_inter (G.nb a) L
    have := s.stage.cubic a (s.strict.1 (sub ha))
    omega
  have n := circ.size
  have big : q ≠ 1 := by omega
  have pos : 1 ≤ q := by omega
  have mem (i : ℕ) (hi : i < arity q c) : v (site q c i) ∈ L :=
    im ▸ mem_image_of_mem v (mem_range.mpr (site_bound pos hi))
  let _ : Nonempty V := ⟨x⟩
  choose! z hz using fun i (hi : i < arity q c) => card_eq_one.mp (slots _ (mem i hi))
  have hit (i : ℕ) (hi : i < arity q c) : z i ∈ G.nb (v (site q c i)) \ L :=
    (hz i hi).symm ▸ mem_singleton_self _
  refine ⟨q, v, z, pos, odd, im,
    .inr ⟨circ.size, circ.inj, fun i hi => (G.restrict B).restrict_sub _ _ (circ.edge i hi)⟩,
    first, fun i hi => (mem_sdiff.mp (hit i hi)).1,
    fun i hi => (mem_sdiff.mp (hit i hi)).2, fun h => (big h).elim, ?_, ?_⟩
  · intro i hi hc eq
    have e := circ.inj (mem_range.mpr (site_bound pos hi)) (mem_range.mpr pos)
      (eq.trans first.symm)
    simp [site,big,hc] at e
  intro a ha b hb out
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (im.symm ▸ ha)
  have lt := mem_range.mp hj
  have use_site (i : ℕ) (hi : i < arity q c) (e : site q c i = j) :
      ∃ i < arity q c, v (site q c i) = v j ∧ z i = b := by
    refine ⟨i,hi,congrArg v e,?_⟩
    have h := hz i hi
    rw [e] at h
    exact (mem_singleton.mp (h ▸ mem_sdiff.mpr ⟨hb,out⟩)).symm
  cases c
  · by_cases hj0 : j = 0
    · subst j
      have parent := d.parent rfl
      have edge := G.restrict_sub B _ parent.edge
      have outp : p ∉ L := fun a => (mem_sdiff.mp parent.dst).2 (d.inside a)
      rw [first] at hb
      exact .inl ⟨rfl, first, card_le_one_iff.mp (slots x d.root).le
        (mem_sdiff.mpr ⟨hb,out⟩) (mem_sdiff.mpr ⟨edge,outp⟩)⟩
    exact .inr (use_site (j-1) (by simp [arity,big]; omega) (by simp [site,big]; omega))
  exact .inr (use_site j (by simpa [arity,big] using lt) (by simp [site,big]))

theorem BaseAt.seats (d : BaseAt (G.restrict B) T x p c L) (s : Site G k S f B) :
    ∃ q v z, Seats G B L x p c q v z := by
  rcases s.plain d.block with one | ring
  · exact d.one_seats s one
  · exact d.ring_seats s ring

end Chroma.HighMark
end

/- HighSprout -/
section
/-! Cut off the branches indexed by an ordered list of block incidences. -/
namespace Chroma.HighMark
open Finset

variable {V : Type} [DecidableEq V] {G W : Frame V} {S B T L D E : Finset V}
  {x p a b r t : V} {k q : ℕ} {f v z : ℕ → V} {c : Bool} {U : ℕ → Finset V}

structure Petals (G : Frame V) (S B T L : Finset V) (c : Bool) (q : ℕ) (v z : ℕ → V)
    (U : ℕ → Finset V) : Prop where
  part : ∀ i < arity q c,
    (U i = ∅ ∧ z i ∈ S) ∨ Little (G.restrict B) (U i) (z i) (v (site q c i))
  smaller : ∀ i < arity q c, U i ⊂ T
  off : ∀ i < arity q c, Disjoint (U i) L
  sep : ∀ i < arity q c, ∀ j < arity q c, i ≠ j → Disjoint (U i) (U j)

/-- Removing the parent incidence ensures all the other branches point
further into the current domain. -/
private theorem BaseAt.under (d : BaseAt W T x p c L) (hl : W.Linked 1)
    (h : W.Bridge D b a) (ha : a ∈ L) (away : Disjoint D L)
    (skip : c = false → a = x → b ≠ p) : D ⊂ T := by
  cases c
  · have parent := d.parent rfl
    rcases parent.ssub_or_disjoint hl h (disjoint_right.mp away d.root) with sub | sep
    · exact sub
    obtain ⟨ax, bp⟩ := parent.only (d.inside ha) (disjoint_left.mp sep h.src) (W.symm h.edge)
    exact (skip rfl ax bp).elim
  rw [d.whole rfl]
  exact h.ssub

private theorem BaseAt.branch (d : BaseAt (G.restrict B) T x p c L) (s : Site G k S f B)
    (ha : a ∈ L) (edge : b ∈ G.nb a) (out : b ∉ L) (skip : c = false → a = x → b ≠ p) :
    ∃ D, ((D = ∅ ∧ b ∈ S) ∨ Little (G.restrict B) D b a) ∧ D ⊂ T ∧ Disjoint D L := by
  have ab : a ∈ B := (mem_inter.mp (d.block.2.1 ha)).2
  by_cases bb : b ∈ B
  · obtain ⟨A, h⟩ := s.fault.1.bridge_of_exit d.block ha
      (G.restrict_mem.mpr ⟨ab, edge, bb⟩) out
    have sub := h.block_subset d.block ha h.src
    have away : Disjoint ((G.restrict B).verts \ A) L :=
      disjoint_left.mpr fun _ u t => (mem_sdiff.mp u).2 (sub t)
    have ss := d.under s.fault.1 h.swap ha away skip
    exact ⟨_, .inr ⟨h.swap, d.half _ ss.1 _ _ h.swap ha⟩, ss, away⟩
  exact ⟨∅, .inl ⟨rfl, s.shore.closed a ab b edge bb⟩,
    ⟨empty_subset _, fun h => notMem_empty _ (h d.mem)⟩, disjoint_empty_left _⟩

private theorem far_apart (hl : W.Linked 1) (h : W.Bridge D r a)
    (e : W.Bridge E t b) (ha : a ∉ E) (hb : b ∉ D) (ne : a = b → r = t → False) :
    Disjoint D E := by
  have no : t ∉ D := by
    intro m
    obtain ⟨eq, eq'⟩ := h.only m hb e.edge
    exact ne eq'.symm eq.symm
  rcases e.ssub_or_disjoint hl h no with sub | sep
  · obtain ⟨eq, eq'⟩ := e.only (sub.1 h.src) ha h.edge
    exact (ne eq' eq).elim
  exact sep

theorem BaseAt.petals (d : BaseAt (G.restrict B) T x p c L) (s : Site G k S f B)
    (u : Seats G B L x p c q v z) : ∃ U, Petals G S B T L c q v z U := by
  choose! U h using fun i (hi : i < arity q c) =>
    d.branch s (u.mem i hi) (u.contact i hi) (u.fresh i hi) (u.skip i hi)
  refine ⟨U, fun i hi => (h i hi).1, fun i hi => (h i hi).2.1,
    fun i hi => (h i hi).2.2, ?_⟩
  intro i hi j hj ne
  rcases (h i hi).1 with ⟨a, _⟩ | a
  · rw [a]
    exact disjoint_empty_left _
  rcases (h j hj).1 with ⟨b, _⟩ | b
  · rw [b]
    exact disjoint_empty_right _
  exact far_apart s.fault.1 a.1 b.1
    (disjoint_right.mp (h j hj).2.2 (u.mem i hi))
    (disjoint_right.mp (h i hi).2.2 (u.mem j hj))
    (fun e e' => ne (u.unique hi hj e e'))

theorem Petals.empty_iff (h : Petals G S B T L c q v z U) (s : Site G k S f B)
    (i : ℕ) (hi : i < arity q c) : U i = ∅ ↔ z i ∉ B := by
  rcases h.part i hi with ⟨e, m⟩ | a
  · exact ⟨fun _ b => (mem_sdiff.mp (s.shore.sub b)).2 m, fun _ => e⟩
  have src := a.1.src
  have sub := (mem_inter.mp (a.1.sub src)).2
  exact ⟨fun e => (notMem_empty _ (e ▸ src)).elim, fun out => (out sub).elim⟩

theorem Petals.cover (h : Petals G S B T L c q v z U) (s : Site G k S f B)
    (d : BaseAt (G.restrict B) T x p c L) (u : Seats G B L x p c q v z) :
    L ∪ (range (arity q c)).biUnion U = T := by
  have sub : L ∪ (range (arity q c)).biUnion U ⊆ T := by
    refine union_subset d.inside ?_
    intro a ha
    obtain ⟨i, hi, m⟩ := mem_biUnion.mp ha
    exact (h.smaller i (mem_range.mp hi)).1 m
  apply Subset.antisymm sub
  by_contra miss
  have ss : L ∪ (range (arity q c)).biUnion U ⊂ ((G.restrict B).restrict T).verts := by
    rw [(G.restrict B).restrict_verts d.sub]
    exact ⟨sub, miss⟩
  obtain ⟨a, ha, b, hb, out⟩ :=
    (d.linked s.fault.1).exists_exit ss (d.block.1.mono subset_union_left)
  obtain ⟨_, e, bt⟩ := (G.restrict B).restrict_mem.mp hb
  obtain ⟨_, edge, bb⟩ := G.restrict_mem.mp e
  apply out
  rcases mem_union.mp ha with al | limb
  · rcases u.all a al b edge (fun m => out (mem_union_left _ m))
      with ⟨hc, _, eq⟩ | ⟨i, hi, _, eq⟩
    · exact ((mem_sdiff.mp (d.parent hc).dst).2 (eq ▸ bt)).elim
    rcases h.part i hi with ⟨_, m⟩ | br
    · exact ((mem_sdiff.mp (s.shore.sub bb)).2 (eq ▸ m)).elim
    exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_range.mpr hi, eq ▸ br.1.src⟩)
  obtain ⟨i, hi, m⟩ := mem_biUnion.mp limb
  rcases h.part i (mem_range.mp hi) with ⟨empty, _⟩ | br
  · exact (notMem_empty _ (empty ▸ m)).elim
  have outside : b ∉ U i := fun e => out (mem_union_right _ (mem_biUnion.mpr ⟨i, hi, e⟩))
  exact mem_union_left _ ((br.1.only m outside e).2.symm ▸ u.mem i (mem_range.mp hi))

end Chroma.HighMark
end

/- HighFlower -/
section
/-! Weight conservation for a rooted branch and for a central block.
A direct incidence with the board contributes one mark. -/
namespace Chroma.HighMark
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S B T L : Finset V}
  {x p : V} {k q : ℕ} {f v z : ℕ → V} {c : Bool} {U : ℕ → Finset V}

/-- Count the marks borne by the block itself by directed incidences.
The endpoint on the board may recur, so both endpoints are needed. -/
private theorem Seats.direct_count (u : Seats G B L x p c q v z) (s : Site G k S f B)
    (d : BaseAt (G.restrict B) T x p c L) :
    ((range (arity q c)).filter fun i => z i ∉ B).card = load (G.restrict B) L := by
  have count : load (G.restrict B) L = ∑ a ∈ L, (G.nb a \ B).card := by
    refine sum_congr rfl fun a ha => ?_
    obtain ⟨ag, ab⟩ := mem_inter.mp (d.block.2.1 ha)
    rw [G.restrict_nb ab]
    have := s.stage.cubic a ag
    have := card_sdiff_add_card_inter (G.nb a) B
    omega
  rw [count, ← card_sigma]
  refine card_bij (fun i _ => ⟨v (site q c i),z i⟩) ?_ ?_ ?_
  · intro i hi
    obtain ⟨m, out⟩ := mem_filter.mp hi
    have lt := mem_range.mp m
    exact mem_sigma.mpr ⟨u.mem i lt, mem_sdiff.mpr ⟨u.contact i lt, out⟩⟩
  · intro i hi j hj e
    exact u.unique (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1)
      (congrArg Sigma.fst e) (congrArg (fun p : Σ _ : V, V => p.2) e)
  rintro ⟨a,b⟩ h
  obtain ⟨al, m⟩ := mem_sigma.mp h
  obtain ⟨edge, out⟩ := mem_sdiff.mp m
  rcases u.all a al b edge (fun m => out (mem_inter.mp (d.block.2.1 m)).2)
      with ⟨hc, _, e⟩ | ⟨i, hi, ia, ib⟩
  · exact (out (e.symm ▸ (G.restrict_mem.mp (d.parent hc).edge).2.2)).elim
  refine ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, fun h => out (ib ▸ h)⟩, ?_⟩
  rw [ia,ib]

theorem Petals.weight (h : Petals G S B T L c q v z U) (s : Site G k S f B)
    (d : BaseAt (G.restrict B) T x p c L) (u : Seats G B L x p c q v z) :
    (∑ i ∈ range (arity q c), childCost (G.restrict B) (U i)) = load (G.restrict B) T := by
  have cost (i : ℕ) (hi : i ∈ range (arity q c)) :
      childCost (G.restrict B) (U i) =
        (if z i ∉ B then 1 else 0) + load (G.restrict B) (U i) := by
    have eq := h.empty_iff s i (mem_range.mp hi)
    by_cases e : U i = ∅
    · rw [ite_eq_left (eq.mp e), e]
      simp [childCost, load]
    rw [childCost, ite_eq_right e, ite_eq_right (mt eq.mpr e), zero_add]
  have apart : Disjoint L ((range (arity q c)).biUnion U) := by
    apply disjoint_left.mpr
    intro a ha hu
    obtain ⟨i, hi, m⟩ := mem_biUnion.mp hu
    exact disjoint_right.mp (h.off i (mem_range.mp hi)) ha m
  have pair : (↑(range (arity q c)) : Set ℕ).PairwiseDisjoint U :=
    fun i hi j hj ne => h.sep i (mem_range.mp hi) j (mem_range.mp hj) ne
  rw [sum_congr rfl cost, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul,
    mul_one, u.direct_count s d, ← h.cover s d u]
  unfold load
  rw [sum_union apart, sum_biUnion pair]

theorem BaseAt.flower (d : BaseAt (G.restrict B) T x p c L) (s : Site G k S f B) :
    ∃ q v z U, Flower G S B T x p c q v z U := by
  obtain ⟨q, v, z, u⟩ := d.seats s
  obtain ⟨U, h⟩ := d.petals s u
  refine ⟨q, v, z, U, u.size, u.odd, ?_, ?_, u.circle, fun _ => u.first, u.contact,
    u.distinct, h.part, h.smaller, ?_, h.sep, h.weight s d u⟩
  · rw [u.image]
    exact d.block
  · rw [u.image]
    exact d.inside
  · rw [u.image]
    exact h.off

theorem Site.center (s : Site G k S f B) :
    ∃ x p q v z U, Flower G S B B x p true q v z U := by
  obtain ⟨x, p, L, d⟩ := s.central_base
  exact ⟨x, p, d.flower s⟩

theorem Site.twig (s : Site G k S f B) (h : Little (G.restrict B) T x p) :
    ∃ q v z U, Flower G S B T x p false q v z U := by
  obtain ⟨L, d⟩ := h.twig_base
  exact d.flower s

end Chroma.HighMark
end

/- HighFlowerBounds -/
section
/-! Numerical bounds needed when enumerating rooted branches by their load. -/
namespace Chroma.HighMark
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S B T : Finset V}
  {x p : V} {k q : ℕ} {f v z : ℕ → V} {c : Bool} {U : ℕ → Finset V}

namespace Flower

theorem cost_bounds (d : Flower G S B T x p c q v z U) (s : Site G k S f B)
    (i : ℕ) (hi : i < arity q c) :
    1 ≤ childCost (G.restrict B) (U i) ∧
      2 * childCost (G.restrict B) (U i) ≤ (G.restrict B).holes := by
  rcases d.part i hi with ⟨empty, _⟩ | little
  · rw [childCost, ite_eq_left empty, s.holes_eq]
    have := s.low
    omega
  have ne : U i ≠ ∅ := fun e => notMem_empty _ (e ▸ little.1.src)
  rw [childCost, ite_eq_right ne]
  exact ⟨le_trans (by decide) (s.load_ge little), little.2⟩

theorem arity_ge (d : Flower G S B T x p c q v z U) : 2 ≤ arity q c := by
  have := d.size
  have := d.odd
  unfold arity
  split_ifs <;> omega

theorem arity_le (d : Flower G S B T x p c q v z U) (s : Site G k S f B) :
    arity q c ≤ load (G.restrict B) T := by
  have h : ∑ _ ∈ range (arity q c), 1 ≤
      ∑ i ∈ range (arity q c), childCost (G.restrict B) (U i) :=
    sum_le_sum fun i hi => (d.cost_bounds s i (mem_range.mp hi)).1
  rwa [sum_const, card_range, smul_eq_mul, mul_one, d.weight] at h

theorem child_lt (d : Flower G S B T x p c q v z U) (s : Site G k S f B)
    (i : ℕ) (hi : i < arity q c) :
    childCost (G.restrict B) (U i) < load (G.restrict B) T := by
  have mem := mem_range.mpr hi
  have split := sum_erase_add _ (fun j => childCost (G.restrict B) (U j)) mem
  rw [d.weight] at split
  have h : ∑ _ ∈ (range (arity q c)).erase i, 1 ≤
      ∑ j ∈ (range (arity q c)).erase i, childCost (G.restrict B) (U j) :=
    sum_le_sum fun j hj => (d.cost_bounds s j (mem_range.mp (mem_erase.mp hj).2)).1
  rw [sum_const, card_erase_of_mem mem, card_range, smul_eq_mul, mul_one] at h
  have := d.arity_ge
  omega

theorem center_size (d : Flower G S B B x p true q v z U) (s : Site G k S f B) :
    q ≤ 9 := by
  have ar := d.arity_le s
  rw [s.load_eq] at ar
  have := d.odd
  have bound := s.high
  unfold cap at bound
  simp only [arity, ite_true, Nat.sub_zero] at ar
  split at bound <;> split at ar <;> omega

theorem twig_size (d : Flower G S B T x p false q v z U) (s : Site G k S f B)
    (h : Little (G.restrict B) T x p) : q ≤ 5 := by
  have ar := d.arity_le s
  have := d.odd
  have := h.2
  have bound := s.load_le
  unfold cap at bound
  simp only [arity, Bool.false_eq_true, ite_false] at ar
  split at bound <;> split at ar <;> omega

end Flower
end Chroma.HighMark
end

/- HighKin -/
section
namespace Chroma.HighMark
open Finset

variable {k : ℕ}

private theorem board_entries (lo : 79 ≤ k) (hi : k < 83) :
    ∀ j < (row k).length, (typed (row k) j).card < 3 →
      (⟨0,1,⟨0,j,[]⟩⟩ : Entry) ∈ book k := by
  interval_cases k <;> decide +kernel

variable {V : Type} [DecidableEq V] {G : Frame V} {S B : Finset V} {f : ℕ → V}

/-- A contact from the component to the original board uses a deficient
row and hence has an empty branch of weight one in the child table. -/
theorem Site.board_book (s : Site G k S f B) {x y : V} (hx : x ∈ B) (hy : y ∈ S)
    (e : y ∈ G.nb x) :
    ∃ i < (book k).length, ∃ j < (row k).length,
      child k i = ⟨0,1,⟨0,j,[]⟩⟩ ∧ f j = y := by
  obtain ⟨j,hj,rfl⟩ := s.chart_preimage hy
  have lt : (G.restrict S).nb (f j) ⊂ G.nb (f j) :=
    ⟨G.restrict_sub _ _,fun h =>
      (mem_sdiff.mp (s.shore.sub hx)).2 (G.restrict_mem.mp (h (G.symm e))).2.2⟩
  have degree := (card_lt_card lt).trans_le (G.bound _)
  rw [s.chart.nb _ hj,s.chart.copy.card hj (Oct.chartWF s.index)] at degree
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp (board_entries s.lower s.upper j hj degree)
  exact ⟨i,hi,j,hj,(List.getD_eq_getElem _ _ hi).trans eq,rfl⟩

end Chroma.HighMark
end

/- HighSpin -/
section
/-! Changing the order of the children of a block.  A rooted block may
be reflected about its parent.  A central block may also turn through
one step, which suffices for all rotations.  When the block is a single
vertex, these actions permute the sockets at the same vertex. -/

namespace Chroma.HighMark
open Finset

private abbrev Spins (n : ℕ) (f : ℕ → ℕ) :=
  Set.BijOn f (↑(range n) : Set ℕ) (↑(range n) : Set ℕ)

private theorem spin_lt {n i : ℕ} {f : ℕ → ℕ} (h : Spins n f) (hi : i < n) :
    f i < n :=
  mem_range.mp (h.mapsTo (mem_range.mpr hi))

private theorem roll_bij (n : ℕ) : Spins n (OS.roll n) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    exact mem_range.mpr (OS.roll_lt (lt_of_le_of_lt (Nat.zero_le _) (mem_range.mp hi)) i)
  · intro i hi j hj e
    have a := mem_range.mp hi
    have b := mem_range.mp hj
    unfold OS.roll at e
    split_ifs at e <;> omega
  intro i hi
  obtain ⟨j,hj,e⟩ := OS.roll_prev (mem_range.mp hi)
  exact ⟨j,mem_range.mpr hj,e⟩

private def mirror (n i : ℕ) := n - 1 - i

private def reflect (q : ℕ) (center : Bool) (i : ℕ) :=
  if center then mirror q i else if i = 0 then 0 else q - i

private theorem reflect_bij (q : ℕ) (center : Bool) : Spins q (reflect q center) := by
  have h (i : ℕ) (hi : i < q) :
      reflect q center i < q ∧ reflect q center (reflect q center i) = i := by
    cases center <;> simp only [reflect,mirror,Bool.false_eq_true,ite_false,ite_true]
    · split_ifs <;> omega
    omega
  refine ⟨fun i hi => mem_range.mpr (h i (mem_range.mp hi)).1,?_,?_⟩
  · intro i hi j hj e
    exact (h i (mem_range.mp hi)).2.symm.trans
      ((congrArg (reflect q center) e).trans (h j (mem_range.mp hj)).2)
  intro i hi
  obtain ⟨hi',e⟩ := h i (mem_range.mp hi)
  exact ⟨_,mem_range.mpr hi',e⟩

private theorem mirror_bij (n : ℕ) : Spins n (mirror n) :=
  reflect_bij n true

variable {q i : ℕ} {center : Bool}

private theorem reflect_step (center : Bool) (hi : i < q) :
    OS.roll q (reflect q center (OS.roll q i)) = reflect q center i := by
  cases center
  · by_cases h : i + 1 < q
    · rw [show OS.roll q i = i + 1 from ite_eq_left h,
        show reflect q false (i+1) = q-(i+1) by simp [reflect]]
      simp only [OS.roll,reflect,Bool.false_eq_true,ite_false]
      split_ifs <;> omega
    rw [show OS.roll q i = 0 from ite_eq_right h,show reflect q false 0 = 0 from rfl]
    simp only [OS.roll,reflect,Bool.false_eq_true,ite_false]
    split_ifs <;> omega
  simp only [reflect,ite_true,OS.roll,mirror]
  split_ifs <;> omega

private theorem reflect_site (hi : i < arity q center) :
    reflect q center (site q center i) = site q center (mirror (arity q center) i) := by
  by_cases h : q = 1
  · subst q
    cases center <;> rfl
  cases center <;> simp [site,arity,reflect,mirror,h] at hi ⊢
  omega

private theorem roll_site (q i : ℕ) :
    OS.roll q (site q true i) = site q true (OS.roll (arity q true) i) := by
  by_cases h : q = 1
  · subst q
    rfl
  simp [site,arity,h]

variable {V : Type} [DecidableEq V] {G : Frame V} {S B T : Finset V}
  {x p : V} {v z : ℕ → V} {U : ℕ → Finset V}

private theorem spin_image {f : ℕ → ℕ} (hf : Spins q f) :
    (range q).image (v ∘ f) = (range q).image v := by
  ext w
  constructor
  · intro hw
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    exact mem_image_of_mem v (hf.mapsTo hj)
  intro hw
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
  obtain ⟨i,hi,e⟩ := hf.surjOn hj
  exact mem_image.mpr ⟨i,hi,congrArg v e⟩

private theorem Flower.changeOrder (d : Flower G S B T x p center q v z U)
    {f g : ℕ → ℕ} (hf : Spins q f) (hg : Spins (arity q center) g)
    (siteEq : ∀ i < arity q center, f (site q center i) = site q center (g i))
    (fix : center = false → f 0 = 0)
    (circ : (G.restrict B).Circuit q v → (G.restrict B).Circuit q (v ∘ f)) :
    Flower G S B T x p center q (v ∘ f) (z ∘ g) (U ∘ g) where
  size := d.size
  odd := d.odd
  core := by rw [spin_image hf]; exact d.core
  inside := by rw [spin_image hf]; exact d.inside
  circle := d.circle.imp_right circ
  root := by
    intro h
    rw [Function.comp_apply,fix h,d.root h]
  contact := by
    intro i hi
    simp only [Function.comp_apply,siteEq i hi]
    exact d.contact _ (spin_lt hg hi)
  distinct := fun h => (d.distinct h).comp hg.injOn hg.mapsTo
  part := by
    intro i hi
    simp only [Function.comp_apply,siteEq i hi]
    exact d.part _ (spin_lt hg hi)
  smaller := fun _ hi => d.smaller _ (spin_lt hg hi)
  off := by
    intro i hi
    rw [spin_image hf]
    exact d.off _ (spin_lt hg hi)
  sep := fun _ hi _ hj ne => d.sep _ (spin_lt hg hi) _ (spin_lt hg hj)
    (fun e => ne (hg.injOn (mem_range.mpr hi) (mem_range.mpr hj) e))
  weight := by
    rw [← d.weight]
    apply sum_bij (fun i _ => g i)
    · exact fun _ hi => hg.mapsTo hi
    · exact fun _ hi _ hj => hg.injOn hi hj
    · intro i hi
      obtain ⟨j,hj,e⟩ := hg.surjOn hi
      exact ⟨j,hj,e⟩
    exact fun _ _ => rfl

private theorem Flower.reflected (d : Flower G S B T x p center q v z U) :
    Flower G S B T x p center q (v ∘ reflect q center)
      (z ∘ mirror (arity q center)) (U ∘ mirror (arity q center)) := by
  have h := reflect_bij q center
  apply d.changeOrder h (mirror_bij _) (fun _ hi => reflect_site hi)
    (fun e => by rw [e]; rfl)
  intro c
  refine ⟨c.size,c.inj.comp h.injOn h.mapsTo,?_⟩
  intro i hi
  have e := c.edge _ (spin_lt h (OS.roll_lt c.pos i))
  rw [reflect_step center hi] at e
  exact (G.restrict B).symm e

private theorem Flower.turned (d : Flower G S B T x p true q v z U) :
    Flower G S B T x p true q (v ∘ OS.roll q)
      (z ∘ OS.roll (arity q true)) (U ∘ OS.roll (arity q true)) := by
  have h := roll_bij q
  apply d.changeOrder h (roll_bij _) (fun i _ => roll_site q i) (by simp)
  exact fun c => ⟨c.size,c.inj.comp h.injOn h.mapsTo,fun i _ => c.edge _ (OS.roll_lt c.pos i)⟩

private theorem get_reverse {l : List ℕ} (hi : i < l.reverse.length) :
    l.reverse.getD i 0 = l.getD (mirror l.length i) 0 := by
  rw [List.getD_eq_getElem _ _ hi,List.getElem_reverse,← List.getD_eq_getElem _ 0,mirror]

private theorem get_turn {l : List ℕ} (hi : i < (l.rotate 1).length) :
    (l.rotate 1).getD i 0 = l.getD (OS.roll l.length i) 0 := by
  have h : i < l.length := by simpa using hi
  have e : (i + 1) % l.length = OS.roll l.length i := by
    by_cases b : i + 1 < l.length
    · rw [Nat.mod_eq_of_lt b,OS.roll,ite_eq_left b]
    rw [OS.roll,ite_eq_right b,show i + 1 = l.length by omega,Nat.mod_self]
  rw [List.getD_eq_getElem _ _ hi,List.getElem_rotate,
    ← List.getD_eq_getElem _ 0,e]

private def Arranged (G : Frame V) (S B T : Finset V) (x p : V) (center : Bool)
    (q : ℕ) (z : ℕ → V) (U : ℕ → Finset V) (ids l : List ℕ) : Prop :=
  l.Perm ids ∧ ∃ (v' : ℕ → V) (pi : ℕ → ℕ),
    Flower G S B T x p center q v' (z ∘ pi) (U ∘ pi) ∧ Spins (arity q center) pi ∧
      ∀ i < l.length, l.getD i 0 = ids.getD (pi i) 0

variable {ids l : List ℕ}

private theorem Arranged.reverse (h : Arranged G S B T x p center q z U ids l)
    (hlen : ids.length = arity q center) : Arranged G S B T x p center q z U ids l.reverse := by
  obtain ⟨perm,v',pi,d,hpi,e⟩ := h
  have len := perm.length_eq.trans hlen
  refine ⟨l.reverse_perm.trans perm,v' ∘ reflect q center,pi ∘ mirror (arity q center),
    d.reflected,hpi.comp (mirror_bij _),?_⟩
  intro i hi
  rw [get_reverse hi,e _ (spin_lt (mirror_bij _) (by simpa using hi)),len,Function.comp_apply]

private theorem Arranged.turn (h : Arranged G S B T x p true q z U ids l)
    (hlen : ids.length = arity q true) : Arranged G S B T x p true q z U ids (l.rotate 1) := by
  obtain ⟨perm,v',pi,d,hpi,e⟩ := h
  have len := perm.length_eq.trans hlen
  refine ⟨(l.rotate_perm 1).trans perm,v' ∘ OS.roll q,pi ∘ OS.roll (arity q true),
    d.turned,hpi.comp (roll_bij _),?_⟩
  intro i hi
  rw [get_turn hi,e _ (spin_lt (roll_bij _) (by simpa using hi)),len,Function.comp_apply]

private theorem Arranged.rotate (h : Arranged G S B T x p true q z U ids l)
    (hlen : ids.length = arity q true) (j : ℕ) :
    Arranged G S B T x p true q z U ids (l.rotate j) := by
  induction j with
  | zero => rw [List.rotate_zero]; exact h
  | succ j ih =>
    rw [← List.rotate_rotate]
    exact ih.turn hlen

/-- Among the attainable child words take a greatest one.  The chosen
permutation is recorded so that all child witnesses can be transported
even in the presence of repeated letters. -/
theorem Flower.relabel (d : Flower G S B T x p center q v z U) (ids : List ℕ)
    (hlen : ids.length = arity q center) :
    ∃ (v' : ℕ → V) (pi : ℕ → ℕ) (ids' : List ℕ),
      Flower G S B T x p center q v' (z ∘ pi) (U ∘ pi) ∧
      Set.BijOn pi (↑(range (arity q center)) : Set ℕ) (↑(range (arity q center)) : Set ℕ) ∧
      ids'.length = ids.length ∧ (∀ i < ids'.length, ids'.getD i 0 = ids.getD (pi i) 0) ∧
      (center = false → ids'.reverse ≤ ids') ∧
      (center = true → ∀ j < ids'.length,
        ids'.rotate j ≤ ids' ∧ (ids'.rotate j).reverse ≤ ids') := by
  classical
  let P := Arranged G S B T x p center q z U ids
  let K := ids.permutations.toFinset.filter P
  have good {l : List ℕ} (h : P l) : l ∈ K :=
    mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_permutations.mpr h.1),h⟩
  have nonempty : K.Nonempty :=
    ⟨ids,good ⟨.refl _,v,id,d,Set.bijOn_id _,fun _ _ => rfl⟩⟩
  let best := K.max' nonempty
  have picked : Arranged G S B T x p center q z U ids best :=
    (mem_filter.mp (K.max'_mem nonempty)).2
  have top {l : List ℕ} (h : P l) : l ≤ best := K.le_max' _ (good h)
  obtain ⟨v',pi,d',hpi,e⟩ := picked.2
  refine ⟨v',pi,best,d',hpi,picked.1.length_eq,e,fun _ => top (picked.reverse hlen),?_⟩
  rintro rfl j _
  have rotated := picked.rotate hlen j
  exact ⟨top rotated,top (rotated.reverse hlen)⟩

end Chroma.HighMark
end

import Conjectures.ArxivProblems.FourHomogeneous.Part01
import Conjectures.ArxivProblems.FourHomogeneous.Part05
import Conjectures.ArxivProblems.FourHomogeneous.Part06
import Conjectures.ArxivProblems.FourHomogeneous.Part07
import Conjectures.ArxivProblems.FourHomogeneous.Part08
import Conjectures.ArxivProblems.FourHomogeneous.Part14
import Conjectures.ArxivProblems.FourHomogeneous.Part17
import Conjectures.ArxivProblems.FourHomogeneous.Part18
import Conjectures.ArxivProblems.FourHomogeneous.Part19
import Conjectures.ArxivProblems.FourHomogeneous.Part20

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- QuadChain -/
section
/-! Each internal edge added to a set reduces its boundary by two.
In a chain of three six-vertex pieces two new edges cannot reach all
pieces. In a chain of two the complement of a piece has order ten. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G A B H J : Frame V} {x y : V}

private theorem Adds.boundary_left (h : A.Adds B x y) {T : Finset V} (hy : y ∈ T) :
    3 - (A.nb x ∩ T).card = 3 - (B.nb x ∩ T).card + 1 := by
  have he : B.nb x ∩ T = insert y (A.nb x ∩ T) := by
    rw [h.at_left]
    ext z
    by_cases hz : z = y <;> simp [hz,hy]
  have hs := card_le_card (show B.nb x ∩ T ⊆ B.nb x from inter_subset_left)
  have hn : y ∉ A.nb x ∩ T := fun e => h.fresh (mem_inter.mp e).1
  rw [he,card_insert_of_notMem hn] at hs ⊢
  have := B.bound x
  omega

theorem Adds.boundary_cost (h : A.Adds B x y) (T : Finset V) :
    A.boundary T = B.boundary T + if x ∈ T ∧ y ∈ T then 2 else 0 := by
  split
  · rename_i hm
    have e (z : V) (_ : z ∈ T) :
        3 - (A.nb z ∩ T).card = 3 - (B.nb z ∩ T).card +
          (if z = x then 1 else 0) + (if z = y then 1 else 0) := by
      by_cases hx : z = x
      · subst z
        rw [h.boundary_left hm.2,ite_eq_left rfl,ite_eq_right h.ne,add_zero]
      by_cases hy : z = y
      · subst z
        rw [h.symm.boundary_left hm.1,ite_eq_right hx,ite_eq_left rfl,add_zero]
      rw [h.other hx hy,ite_eq_right hx,ite_eq_right hy,add_zero,add_zero]
    rw [boundary,boundary,sum_congr rfl e,sum_add_distrib,sum_add_distrib,
      sum_ite_eq',sum_ite_eq',ite_eq_left hm.1,ite_eq_left hm.2]
  · rename_i hm
    rw [add_zero]
    refine sum_congr rfl fun z hz => ?_
    have he : A.nb z ∩ T = B.nb z ∩ T := by
      ext w
      rw [mem_inter,mem_inter,h.nb]
      refine ⟨fun e => ⟨.inl e.1,e.2⟩,?_⟩
      rintro ⟨hw | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,ht⟩
      · exact ⟨hw,ht⟩
      · exact (hm ⟨hz,ht⟩).elim
      · exact (hm ⟨ht,hz⟩).elim
    rw [he]

namespace PortCut
variable {S : Finset V} {a b : Fin 4 → V} {s : Table} {f : ℕ → V}

private theorem need_edge (h : G.PortCut S a b) (hc : G.Crown)
    (hs : 6 ≤ S.card) (ht : ∀ T ⊆ G.verts, T.card = 10 → G.cross T ≠ 4)
    (e : (G.restrict (G.verts \ S)).Adds H (b 0) (b 1)) (d : H.Adds J (b 2) (b 3))
    (T : Finset V) (hu : T ⊆ J.verts) (hn : T.card = 6 ∨ T.card = 10)
    (hb : J.boundary T = 2) :
    (b 0 ∈ T ∨ b 2 ∈ T) ∧ (T.card = 10 → b 0 ∈ T ∧ b 2 ∈ T) := by
  rw [d.verts,e.verts,G.restrict_verts h.swap.sub] at hu
  have hv := hu.trans h.swap.sub
  have hi : S ⊆ G.verts \ T := fun x hx => mem_sdiff.mpr
    ⟨h.sub hx,fun hx' => (mem_sdiff.mp (hu hx')).2 hx⟩
  have hl := hc.three T hv (by omega)
    (le_trans (show 4 ≤ S.card by omega) (card_le_card hi))
  have he : G.cross T = 2 + (if b 2 ∈ T ∧ b 3 ∈ T then 2 else 0) +
      (if b 0 ∈ T ∧ b 1 ∈ T then 2 else 0) := by
    rw [← hc.cubic.boundary hv,← G.boundary_restrict hu,e.boundary_cost,
      d.boundary_cost,hb]
  split_ifs at he with h2 h0 h0
  · exact ⟨.inl h0.1,fun _ => ⟨h0.1,h2.1⟩⟩
  · exact ⟨.inr h2.1,fun h10 => (ht T hv h10 he).elim⟩
  · exact ⟨.inl h0.1,fun h10 => (ht T hv h10 he).elim⟩
  · omega

private theorem disjoint_pieces (m : J.Models s f) {U D : Finset ℕ}
    (h : U ⊆ range s.length ∧ D ⊆ range s.length ∧ Disjoint U D) :
    Disjoint (U.image f) (D.image f) := by
  apply disjoint_left.mpr
  intro x hx hd
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,he⟩ := mem_image.mp hd
  exact disjoint_left.mp h.2.2 hi (m.inj (h.2.1 hj) (h.1 hi) he ▸ hj)

theorem no_quad_chain (h : G.PortCut S a b) (hc : G.Crown)
    (hs : 6 ≤ S.card) (ht : ∀ T ⊆ G.verts, T.card = 10 → G.cross T ≠ 4)
    (e : (G.restrict (G.verts \ S)).Adds H (b 0) (b 1)) (d : H.Adds J (b 2) (b 3))
    (m : J.Models s f) (htab : s = chainSixteen ∨ s = chainTwentyTwo) : False := by
  have hw : WellFormed s := by
    rcases htab with rfl | rfl <;> unfold WellFormed <;> decide +kernel
  have use (U : Finset ℕ) (hU : U ⊆ range s.length ∧ (U.card = 6 ∨ U.card = 10) ∧
      (∑ i ∈ U, (3 - (typed s i ∩ U).card)) = 2) :
      (b 0 ∈ U.image f ∨ b 2 ∈ U.image f) ∧
      (U.card = 10 → b 0 ∈ U.image f ∧ b 2 ∈ U.image f) := by
    have hi : Set.InjOn f (↑U : Set ℕ) := m.inj.mono hU.1
    have hu := (image_mono f hU.1).trans m.copy.verts
    have hn := card_image_of_injOn hi
    have r := h.need_edge hc hs ht e d _ hu (by rw [hn]; exact hU.2.1)
      ((House.model_boundary m hw hU.1).trans hU.2.2)
    rwa [hn] at r
  let A : Finset ℕ := {4,5,6,7,8,9}
  have ha := (use A (by
    rcases htab with rfl | rfl <;> unfold A <;> decide +kernel)).1
  rcases htab with rfl | rfl
  · let D : Finset ℕ := {0,1,2,3,10,11,12,13,14,15}
    have hd := (use D (by unfold D; decide +kernel)).2 (by unfold D; decide)
    have had := disjoint_left.mp
      (disjoint_pieces (U := A) (D := D) m (by unfold A D; decide +kernel))
    exact ha.elim (fun h0 => had h0 hd.1) (fun h2 => had h2 hd.2)
  · let B : Finset ℕ := {10,11,12,13,14,15}
    let C : Finset ℕ := {16,17,18,19,20,21}
    have hb := (use B (by unfold B; decide +kernel)).1
    have hc' := (use C (by unfold C; decide +kernel)).1
    have hab := disjoint_left.mp
      (disjoint_pieces (U := A) (D := B) m (by unfold A B; decide +kernel))
    have hac := disjoint_left.mp
      (disjoint_pieces (U := A) (D := C) m (by unfold A C; decide +kernel))
    have hbc := disjoint_left.mp
      (disjoint_pieces (U := B) (D := C) m (by unfold B C; decide +kernel))
    rcases ha with ha | ha
    · exact hbc (hb.resolve_left (hab ha)) (hc'.resolve_left (hac ha))
    · exact hbc (hb.resolve_right (hab ha)) (hc'.resolve_right (hac ha))

end PortCut
end Chroma.Frame
end

/- QuadElite -/
section
/-! Closing the large shore with two edges always supplies a border of
type E₀₁ E₂₃ once ten-vertex four-edge cuts have been excluded. -/
namespace Chroma.Frame.PortCut
open Finset
variable {V : Type} [DecidableEq V] {G H J : Frame V} {S : Finset V}
    {a b : Fin 4 → V}

theorem no_quad_exception (h : G.PortCut S a b) (hc : G.Crown)
    (hs : 6 ≤ S.card) (hy : 8 ≤ (G.verts \ S).card)
    (hn : ∀ i j, b j ∉ G.nb (b i)) (ht : ∀ T ⊆ G.verts, T.card = 10 → G.cross T ≠ 4)
    (e : (G.restrict (G.verts \ S)).Adds H (b 0) (b 1)) (d : H.Adds J (b 2) (b 3))
    (he : J.Exceptional) : False := by
  obtain ⟨s,hm,f,m⟩ := he
  have hlen := Has.verts_card (show J.Has s from ⟨f,m⟩)
  rw [d.verts,e.verts,G.restrict_verts h.swap.sub] at hlen
  have h8 : 8 ≤ s.length := hlen ▸ hy
  have h10 : s.length ≠ 10 := fun h10 => ht _ h.swap.sub (hlen.trans h10) h.swap.count
  have cases : s = petersenSeven ∨ s = chainSixteen ∨ s = chainTwentyTwo := by
    simp only [badEight,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | hm
    · exact ((by decide : ¬ 8 ≤ kFour.length) h8).elim
    · exact ((by decide : ¬ 8 ≤ capSeven.length) h8).elim
    · exact (h10 rfl).elim
    · exact (h10 rfl).elim
    · exact .inl rfl
    · exact (h10 rfl).elim
    · exact .inr hm
  rcases cases with rfl | hc'
  · have cov := QuadPet.covered e d
      (fun i j ha => hn i j (G.restrict_sub _ _ ha)) h.injB ⟨f,m⟩
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp (h.right 0)
    obtain ⟨c,hv⟩ := hc.least.smaller (show S ⊂ G.verts from ⟨h.sub,fun t => hx' (t hx)⟩)
    obtain ⟨p,hp⟩ := exists_realizes (a := a) hv.1 (by
      intro x hu hw
      have hd := h.full_else hc.cubic x hu hw
      rw [Local,ite_eq_left hd]
      exact hv.2 x hu hd) h.port_card
    exact hc.least.bad (h.fill_of_covers (p := p) ⟨c,hp⟩ trivial cov).paint
  exact h.no_quad_chain hc hs ht e d m hc'

theorem quad_end68 (h : G.PortCut S a b) (hc : G.Crown)
    (hs : 6 ≤ S.card) (hy : 8 ≤ (G.verts \ S).card)
    (hn : ∀ i j, b j ∉ G.nb (b i)) (ht : ∀ T ⊆ G.verts, T.card = 10 → G.cross T ≠ 4) :
    ∃ p, (G.restrict (G.verts \ S)).Offers b p ∧ p.end68 := by
  have hl := hc.linked_four_compl h.sub (by omega) hy h.count
  refine (h.quad_edges hc hl hn).resolve_right ?_
  rintro ⟨H,J,e,d,he⟩
  exact h.no_quad_exception hc hs hy hn ht e d he

end Chroma.Frame.PortCut
end

/- OSScene -/
section
namespace Chroma.OS
open Finset

/-- An assignment of the available ends to the removed region. -/
structure Scene where
  b : ℕ
  s : Table
  w : List ℕ

namespace Scene

def n (a : Scene) := a.s.length + (disk a.b).length

def allowed (a : Scene) : Prop :=
  8 ≤ a.n ∧ ∀ i < a.b, 2*i+1 < a.b → a.w.getD (2*i) 0 ≠ a.w.getD (2*i+1) 0

instance (a : Scene) : Decidable a.allowed := by unfold allowed; infer_instance

def row (a : Scene) (k : ℕ) : Finset ℕ :=
  let r := a.s.length
  if k < r then
    typed a.s k ∪ ((range a.b).filter (fun i => a.w.getD i 0 = k)).image (fun i => r+i/2)
  else
    (typed (disk a.b) (k-r)).image (r+·) ∪
      ((range a.b).filter (fun i => r+i/2 = k)).image (fun i => a.w.getD i 0)

def moves (a : Scene) := (range (disk a.b).length).image (a.s.length+·)

def Cut (a : Scene) (z : ℕ) : Prop :=
  let T := (range a.n).filter (fun i => z.testBit i)
  0 < T.card ∧ T.card < a.n ∧ (∑ i ∈ T, (3 - (a.row i ∩ T).card)) < 3

instance (a : Scene) (z : ℕ) : Decidable (a.Cut z) := by unfold Cut; infer_instance

def IsCopy (a : Scene) (g : Core) (m : Source) (p : ℕ → ℕ) : Prop :=
  a.n = g.table.length ∧ perm a.n p ∧ m.vertices.image p = a.moves ∧
  ∀ i < a.n, (typed g.table i).image p ⊆ a.row (p i)

instance (a : Scene) (g : Core) (m : Source) (p : ℕ → ℕ) : Decidable (a.IsCopy g m p) := by
  unfold IsCopy
  infer_instance

def handled (a : Scene) : Prop :=
  (∃ z, a.Cut z) ∨ ∃ g ∈ ringCores, ∃ m ∈ g.sources, ∃ p, a.IsCopy g m p

def jobs (b : ℕ) : List Scene :=
  (tiles b).flatMap fun t =>
    ((pairs b (slots t.table)).map (fun w => Scene.mk b t.table w)).filter fun a => a.allowed

def ticket (a : Scene) (x : ℕ) : Bool :=
  if x % 128 = 0 then decide (a.Cut (x/128)) else
  match ringCores[x % 128 - 1]? with
  | none => false
  | some g =>
    match g.sources[x / 128 % 4]? with
    | none => false
    | some m => decide (a.IsCopy g m (at4 (x / 512)))

def audit : List Scene → List ℕ → Bool
  | [], _ => true
  | _::_, [] => false
  | h::t,x::xs => h.ticket x && audit t xs

theorem audit_sound {a : Scene} {ms : List Scene} {xs : List ℕ}
    (h : audit ms xs = true) (ha : a ∈ ms) : a.handled := by
  induction ms generalizing xs with
  | nil => contradiction
  | cons y ys ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [audit,Bool.and_eq_true] at h
      rcases List.mem_cons.mp ha with rfl|e
      · have hh := h.1
        unfold ticket at hh
        split at hh
        · exact .inl ⟨_,of_decide_eq_true hh⟩
        · split at hh
          next => contradiction
          next he =>
            split at hh
            next => contradiction
            next hm => exact .inr ⟨_,List.mem_of_getElem? he,_,List.mem_of_getElem? hm,
              _,of_decide_eq_true hh⟩
      · exact ih h.2 e

theorem valid : ∀ g ∈ ringCores, WellFormed g.table ∧ ∀ i < g.table.length,
    (typed g.table i).card = 3 := by
  unfold WellFormed
  decide +kernel

end Scene
end Chroma.OS
end

/- OSSceneStar -/
section
namespace Chroma.OS.Scene

theorem accepted6 : ∃ xs, audit (jobs 6) xs = true := by
  exact ⟨[
    121260124323974,115469845662981,44464426060813,40547832729861,79624133545099,
    3070451282181,81982544555533,71092161139214,183089356746379,152587322273541,
    145560983178379,176921566925061,123716300882054,110951943245061,180801724615693,
    14166184888709,185827905899655,44464272752778,16227769190789,11203504450571,
    78076275986055,185827872345735,4605998607371,16229381506949,42401178501258,
    78076309539975,14167797204869,33664,33664,33664,
    10151956596083741,50886456624824854,55748006343570475,18598267481705501,58180973044695583,
    59864656228918294,50886456593359894,47520134071583263,18598269094021661,55747998259049515,
    59864656260383254,10151958208399901,48575278576837653,66789504734733329,66589402208412693,
    28429193447795729,19964144872653356,28429193451973649,48573079549535253,66591608842240548,
    48573087602598947,66789496140751889,66591608211121187,48577484579546147,66587203181110293,
    66587211234173987,48577485210665508,93720898783437463,66625222245361176,93650804917166743,
    93720898280120983,57124651826176542,84701193663939109,66623023224202776,57122461392855582,
    58177992555520542,93650804413850263,84635222966272549,58180182988841502,33664,
    33664,33664,9095655862889488,68900583276544657,9095655867067408,
    18069861178862608,65667951646229020,66589402306970144,68900582741640337,65667951614764060,
    47653827983189020,18069861183040528,48575278675395104,47653828014653980,131968,
    131968,131968,164016999980675118,22456381708182382647,164016999984853038,
    299127179235110958,25774455749983250484,25774721898169935934,22311703708128929847,23324534936089045044,
    23324535193787082804,299127179239288878,23324801084275730494,25774456007681288244,73025199075847,
    73025199075847,215928021250575,215928021250575,73025199198727,251112393331215,
    247126819407491,73025199198727,251112393331215,247126819407491,7166740984328,
    7166740984328,6909042946568,6909042946568,7166741107208,6909043069448,
    156157665661449,7166741107208,6909043069448,156157665661449,159744,
    72452467229256350,72452467229379230,159744,36879842459446299,36879842459438619,
    81459529045043870,36915026829437979,66624913061210131,81459529045166750,36915026829430299,
    58180663759890451,159744,13138370077397030,12577619147231270,159744,
    13138370010550310,12577619080384550,13138369540526630,13138369473679910,36352372153085994,
    12577618610360870,12577618543514150,36352372151119914,131968,131968,
    131968,638976,21975730601251308090,19814002780113470010,638976,
    29019771639248986162,28875658650196385842,21975695416881185850,29019771638745546802,4762374581195950652,
    19813967595743347770,28875658649692946482,2600118994476780092,131968,131968,
    131968,638976,17513247060877640248,17378139072056525368,638976,
    17513242680010998328,17378134691189883448,17513246923440653368,17513242542574011448,14191699446227935295,
    17378138934619538488,17378134553752896568,14191171680646602815,159744,58180972944041495,
    66625222245361175,159744,4823988766551714,4823988768648354,58178773922883095,
    5351754347884194,66625001729705619,66623023224202775,5351754349980834,58180752428385939,
    68876528674678290,68876528674678290,48570948527350313,48570948527350313,68874329653519890,
    48571085429432873,85299428264658586,68874329653519890,48571085429432873,85299428264658586,
    638976,21840407442521073199,19543571632562120239,638976,2756635456580030011,
    2756635456579907131,21840405243499914799,2756635585429048891,20857360028462008886,19543569433540961839,
    2756635585428926011,20848915779160689206,131968,131968,131968,
    638976,29028772774009905200,28884657723373002800,638976,25732198386486659125,
    25741170401369311285,29028772773506465840,23282242388253919285,25741241766613010481,28884657722869563440,
    23291214403136571445,23291320952718805041,525184,525184,525184,
    2555904,4996561002979985195585,4996560440167470727745,2555904,4373280260035071590467,
    4373271815785770270787,4996561002979450291265,4373280262234061414467,6884931661483513129026,4996560440166935823425,
    4373271817984760094787,6331529339272226580546,132864,132864,132864,
    638976,21975730051012109373,19814002229874271293,638976,21975730042455729213,
    19814002221317891133,14598833888860316733,12437106067722478653,538624,14598833880303936573,
    12437106059166098493,538624,286013288010250,286013288010250,286013288010250,
    286013288010250,283951200391690,283951200391690,283951200391690,283951200391690,
    159744,40887952912591905,31843379389443105,159744,40887952912591905,
    31843379389443105,41450902865882145,41450902865882145,32371144970775585,32371144970775585,
    638976,19813474711416645689,21975202532554483769,638976,19813474711416522809,
    21975202532554360889,19812911761496778809,19812911761496655929,538624,21974639582634616889,
    21974639582634494009,538624,531456,531456,531456,
    2555904,6885084621129621603908,6331682298918335055428,2555904,6885084618931135219268,
    6331682296719848670788,4996599168161123305028,4443196845949836756548,2154496,4996599165962636920388,
    4443196843751350371908,2154496],by decide +kernel⟩

end Chroma.OS.Scene
end

/- OSSceneSmall -/
section
namespace Chroma.OS.Scene

theorem accepted4 : ∃ xs, audit (jobs 4) xs = true := by
  exact ⟨[
    9088,723412599297,594563580417],by decide +kernel⟩

theorem accepted5 : ∃ xs, audit (jobs 5) xs = true := by
  exact ⟨[
    115191571476486,77157109010053,141589283351180,73420636162700,147387342589573,
    110810201518086,148159807549446,141202054909573,110673001589900,148022574075020,
    35513112399493,40409312194566,77799183544326,39635746229893,115191877470860,
    40133966369284,143213212938243,44257134973444,40133966369284,143213212938243,
    44257134973444,43999468400645,43999436935685,157438143890186,157309263414026,
    39618570293765,39618601758725,10154330905692692,55873539914806298,10154330909870612,
    18598580207012372,55873539411489818,18598580211190292,17280,30540740172936226,
    30540732086441506,17280,18067643061023272,18067625885348392,17280,
    29485200923776546,29485209010271266,77140845588482,77140845588482,77140845588482,
    77140845588482,154361916295692,154361916295692,42059152028162,42059686932482,
    42059152028162,42059686932482,47104,19748124888609817,19747987986527257,
    47104,19748124888609817,19747987986527257,57017238488904231,48572989187584551,
    87620977353319060,87093203215606420,87623038937621140,87095264799908500,47104,
    10154330913672345,10154330913802905,47104,18598580214992025,18598580215122585,
    17280,12110575863025197,12673525782892077,17280,48575810724168345,
    48575665234117785,17280,57020060025488025,57019914535437465,188416,
    24263926911888008243,24119811861251105843,188416,24263926911888015923,24119811861251113523,
    66432,3784902812880975936,3784902684031957056,66432,20948500652869087283,
    23399021654081073203,66432,20948500652869094963,23399021654081080883],by decide +kernel⟩

end Chroma.OS.Scene
end

/- OSLift -/
section
namespace Chroma.OS.Scene
open Finset

variable {V : Type} [DecidableEq V] {H : Frame V} {D : Finset V}
  {a : Scene} {F : ℕ → V}

theorem complete (a : Scene) (hl : 4 ≤ a.b) (hu : a.b ≤ 6) (ha : a ∈ jobs a.b) :
    a.handled := by
  have hz : ∃ xs, audit (jobs a.b) xs = true := by
    rcases (show a.b = 4 ∨ a.b = 5 ∨ a.b = 6 by omega) with h|h|h <;> rw [h]
    · exact accepted4
    · exact accepted5
    · exact accepted6
  obtain ⟨_,he⟩ := hz
  exact audit_sound he ha

variable (h : Listing H a.n F) (he : ∀ i < a.n, (a.row i).image F ⊆ H.nb (F i))
include h he

private theorem not_cut (hp : H.P3) (z : ℕ) : ¬ a.Cut z := by
  let T := (range a.n).filter (fun i => z.testBit i)
  have hT : T ⊆ range a.n := filter_subset _ _
  have hi : Set.InjOn F (↑T : Set ℕ) := h.inj.mono hT
  rintro ⟨ht,hu,hz⟩
  have hss : T.image F ⊂ H.verts := by
    rw [h.verts]
    exact Finset.ssubset_iff_subset_ne.mpr ⟨image_mono _ hT,fun eq => by
      have := congrArg Finset.card eq
      rw [card_image_of_injOn hi,card_image_of_injOn h.inj,card_range] at this
      exact Nat.ne_of_lt hu this⟩
  have hb := hp _ hss ((card_pos.mp ht).image F)
  rw [Frame.boundary,sum_image hi] at hb
  refine Nat.not_lt_of_ge (hb.trans (sum_le_sum ?_)) hz
  intro i h'
  apply Nat.sub_le_sub_left
  rw [← card_image_of_injOn (hi.mono (coe_subset.mpr inter_subset_right))]
  refine card_le_card fun y hy => ?_
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  obtain ⟨h1,h2⟩ := mem_inter.mp hj
  exact mem_inter.mpr ⟨he _ (mem_range.mp (hT h')) (mem_image_of_mem F h1),
    mem_image_of_mem F h2⟩

theorem realize (hp : H.P3) (hd : D = a.moves.image F) (hh : a.handled) :
    ∃ g ∈ ringCores, ∃ f, H.Models g.table f ∧ ∃ m ∈ g.sources, D = m.vertices.image f := by
  rcases hh with ⟨z,hz⟩ | ⟨g,hg,m,hm,p,hn,hp',hm',hs⟩
  · exact (not_cut h he hp _ hz).elim
  have ha : Listing H g.table.length (F ∘ p) := hn ▸ h.reindex hp'
  refine ⟨g,hg,F ∘ p,⟨ha.verts,ha.inj,fun i hi => ?_⟩,m,hm,?_⟩
  · obtain ⟨hw,hc⟩ := valid g hg
    have hi' := hn.symm ▸ hi
    symm
    apply eq_of_subset_of_card_le
    · rw [← image_image]
      exact (image_mono _ (hs i hi')).trans (he _ (hp' i hi').1)
    · rw [card_image_of_injOn (ha.inj.mono (coe_subset.mpr (hw i hi))),hc _ hi]
      exact H.bound _
  · rw [hd,← hm',image_image]

end Chroma.OS.Scene
end

/- TrimThree -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}
    {x y : V} {a b : Fin 3 → V}

theorem Linked.triple_odd (hl : G.Linked 3) (hc : G.Cubic)
    (hs : S ⊆ G.verts) (he : G.cross S = 3) (hn : 3 ≤ S.card) : Odd S.card := by
  have hp := hl.p3_of_three.restrict hs
  have h3 := (G.holes_restrict hs).trans ((hc.boundary hs).trans he)
  have hb := hp.linked_two h3.le
  rw [← G.restrict_verts hs] at hn ⊢
  obtain ⟨j,hj⟩ := hb.even_joints
  rw [hb.card_eq_holes_add_joints hn,h3,hj]
  exact ⟨j+1,by omega⟩

theorem Room.pair_cross (he : y ∈ G.nb x) (hx : (G.nb x).card = 2)
    (hy : (G.nb y).card = 2) : G.cross {x,y} = 2 := by
  have one (u v : V) (hv : v ∈ G.nb u) (hd : (G.nb u).card = 2) :
      (G.nb u \ {u,v}).card = 1 := by
    have h : G.nb u \ {u,v} = (G.nb u).erase v := by
      ext w
      rw [mem_sdiff,mem_insert,mem_singleton,mem_erase]
      exact ⟨fun h => ⟨fun e => h.2 (.inr e),h.1⟩,
        fun h => ⟨h.2,fun e => (G.ne h.2).symm (e.resolve_right h.1)⟩⟩
    rw [h,card_erase_of_mem hv,hd]
  rw [cross,sum_pair (G.ne he),one x y he hx,pair_comm x y,one y x (G.symm he) hy]

theorem PortCut.trim (p : G.PortCut S a b) (hc : G.Cubic) {i j : Fin 3}
    (e : a j ∈ G.nb (a i)) : G.cross (S \ {a i,a j}) = 3 := by
  have hsub : ({a i,a j}: Finset V) ⊆ S :=
    insert_subset (p.left i) (singleton_subset_iff.mpr (p.left j))
  have h := G.cross_partition p.sub hsub
  have ha := G.restrict_mem.mpr ⟨p.left i,e,p.left j⟩
  rw [hc.cross_pair e,Room.pair_cross ha (p.port_card i) (p.port_card j),p.count] at h
  omega

private theorem back_at_port (hs : x ∈ S) (ht : y ∈ S)
    (h : y ∈ G.nb x) (hd : ((G.restrict S).nb x).card = 2) :
    ∃ u ∈ S \ {x,y}, (G.restrict S).nb x = {y,u} := by
  let R := G.restrict S
  have hm := G.restrict_mem.mpr ⟨hs,h,ht⟩
  have hu : ((R.nb x).erase y).card = 1 := by
    exact (card_erase_of_mem hm).trans (by rw [hd])
  obtain ⟨u,he⟩ := card_eq_one.mp hu
  obtain ⟨hne,hu⟩ := mem_erase.mp (show u ∈ (R.nb x).erase y by rw [he]; simp)
  have hv := (G.restrict_mem.mp hu).2.2
  have hw : u ∉ ({x,y} : Finset V) := by simp [(R.ne hu).symm,hne]
  refine ⟨u,mem_sdiff.mpr ⟨hv,hw⟩,?_⟩
  exact (insert_erase hm).symm.trans (by rw [show (R.nb x).erase y = _ from he])

theorem PortCut.rear (p : G.PortCut S a b) (hc : G.Cubic) (hl : G.Linked 3)
    {i j : Fin 3} (e : a j ∈ G.nb (a i)) (ht : (S \ {a i,a j}).card = 3) :
    ∃ r s, r ∈ S \ {a i,a j} ∧ s ∈ S \ {a i,a j} ∧ r ≠ s ∧
      (G.restrict S).nb (a i) = {a j,r} ∧ (G.restrict S).nb (a j) = {a i,s} := by
  obtain ⟨r,hr,er⟩ := back_at_port (p.left i) (p.left j) e (p.port_card i)
  obtain ⟨s,hs,es⟩ := back_at_port (p.left j) (p.left i) (G.symm e) (p.port_card j)
  rw [pair_comm] at hs
  refine ⟨r,s,hr,hs,?_,er,es⟩
  rintro rfl
  have hm := hl.three_port_limit hc (sdiff_subset.trans p.sub) (by omega) (p.trim hc e) _ hr
  have hi : a i ∈ G.nb r \ (S \ {a i,a j}) := by
    have h := (G.restrict_mem.mp (show r ∈ (G.restrict S).nb (a i) by rw [er]; simp)).2.1
    exact mem_sdiff.mpr ⟨G.symm h,fun hn => (mem_sdiff.mp hn).2 (by simp)⟩
  have hj : a j ∈ G.nb r \ (S \ {a i,a j}) := by
    have h := (G.restrict_mem.mp (show r ∈ (G.restrict S).nb (a j) by rw [es]; simp)).2.1
    exact mem_sdiff.mpr ⟨G.symm h,fun hn => (mem_sdiff.mp hn).2 (by simp)⟩
  exact G.ne e (card_le_one_iff.mp hm hi hj)

end Chroma.Frame
end

/- TrimHome -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {S U : Finset V}
    {x y r s z : V} {a b : Fin 3 → V}

private theorem triple_complete (hl : (G.restrict U).Linked 2) (hs : U ⊆ G.verts)
    (h3 : U.card = 3) (hx : x ∈ U) (hy : y ∈ U) (hn : x ≠ y) : y ∈ G.nb x := by
  have hv := G.restrict_verts hs
  have ht : (G.restrict U).nb x = U.erase x := by
    refine eq_of_subset_of_card_le ?_ ?_
    · exact fun _ h => mem_erase.mpr ⟨((G.restrict U).ne h).symm,(G.restrict_mem.mp h).2.2⟩
    rw [card_erase_of_mem hx,h3]
    exact hl.degree (by rw [hv,h3];decide) (by rw [hv]; exact hx)
  exact G.restrict_sub U _ (ht.symm ▸ mem_erase.mpr ⟨hn.symm,hy⟩)

private theorem build_home (hg : G.verts = {x,y,r,s,z}) (h5 : G.verts.card = 5)
    (hx : G.nb x = {y,r}) (hy : G.nb y = {x,s})
    (hrs : s ∈ G.nb r) (hrz : z ∈ G.nb r) (hsz : z ∈ G.nb s)
    (hne : [x,y,r,s,z].Nodup) : G.Has House.home := by
  have hn : (x ≠ y ∧ x ≠ r ∧ x ≠ s ∧ x ≠ z) ∧
      (y ≠ r ∧ y ≠ s ∧ y ≠ z) ∧ (r ≠ s ∧ r ≠ z) ∧ s ≠ z := by
    simpa only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
      List.nodup_nil,not_or,and_true] using hne
  obtain ⟨⟨_,hxr,hxs,hxz⟩,⟨hyr,hys,hyz⟩,⟨hrs',hrz'⟩,hsz'⟩ := hn
  have eqr : G.nb r = {s,z,x} := by
    symm
    have he : x ∈ G.nb r := G.symm (by rw [hx];simp)
    refine eq_of_subset_of_card_le (insert_subset hrs (insert_subset hrz
      (singleton_subset_iff.mpr he))) ?_
    rw [card_insert_of_notMem (by simp [hsz',hxs.symm]),card_pair hxz.symm]
    exact G.bound _
  have eqs : G.nb s = {r,z,y} := by
    symm
    have he : y ∈ G.nb s := G.symm (by rw [hy];simp)
    refine eq_of_subset_of_card_le (insert_subset (G.symm hrs) (insert_subset hsz
      (singleton_subset_iff.mpr he))) ?_
    rw [card_insert_of_notMem (by simp [hrz',hyr.symm]),card_pair hyz.symm]
    exact G.bound _
  have eqz : G.nb z = {s,r} := by
    have h1 : z ∉ G.nb x := by rw [hx];simp [hyz.symm,hrz'.symm]
    have h2 : z ∉ G.nb y := by rw [hy];simp [hxz.symm,hsz'.symm]
    apply Subset.antisymm _ (insert_subset (G.symm hsz) (singleton_subset_iff.mpr (G.symm hrz)))
    intro w hw
    have hh := G.sub hw
    rw [hg] at hh
    simp only [mem_insert,mem_singleton] at hh ⊢
    rcases hh with rfl|rfl|rfl|rfl|rfl
    · exact (h1 (G.symm hw)).elim
    · exact (h2 (G.symm hw)).elim
    · exact .inr rfl
    · exact .inl rfl
    · exact (G.loop _ hw).elim
  let f := fun i : ℕ => ([s,r,z,x,y][i]?).getD x
  have e : G.verts = (range House.home.length).image f := by
    rw [hg,show range House.home.length = {0,1,2,3,4} by decide]
    simp only [image_insert,image_singleton]
    change _ = {s,r,z,x,y}
    ext w
    simp only [mem_insert,mem_singleton]
    tauto
  refine ⟨f,e,card_image_iff.mp ?_,?_⟩
  · rw [← e,h5,card_range]; rfl
  intro i hi
  change i < 5 at hi
  interval_cases i
  · rw [show typed House.home 0 = {1,2,4} by decide,image_insert,image_insert,image_singleton]
    exact eqs
  · rw [show typed House.home 1 = {0,2,3} by decide,image_insert,image_insert,image_singleton]
    exact eqr
  · rw [show typed House.home 2 = {0,1} by decide,image_insert,image_singleton]
    exact eqz
  · rw [show typed House.home 3 = {1,4} by decide,image_insert,image_singleton]
    exact hx.trans (pair_comm _ _)
  · rw [show typed House.home 4 = {0,3} by decide,image_insert,image_singleton]
    exact hy.trans (pair_comm _ _)

theorem PortCut.home_of_trim (p : G.PortCut S a b) (hc : G.Cubic) (hl : G.Linked 3)
    {i j : Fin 3} (e : a j ∈ G.nb (a i)) (ht : (S \ {a i,a j}).card = 3) :
    (G.restrict S).Has House.home := by
  obtain ⟨r,s,hr,hs,hrs,hx,hy⟩ := p.rear hc hl e ht
  let T := S \ {a i,a j}
  have ss : T ⊆ S := sdiff_subset
  have sr := ss.trans p.sub
  have he := p.trim hc e
  have hb : (G.restrict T).Linked 2 := by
    apply (hl.p3_of_three.restrict sr).linked_two
    rw [G.holes_restrict sr,hc.boundary sr]
    exact he.le
  have hu : ¬ T ⊆ {r,s} := by
    intro h
    have := card_le_card h
    rw [card_pair hrs] at this
    exact (show ¬ 3 ≤ 2 by decide) (ht ▸ this)
  obtain ⟨z,hz,hn⟩ := not_subset.mp hu
  rw [mem_insert,mem_singleton,not_or] at hn
  have eq : T = {r,s,z} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset hr (insert_subset hs (singleton_subset_iff.mpr hz))) ?_
    rw [card_insert_of_notMem (by simp [hrs,Ne.symm hn.1]),card_pair (Ne.symm hn.2)]
    exact ht.le
  have hsub : ({a i,a j} : Finset V) ⊆ S :=
    insert_subset (p.left i) (singleton_subset_iff.mpr (p.left j))
  have hx5 : S.card = 5 := by
    have := card_sdiff_add_card_eq_card hsub
    rw [card_pair (G.ne e),ht] at this
    omega
  have union : S = {a i,a j,r,s,z} := by
    conv => rhs; rw [← eq]
    ext w
    simp only [mem_insert,T,mem_sdiff,mem_singleton]
    have hi := p.left i
    have hj := p.left j
    grind
  have hnd : [a i,a j,r,s,z].Nodup := by
    have free {u} (hu : u ∈ T) : a i ≠ u ∧ a j ≠ u :=
      ⟨fun e => (mem_sdiff.mp hu).2 (mem_insert.mpr (.inl e.symm)),
       fun e => (mem_sdiff.mp hu).2 (mem_insert_of_mem (mem_singleton.mpr e.symm))⟩
    simp [G.ne e,(free hr).1,(free hr).2,(free hs).1,(free hs).2,
      (free hz).1,(free hz).2,hrs,Ne.symm hn.1,Ne.symm hn.2]
  have step {u w : V} (hu : u ∈ T) (hw : w ∈ T) (ne : u ≠ w) :
      w ∈ (G.restrict S).nb u :=
    G.restrict_mem.mpr ⟨ss hu,triple_complete hb sr ht hu hw ne,ss hw⟩
  exact build_home ((G.restrict_verts p.sub).trans union) (by rw [G.restrict_verts p.sub,hx5]) hx hy (step hr hs hrs) (step hr hz (Ne.symm hn.1)) (step hs hz (Ne.symm hn.2)) hnd
end Chroma.Frame
end

/- QuadChart -/
section
/-! A chart certificate stores a joint or a point along an arm in each
seven-bit field. Neighbour sets are compared up to order. Coverage and
injectivity follow from connectedness and the count of four holes. -/
namespace Chroma.Board.QuadChart
open Finset ArmTable
open QuadSheet (digit table)

def pos (c i : ℕ) : Pos := ((c >>> (7*i + 2)) % 32, (c >>> (7*i)) % 4)

private def pair (a b x y : Pos) : Bool :=
  (a == x && b == y) || (a == y && b == x)

private def triple (a b d x y z : Pos) : Bool :=
  (a == x && pair b d y z) || (a == y && pair b d x z) || (a == z && pair b d x y)

private theorem pair_ok {a b x y : Pos} (h : pair a b x y = true) :
    ({a,b} : Finset Pos) = {x,y} := by
  simp only [pair,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact pair_comm _ _

private theorem triple_ok {a b d x y z : Pos} (h : triple a b d x y z = true) :
    ({a,b,d} : Finset Pos) = {x,y,z} := by
  simp only [triple,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with (⟨rfl,h⟩|⟨rfl,h⟩)|⟨rfl,h⟩ <;> rw [pair_ok h]
  · exact insert_comm _ _ _
  · rw [insert_comm a x, pair_comm a y]

def checkRow (P : Board) (t c i : ℕ) : Bool :=
  let u := pos c i
  let k := u.1
  let x := pos c (digit t (3*i))
  let y := pos c (digit t (3*i+1))
  let d := digit t (3*i+2)
  bif d == 15 then
    u.2 != 0 && decide (k < 3*P.size) && decide (u.2 ≤ P.span k) &&
      pair (walk P k (u.2-1)) (walk P k (u.2+1)) x y
  else u.2 == 0 && decide (k < P.size) &&
    triple (first P (3*k)) (first P (3*k+1)) (first P (3*k+2)) x y (pos c d)

def check (P : Board) (n t c : ℕ) : Bool :=
  4 + P.size == n && everyIndex (checkRow P t c) n

private theorem row_ok {P : Board} {n t c i : ℕ} (hi : i < n)
    (h : checkRow P t c i = true) :
    active P (pos c i) ∧ row P (pos c i) = (typed (table n t) i).image (pos c) := by
  rw [QuadSheet.at_row hi]
  unfold checkRow at h
  unfold QuadSheet.row
  dsimp only at h ⊢
  cases e : digit t (3*i+2) == 15 <;> rw [e] at h
  · simp only [Bool.cond_false,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    simp only [active,row,h.1.1,ite_true,Bool.cond_false,List.toFinset_cons,List.toFinset_nil,
      insert_empty_eq,image_insert,image_singleton]
    exact ⟨h.1.2,triple_ok h.2⟩
  · simp only [Bool.cond_true,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at h
    simp only [active,row,h.1.1.1,ite_false,Bool.cond_true,List.toFinset_cons,List.toFinset_nil,
      insert_empty_eq,image_insert,image_singleton]
    exact ⟨⟨h.1.1.2,h.1.2⟩,pair_ok h.2⟩

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes} {P : Board}

private theorem size (hs : G.FourSide) : G.verts.card = 4 + G.joints.card := by
  calc
    G.verts.card = ∑ _ ∈ G.verts, (1 : ℕ) := by simp
    _ = ∑ x ∈ G.verts, ((3 - (G.nb x).card) + if (G.nb x).card = 3 then 1 else 0) := by
      refine sum_congr rfl fun x hx => ?_
      have := hs.degree x hx
      have := G.bound x
      split <;> omega
    _ = _ := by rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one,← hs.holes]; rfl

theorem has {n t c : ℕ} (hs : G.FourSide) (ho : P.Occurs R)
    (hw : WellFormed (table n t)) (hc : check P n t c = true) : G.Has (table n t) := by
  obtain ⟨v,p,ch⟩ := ho
  rw [check,Bool.and_eq_true,beq_iff_eq,everyIndex_iff] at hc
  have he : G.verts.card = n := by rw [size hs,← ch.size_eq,hc.1]
  let f := readAt R v p ∘ pos c
  have hnb (i : ℕ) (hi : i < n) :
      G.nb (f i) = (typed (table n t) i).image f := by
    obtain ⟨ha,hb⟩ := row_ok hi (hc.2 i hi)
    change G.nb (readAt R v p (pos c i)) = _
    rw [(read_ok ch ha).2,hb,image_image]
  let S := (range n).image f
  rw [WellFormed,QuadSheet.length] at hw
  have hS : S ⊆ G.verts := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact (read_ok ch (row_ok (mem_range.mp hi) (hc.2 i (mem_range.mp hi))).1).1
  have hz : G.cross S = 0 := by
    apply sum_eq_zero
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have hu := mem_range.mp hi
    rw [hnb _ hu,sdiff_eq_empty_iff_subset.mpr (image_mono f (hw i hu)),card_empty]
  have hv : G.verts = (range n).image f := by
    apply Subset.antisymm _ hS
    by_contra hn
    have hn' : 0 < n := by omega
    have := hs.linked S ⟨hS,hn⟩ ⟨f 0,mem_image_of_mem f (mem_range.mpr hn')⟩
    omega
  refine ⟨f,?_,?_,?_⟩ <;> rw [QuadSheet.length]
  · exact hv
  · exact card_image_iff.mp (by rw [← hv,he,card_range])
  · exact hnb

end Chroma.Board.QuadChart
end

/- QuadTrace -/
section
/-! Zip normalized charts with the corresponding table rows. The six-point
block has one extra row, the shore with a bridge, handled separately. -/
namespace Chroma.Board.QuadChart
open QuadSheet

def scan (n : ℕ) : List (ℕ × ℕ) → List ℕ → ℕ → Bool
  | [], _, _ => true
  | _::_, [], _ => false
  | z::zs, x::xs, c =>
    check (quadBoard z) n (number n x) c && scan n zs xs (c >>> (7*n))

def Seen (n : ℕ) (z : ℕ × ℕ) (ts : List ℕ) : Prop :=
  ∃ t ∈ ts, ∃ c, check (quadBoard z) n t c = true

def Good (n : ℕ) (zs : List (ℕ × ℕ)) (xs : List ℕ) : Prop :=
  ∀ z ∈ zs, Seen n z (xs.map (number n))

def Runs (n : ℕ) (Z : List (List (ℕ × ℕ))) (X : List (List ℕ)) : Prop :=
  ∀ z ∈ Z.flatten, Seen n z (X.flatMap fun xs => xs.map (number n))

def Covers (Z : List (List (ℕ × ℕ))) : Prop :=
  ∀ z ∈ Z.flatten, ∃ n ∈ [6,8,10,12], Seen n z (sheets n)

variable {n : ℕ} {zs : List (ℕ × ℕ)} {xs : List ℕ}
    {Z Y : List (List (ℕ × ℕ))} {X : List (List ℕ)}

theorem scanned (c : ℕ) (h : scan n zs xs c = true) : Good n zs xs := by
  induction zs generalizing xs c with
  | nil => exact fun _ hz => (List.not_mem_nil hz).elim
  | cons z zs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [scan,Bool.and_eq_true] at h
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact ⟨_,List.mem_cons_self ..,c,h.1⟩
      obtain ⟨t,ht,hh⟩ := ih _ h.2 y hy
      exact ⟨t,List.mem_cons_of_mem _ ht,hh⟩

theorem done (n : ℕ) : Runs n [] [] := fun _ hz => (List.not_mem_nil hz).elim

theorem more (h : Good n zs xs) (k : Runs n Z X) : Runs n (zs::Z) (xs::X) := by
  intro z hz
  rw [List.flatten_cons,List.mem_append] at hz
  rw [List.flatMap_cons]
  rcases hz with hz|hz
  · obtain ⟨t,ht,hh⟩ := h z hz
    exact ⟨t,List.mem_append_left _ ht,hh⟩
  obtain ⟨t,ht,hh⟩ := k z hz
  exact ⟨t,List.mem_append_right _ ht,hh⟩

theorem cover (n : ℕ) (hn : n ∈ [6,8,10,12]) (h : Runs n Z (blocks n)) :
    Covers Z := fun z hz => ⟨n,hn,h z hz⟩

theorem join (h : Covers Z) (k : Covers Y) : Covers (Z ++ Y) := by
  intro z hz
  rw [List.flatten_append,List.mem_append] at hz
  exact hz.elim (h z) (k z)

end Chroma.Board.QuadChart
end

/- QuadLabels -/
section
namespace Chroma.Board.QuadChart
open QuadSheet

theorem g0 : Good 6 qm0 b6x0 :=
  scanned 0x4820800281061000502082840018101 (by decide +kernel)

theorem g1 : Good 8 qm1 b8x0 :=
  scanned 0xa78608080009d043040400444811430208007408904304040044281043040400742810a3040400444810a30404007448114484041800889081508c1000e81225420c10004852a7460808004811820004120491118104003a241010a3040400181013c30404007410112304040014101 (by decide +kernel)

theorem g2 : Good 10 qm2 b10x0 :=
  scanned 0x2810610002089d0a18a0420006080284f1d2020a0018102952444a0418008080275121281001018208853c74a0008304103a450a228304100010e9102088080010a0c0a4572d281001010300a93a78a10181040024443052a5060820002110c14a90283040008443052430a0420200110c15a8c105021000d81013a40a0c082001e040488c28404040048305 (by decide +kernel)

theorem g3 : Good 10 qm3 b10x1 :=
  scanned 0x1820a0400410b50404a0c20100083a841012800604202029d22484942030208001491120506041000e850404a0c20200040a0491118508041001085040461420202002204305205040c00102812444a0008308082284f1d28006041040ea12248008085080c0a55529284040008302a92248a0c20004040a5491128300082010e812444808280020c0ab4892 (by decide +kernel)

theorem g4 : Good 10 qm4 b10x2 :=
  scanned 0x525020018404013a8488c284040400842815c1880428304005a14e96205040018104956a78a04200060802756861840a0410008852a2481418202002214a89083041420008853c5000418208113a49c8520304140801a81522461420104002a15a8528308080800e815224a1008304002214a0020304040244f1d205020800316910c14a1000302084214911 (by decide +kernel)

theorem g5 : Good 10 qm5 b10x3 :=
  scanned 0x2a50610001041142154940800610104429d1220610281001d4204490281060800b48850a20614201001d2204a901000a0c08156912a30a08201001d1204e8c28402080044485123080828100290a0488c2020a0400b42812a5060820002052205084280080c10a429d2a40a0c10002052205488004021418148ad2a00404205060552b4e94203020800d4089 (by decide +kernel)

theorem g6 : Good 10 qm6 b10x4 :=
  scanned 0x45080c10100353a04205284060800d4e810c40a0c082001d021410c282080400442810c30a100820021021410c284040400442813c10a002030429427410c284040400890812848608004021d12444095c4021418002ad0a30a0808400354204894181041000a44856a3041400402212a04e900820a0c00a40890a50608004021d2a0508c281041000d4089 (by decide +kernel)

theorem g7 : Good 10 qm7 b10x5 :=
  scanned 0xad8608284020002d4a0420006085a450852830804002089d0214a101030200521488118404140800e91120441000506040aa4a91205060808014950a04a0c20104006a74089205040c00116852204a04200060802a429d2800604104009d2284a0418400080275085281000c20208853a84f04280080c102489d0c5061008200292a14114184040400d4e81 (by decide +kernel)

theorem g8 : Good 10 qm8 b10x6 :=
  scanned 0x114202020018a4e810c50804100062922157100820a0c00042ad (by decide +kernel)

theorem g9 : Good 12 qm9 b12x0 :=
  scanned 0x823081c006021411088923a5061c30402080078101824061c08600141108286a45080c1070c0401441013c70a00304040c08749115c40004386061410b4f1d8c402003860a0c1114d193c40e18005040c0874b155470c14104060400a41019c5080c1070c04013410138c840c305080400c41013a60e08185001008149118270214106001018155293a40c14182021c00445092a3080438600141024f1d9a5041c006020c20054aa (by decide +kernel)

theorem g10 : Good 12 qm10 b12x1 :=
  scanned 0x2a40e0c3000a080804f1d5a40c08385020018a41018a70808303020028a41011840e08305020085041013040e08283020054a41015a6041c284000418a40822a20a1c300080c08055291240a1838206040014911125061c30108080004f1d1240a0c3820c040014b152c40614381041800543059a30a08207001809380822a40e18105060400583052c20a1c0010c10185572d3a40c1c185000808780820c402183800a0c1014f1d (by decide +kernel)

theorem g11 : Good 12 qm11 b12x2 :=
  scanned 0x385081818004045a049112870c04002080c027552920706182810400820430538308182800404820491130702001040a0c0aa572d3840a1818100085a44286385081818200045a440823860a10181000852442861070c14004020c02a4892385080430206005a145093850c0420206005214509385080830106005a045092870c08201060052045090814e142020c0c000572d12706083010a100005b355260e1018200042874082 (by decide +kernel)

theorem g12 : Good 12 qm12 b12x3 :=
  scanned 0x3860808005020c0ab4892207020c3000a085a151212870c08080080c2225529207021828304008224305207021818500085a8428638608001010a0c0a4572d205061c3020200a21410118404040070c140316141207061828202008214101205061c3010400a20430520304040070c14031614120206040070a1803460c218404040060e1403063453830818282000482440823070200105080c0ab55293840a1818002085a14892 (by decide +kernel)

theorem g13 : Good 12 qm13 b12x4 :=
  scanned 0x2020e040030a1802b60c23070a08001080c0a45529385001818404045a54911284041c3030200a2241013840414303020082241012030e040020c1402861412060e0828302003a141013840c1410300043a440822070214302060082145093070808185000432540823810814106000c42b448a3840c0828006043a049112060e1410106003a043052060e1418202005a141012070c14082000c2a642862070c04280040c2a14c9a (by decide +kernel)

theorem g14 : Good 12 qm14 b12x5 :=
  scanned 0x2050c1c082060032043052050e1818200040a44082205061c10602002a141012820e0c20600046a54082207021818500085274286383041828008048204b153050e10181040052043052870c10080040c2214c9a3810c14100080c422552930706102820004624408228700080840c0c22a572d187001828208048244b1538602101800a08521512138508080800c0c222572d383041828400048254082384000c30502085a84892 (by decide +kernel)

theorem g15 : Good 12 qm15 b12x6 :=
  scanned 0x2820e040040c0c2a2572d3820c0c2000a040a44b152820e10303000452540822010e14106000c8a642861070c0c28008040a549112870208300080c0ab55292050c0c381040022243052010e14302000c3ab42862060e1418200043a540822030e18005020882148923020e00281080c02b55292070618085000882442863840a1808304005a043053860a1008304005204305385081810302005a141013850c1010302005214101 (by decide +kernel)

theorem g16 : Good 12 qm16 b12x7 :=
  scanned 0x207000c0860a085a451213070610005040462049112870008301080c22b5529287001810308045a44b153070800181041402a4e9e382000c2060a045a44b15207061430200043a54082287041800308045a04b15187001820504048254911386021028300085284286287041820300045a540822870c08201000c22a448a2870c04200040c02a4e9e28702082000c0c0aa572d2070a0830006040a549112820e042000c0c02a572d (by decide +kernel)

theorem g17 : Good 12 qm17 b12x8 :=
  scanned 0x2030a1c30104002a243052030e1408600082a7428620702180030a085214f1d1060e002010a0c029552938508041000c0c027572d38508041000c0c027572d1840c041000e1402863452030e041000c1402861413050e10103020052141012020e04280061803056ae3840004305040c2ab4c9a3070a08203000432440823860a08200020c0aa4892284041c0860600a2045093840414086060082045093810c14202000c42a448a (by decide +kernel)

theorem g18 : Good 12 qm18 b12x9 :=
  scanned 0x38504100800c0c02a572d2020e0c0800a1802b60c22870418080080c02b55291840c1c080041403150a21060e14001080c02a53252030e18080041403050a23850818080040c02b4e9e3850c10080040c02a4e9e3850818080040c02b4e9e2030e18080041403050a23850818101000c22b448a380080418604145a54e9e2010e00286040c8a14c9a2070c0028206043a04b152820e18080080c02b55292870418084000c2ab448a (by decide +kernel)

theorem g19 : Good 12 qm19 b12x10 :=
  scanned 0x1070a1800302108224a96287080c301040052543053820a18203020082a410110300042070a1802e60c2386080c0800a0852051213830c1400208048214b151030004286081c0305cba3860200203041402a4e9e20706180800a085a051213840a1808206008244509104061430700045b340821820c14207000482e4082382080c305000453040823820a18184000482a40822020e14080061803056ae3840418080061403154aa (by decide +kernel)

theorem g20 : Good 12 qm20 b12x11 :=
  scanned 0x1840a18107020043341013040e0c28202008a741013820a18184000452e40823840c0c282020082741013840c1418202005a841013850c1018202005a841011820c14207000482e40822070004303041402b4e9e2070200305040c0314c9a207061430100085a542862050c1c08006089a04f1d3830c140800808820512130708080010a0c3a05529303081c0800a087205121386041400106103a052a63840a1808006088204f1d (by decide +kernel)

theorem g21 : Good 12 qm21 b12x12 :=
  scanned 0x10300100870a1802e60c228702100020c0c028572d2870c0818008045a14b152060e0428006088a04f1d3820a04304000c825448a1070a04300080c8205529187080428600086a54286007080c086041422b4e9e105021c0040c0c02e572d2070c1400304040aa49113830c10281000882542863070008085080c02755293840c0c280020882248923840c1418202005a841013850c1018104005a54305104021c1800c142216141 (by decide +kernel)

theorem g22 : Good 12 qm22 b12x13 :=
  scanned 0x3070a0c2020200528410110708001810a1852060c23820a00301080c82055293850418001080c0a5552910702100030a1802a60c210702002030a182a260c218708000820c142a16141287061808008082224f1d38402140020c0c028572d10700180840a0c02e5529207020c0020c1402761413800c1418208045a84b151070a00301061082054aa3070a00101061042054aa3800c0c284040482a491110708001810c145206141 (by decide +kernel)

theorem g23 : Good 12 qm23 b12x14 :=
  scanned 0x284061c30202003b34101282061c304000453340823840404005061803156ae0870c101800a0852051211030014301081c8205cba38402141000c0c420572d386080828300043aa4082207020c0020c1412461412060e0828006043a24911307081410106003a443053810818283040082a430528704100800c0c2a1572d187041820500046a74082384021828006088204f1d20702181800a085a0512110700141810c105205d39 (by decide +kernel)

theorem g24 : Good 12 qm24 b12x15 :=
  scanned 0x385080430206005a243051840e003010a0882848922030e043000a0882842863850c0420206005224305385080830106005a2410118704003040a048a54911201001c30506085a64f1d2060e0028304043a44b152820e18080080c2aa448a205061c30202002a043052870c0820106005224101385080030206045cb491120606040020e143a0634530708040020a0c42055292030a1c00202183a24a962870c0400308085a05121 (by decide +kernel)

theorem g25 : Good 12 qm25 b12x16 :=
  scanned 0xa30a082070c00080674d1070c14200060452440823850804106000c0a2572d2050c1c082000c0214c9a2050e18182020022043052870c04104000c0a255292870c08084000c0225529205061c10600040a04b15302081c28302002a043052050c1c101060032141012050e1810300040a049112870410086000c022572d282001c30106105aa4a962060e0c28004043a440822010e18280040c3a642861070c14004020c0245529 (by decide +kernel)

theorem g26 : Good 12 qm26 b12x17 :=
  scanned 0x1850410381001873341011820814300021c8b34082185041038002187334082384000430304142b14d191070c1420300042a44305385080808606000a0572d3850218202000c5aa43052030e040060a0822161412060e0018504040254f1d2010e00305040c0ab4f1d2820e18001080c5a24a962050e0c302000422543052870c0808406000a055292870418201000c5aa41010a30e101060a0400061410a60e1010506040005529 (by decide +kernel)

theorem g27 : Good 12 qm27 b12x18 :=
  scanned 0x3850418201000c5aa41011840418381001483141012030e18101001482841013020e14200020c52940821840c1c10100148a841013850818101000c5a741013850c10101000c52741013850818101000c5a74101307041000506042a055291820e100060a042a0614130708080830a0012054aa38508080860600120572d38508080860600120572d3040e08085060012055292030e080860a0012061411840c080870a001206345 (by decide +kernel)

theorem g28 : Good 12 qm28 b12x19 :=
  scanned 0x20706041060a0002161413860804280040c22b42862010e0c28004185b042862030e181010014828410130706101000214627408228700082060604225572d38508080060604220572d3850018202020c5aa49112070c001010a0c0a64a962070c0410006142a742863850818002020c5a24911287041000606042a0572d38400083010a0c32b4a963850c10002020c52249112020e0c28100185b041012020c0c38100145314101 (by decide +kernel)

theorem g29 : Good 12 qm29 b12x20 :=
  scanned 0x3840c0028302080a749111040a1c1810018a2b41013070a1000206042204c9a3070210280040c52b42862020e14181001882b41012000e0c28104185b048922870c0c00404042204f1d18708001060a040246141287061800404042a04f1d3070a10082000c52443053810c10005040c522512120700042830c0822856ae3860214004060842155293840a040060608221572d3050e0808406000a0552920704041850c0002260c2 (by decide +kernel)

theorem g30 : Good 12 qm30 b12x21 :=
  scanned 0x72a46143070808080108182e4e103030a080800e8172b4c0c385080808010813304a1818404043800a856b34e1828308080800e81821480838606140801481a2146101070a1808020818a14e10106061408014815a14c101070a0c08014815214e14304040c0800e815b148040070c141820e993aa48183800a0c1010a9118704100060a042a06141202061c2810018a304101287000c30404042254f1d20702140030c0842156ae (by decide +kernel)

theorem g31 : Good 12 qm31 b12x22 :=
  scanned 0x1060e14004020c02a81293840a0430206005c196853850c0420206005419485385080830106005c09681422441418708180800e815a84614006021c202089d725461028704180010e8121442941070c0c080148109454901870c0028200a1a214c0c282081c001268182148083030a1c08016819a146083040e140801a818214e0c3040a0808010814a14c1c18508080800e818214e103030a080800e817214c0c38508080801081 (by decide +kernel)

theorem g32 : Good 12 qm32 b12x23 :=
  scanned 0xa2a8a083810c0020300a93a5881c286040018102955a088081860e1408022813a0880c1060e1408020817208a08386080c080168130704c52030404280208522c4a10107061808016897204200104061438610ad42d48182810e0c1000a852274a08303021c20016891274a08203001838114959aa46102820c0438010815a04004104061838510c19a042001820c103850eb52ab441c3000a1008300a920706083010a00840a081 (by decide +kernel)

theorem g33 : Good 12 qm33 b12x24 :=
  scanned 0x2060a1c08206000464d012070a18182000424182912468c0038506082010c915488e180800a0820310a90d0880c1010c14380208508b42901030e18280228108e42941070818180168108742901820e1828020810816894203041c300268138662982820610080088938d54941840c0808008898c088083030e1408022811859d141000e103011c95425800c1050e103011a953b18c0c201040038500c53318e00184040430508c5 (by decide +kernel)

theorem g34 : Good 12 qm34 b12x25 :=
  scanned 0xa250404007081818054ad5a00e100860a0c1044e995240e180030214101489d2a70c14101001018844a972504040070c1018056a92a5041c304060401444813a6041c284000c08e40915a40618385040401144813a40418385060401044817250e18203040400b4481a2308080800c1c28060c52270c14203040400a42812a50e18104060400a44812a20e14206000c08a40911240a18187040400442815a20e1800508041805491 (by decide +kernel)

theorem g35 : Good 12 qm35 b12x26 :=
  scanned 0x827081410100181804ead7230c10101001c28050c55a00e0c10402182844ec53a30e08006081408d40955240e14106000c0814895725041c301001018056a9285441c300080c08d40910a60e10005020c1044e998270210300061410a42a13a6081c101001418248ad1240a0c3820c0400542818a406040070c0828060a12a700082810c1018856a92230e142020c0400c4281827000c206021410a48a18a208000860e1418056a9 (by decide +kernel)

theorem g36 : Good 12 qm36 b12x27 :=
  scanned 0xa6081418704040084a812a40c1c1030a0008742815a40e042820c0019042893a60e0c2000a0410c40910a40e18283040400748810a60a1c104060400648815a504103810c0019440892240614386020011440855a6041c0010a101805aa94250e18080080c100549d2a60e101030a0008648815a702102820c0018854891250c082030e0400a4281a24040c0800e1430056c12270c14203020010a50853a60e08200021418052a9 (by decide +kernel)

theorem g37 : Good 12 qm37 b12x28 :=
  scanned 0xa70818283040400b50810a70a18203040400b50810a2080c2860e0008b66810a70414303080009054810a3041828708000905c818250c1c184040400b4e810a40c083830a0401154810a708082830c0401056810a70a08304060400b54810a308083070a0401062810a3081c3020a0401050810a70a10302060400b4e810a60e08284060008a52810a30c103820a0401150810a70c14202060400a4e810a70a10302060400b4e81 (by decide +kernel)

theorem g38 : Good 12 qm38 b12x29 :=
  scanned 0x6a70c001010a0c2014aa97230c002820e0421042955a40c043800a08193409d2250e18203020010e56855260e140800808191409d8a202002030e1828054c10a5080c38604040134e810a30814307040401350810a70418283080008a5c810a5040c386080009354810a60e14184040400a50818260a1c18208000875c810a704103030a0008a60818a2081c080061828148c10a6081c18504040114e810a7081818504040104e81 (by decide +kernel)

theorem g39 : Good 12 qm39 b12x30 :=
  scanned 0x9a30814106021c01144818a30e08006081408740918a40e181810400280549d2a40a0c38202180084481425001c2030c080874895725040c380081809340958a70418184001408a4a818a70818182021400a44815a6081c282020c00a44813a60e00184040428b5a955a40a083810c0018e4a89223081c286040008a5681225080c386020011160850a5061c2020c0400c4e812240e18282060008d4e810a70410305060400d4e81 (by decide +kernel)

theorem g40 : Good 12 qm40 b12x31 :=
  scanned 0x5a50400383081809440955240e18103021400742815a700101060a0c08648955a60410385000c08a4a812a60e10003041408c40912a40e1418600080874881823081c005041809440913a5061c302001008e4a81824061c085041801440853a70c10002061408c40953a708040020c1418542ad8a40e04006041418542990a40e141800c0808748959a50410187001808e4a81824040c0860e1400b40859a50610107021800e4481 (by decide +kernel)

theorem g41 : Good 12 qm41 b12x32 :=
  scanned 0x8a40218187000828050a9425061c2060200104449d7270418185000420740a55a6081c282000418740a92a70818002061408756812a20e18005061008d5481425061c2060004105409d1230e14301041000d4e815270a182020200180569d1230814307040400d4a858a2080c0070c0428a40c17270818185020011044916a60e08085060020140a90a5060838400180935c812a70610300040428d409d1240a0c3820c000844295 (by decide +kernel)

theorem g42 : Good 12 qm42 b12x33 :=
  scanned 0x470a10106060400b96810918c0c202001c28840c5088880c386001411440a12008a08386060401454816a5860038504180840e952ad841c186001420100b54258a0c00708180820e950816318184041c28000c53114308084061c00520856a70a081800c04204449d8270c0c201040028740a98270c0c202020028840a91260e042030a0800a4e813240c08087001418160912a708180020a0c08754815a6081c281000818050a9 (by decide +kernel)

theorem g43 : Good 12 qm43 b12x34 :=
  scanned 0x46041038506040054281545041c0010c1018556a92440c1c1850008087409134402183800a0c1014e99444061c006021411048a1444061c086001411042a134108003860a0c10b4e992c30e08006081409148952440c1c00506080874a91545041c301001018544a95460e04280041018143292c50e0c00404180878e950450e18104060400a94810460e101030a0400a55010470814106060400b96810430c101070a04011a281 (by decide +kernel)

theorem g44 : Good 12 qm44 b12x35 :=
  scanned 0x470618205040401050810460e0c28404040094e81047081818504040104e81046061c284040400e50818c40404007061828056c55c5040400708181805cad3400e100860a0c10462993c40e1800302141014a9d5470c14101001018840a954504040070c1018068a9045041c30406040145481044061c3050404014508104304142070c0400d668108148081870a18011568108146082840e1800d66810934e18284060800d4e81 (by decide +kernel)

theorem g45 : Good 12 qm45 b12x36 :=
  scanned 0x54700141010c1018460a94470010186021410b4aa10440e0830506040114c810440e181050604007568124700081860a1008b4e915c7081800202141814aad8c4040c0800c1c28056c50470c14203040400a5081044040c3850c0401156812470610305000808c42912420818385000c09042913c10e10006061410d429d6420e040030c1420542b14440618087001411340a1045041c304060400e568104304182070a040135a81 (by decide +kernel)

theorem g46 : Good 12 qm46 b12x37 :=
  scanned 0x2820e18080080c2ab44a92870418084000c02b54892050e0c10600040a44a812840e181820200a22428130700080840a0c0a454ad3840c0c28100085a848853840c14181040082240851060e0c28400040a548812870208304000c0ab54892030e180800a0882442a1385081810106005a140893850c10101060052140896a40a1c103001808848890a50608207020030e66810a304102860004391668104404181870a040105681 (by decide +kernel)

theorem g47 : Good 12 qm47 b12x38 :=
  scanned 0x187001820502088255091384021828304005a8448538608001010a0c02748ad3850c1008300085204e89385081808304005a44485386020020206140aa4ead2070618085000882050853860a1008304005244485385081810302005a444813850c1010302005244481384061828100088204885385081818202005a442813830c10280040482540912010e00286040c3a1569918704003040a048a048952060e0028304043a04a91 (by decide +kernel)

theorem g48 : Good 12 qm48 b12x39 :=
  scanned 0x3800c14182080482a4895187081430202006a542813800c0c28404045a84a913820a18203020082544811070a18180080482a4095107080c3000a0453040951030a18380080482e4095307061028104004a740893030e10281040072840893840c14181040082740893860a0820006040aa40913840414086000c8205689287001810302105a454952060e04280040c02742993840c0828006040ab40912060e1410106002a64085 (by decide +kernel)

theorem g49 : Good 12 qm49 b12x40 :=
  scanned 0x207020c0020c1402b50c13830c102800208825429130700080840a0c02754ad3840c0c281000882248853840c1418104005a840851040c0c287020082442812030c1438104009a840893830c10281040082840893070a0c100080442a40953040e0c28104008a740893820a18180080452e40953840c0c281040082740893840c1418104005a84089386021420304005284485207020c305000882250853820a1800302108205495 (by decide +kernel)

theorem g50 : Good 12 qm50 b12x41 :=
  scanned 0x2830e0830400043b34a813860814182020082a44813850c08003021082154953850c04003041082054a1105061c30400045b34a813860a10182020082a44813050e0c10400048a74a811840e180010a0882048a1103001430702108205c95205061838104009a740893860a101810400528408920702141000c0c23044ad20702140020c0c0304ead386080418500085204e8510700180840a0c03152a9207020c0020c1402b50c1 (by decide +kernel)

theorem g51 : Good 12 qm51 b12x42 :=
  scanned 0x2030e182810008a2050853070008085080c0ad48a93840c0c28002085a050913840c14182020082444812870c08201000c22b54892870c04200040c02b549d3850c1010300045a548813070014184040482b4a91205001c1030c0472748952050e181820200a2a448138400043030a0802d4c9d186081c28104007304085207061828202005b144812010e00286040c031569d10006042060e1402a60c5206061c28202009ab4481 (by decide +kernel)

theorem g52 : Good 12 qm52 b12x43 :=
  scanned 0x2870c04200060802b509d287080830300045214a813800610302021432462952820e04206000ca2054891070a04006080c82544a92070a1818200043a14a813840218280060802b509d1070014301061002a5ca518708180010a082b042a13860400205020c3a0549120706180800a0813048a13840a18082060042b40893860a10082060042a40893850c1010302005a5428120202001870a1803156c12840e181820200a244481 (by decide +kernel)

theorem g53 : Good 12 qm53 b12x44 :=
  scanned 0x2070218280040c0275699207020c3000a080304ea10870800286040c6a74299380060820602145a44e952070a08303000452148812820e18084000c72056892030a1c30202003a5448118200100860a1c0305cc520302080070c1403450c13830c1028200048214a813850c1018004045a14a911070a002010c0c03054ad1070800281061802a60ad385080830006040aa4a911070a042000c0c03054ad1070a040040c0c2b044ad (by decide +kernel)

theorem g54 : Good 12 qm54 b12x45 :=
  scanned 0x2870c04002080c02856a91860808385020082e44813860608284020052e44812830e0830402009aa448120604042830e008264085386081418200045a84a813860a1018200045a84a81185041038600044334a813860a1018200048274a812070208286000c8a04c852070218282000c3a056852060e0c0800a080314ea12870c0820106002ab42893820a10086000c820548938206103000a040b148952070a1810300045a14a81 (by decide +kernel)

theorem g55 : Good 12 qm55 b12x46 :=
  scanned 0x3840c0c08004142a260a13030e10080041452062a13040e0800106143a062a93840c0c080041452060a12870418001080c9a04ea93840c0c080041452060a110006043050e1003054b9185041038602006b34481186041c20502009ad44813840c1410006040ab4a913860a10080060802a509d307080818500043a148813810814106000c82154892060e1418202003a444812870c08080080c0a556a920206040070a1803156c1 (by decide +kernel)

theorem g56 : Good 12 qm56 b12x47 :=
  scanned 0x2030e1430100082a740852870c0808406002a154892870418201000c2ab40892030c1c08504008a05089385081808304005a04e891070c14003080452052952070618085040082050893860a1008304005204e89385081808304005a04e8920706043000414125569d105021c206060082e4089206041c185020082b44813840a04100061842060ad3040e04100061442062a93840a0808006182a160ad1850c1c20200046a84a81 (by decide +kernel)

theorem g57 : Good 12 qm57 b12x48 :=
  scanned 0x1070a0c2000c0482b4a8120706141010c005b044813820818280060452b4a811840c1c1010a0083144812870c0820006045a74a813850c1010106005aa4281203021c302001403160a120702003020a0c2a156992030a1c08600082a74485282061c00602109aa40953850c1008300085a840893860a1018100085284085207000430304145a54c9d2870418001080c02b4aa93040e0018504045204e912010e00305040c8a14e99 (by decide +kernel)

theorem g58 : Good 12 qm58 b12x49 :=
  scanned 0x2070c081810a0082a44812030e082810c00a3044811820c103800a048314a811870c101000a048284a813070a08201060052944813840c1410006045a74a81105001838302108205ca93840c0c0800a0853048852810e002020c0c034549d3850818101060082a42813860a0c100080482a48813860a10182020082544852840e0c1000c04a2b48813830a0830008046a74a813840a0c1000c0482b4881202020c386001402262c1 (by decide +kernel)

theorem g59 : Good 12 qm59 b12x50 :=
  scanned 0x206020c38500089a04ea118008180820e1402e60a1201061c0020c1402b62a138008081810c140ad4e951840c003810a087304291201061c006041402762c12050e0c10600043a248952870c08201060072b428130704040040a0c12748a9386081418002085a550853860a1018004045a84a812840608307020052542892870c082010600a2a428110100142030e1802e60ad3850c100830008820509d3860a1018200048224a91 (by decide +kernel)

theorem g60 : Good 12 qm60 b12x51 :=
  scanned 0x38400041850c08525429d186001c282080482e40913840004286040c22742ad2010e00105061802768c13840414303000462148951000e043040a0c03156a53850c08080080c4255689106080c3800a045314a81206041c1810a008aa4481186081c1000a048a84a813860a1010006045274a81384000818602140a44ec53860010105020c0a554ad2870418080080c22e56892870218002080c02e569d105000c307021082054b9 (by decide +kernel)

theorem g61 : Good 12 qm61 b12x52 :=
  scanned 0x20702141030c0082b40853810814300040c42154ad20706180820a0082844813860a10080060852250912050e041030c00a2b40853070410281000c0a054ad20706040050c085b048851870c100020a048284a813860004205040c0a748a93840c1408006085a250911070a0020302188204aad18504103810c0012e66813800c1420106085a8549138508040020c0c030549d38508040020c0c030549d38508080800c0c2305489 (by decide +kernel)

theorem g62 : Good 12 qm62 b12x53 :=
  scanned 0xb38a101820e1808000cd38206002010c1402e4ea918404180800e1402e50c138200101860a045a740913850c10080040c02856a9380041008606140a54eb13850c10082000c42056a938200101860a04331409120706043050400a28448110006140840e1802e56c13070a0c2010008720509d305041c201060052442893840418280020c2a04cad2030e18082001402162c13850c10080040c22156a9386080828006043214895 (by decide +kernel)

theorem g63 : Good 12 qm63 b12x54 :=
  scanned 0x44702103000a0818b44a15470c14080080c10442a95c6081c1010a0c00140ad5470218005080c1014ea9044041c30302002905481044040c385020031460810470a18202020018a4e815470c08280080c08540a98c40c0c1010e1400240c55450e18101080c00240a9842080c0870c1400042c131144101810e1400042c10aa4e18202061408000aa0ab8e102820c0c08000ad0b186182020e1408000c50aa8e18282080c08000a9 (by decide +kernel)

theorem g64 : Good 12 qm64 b12x55 :=
  scanned 0x3850c10082000c5aa40892870c08200020c5a454812870c0820006045a44a892c300141070c042075c950440608386020029160813460e1000506080804a99 (by decide +kernel)

theorem covers : Covers quadMarkBlocks :=
  join (cover 6 (by decide) (more g0 (done 6))) (join (cover 8 (by decide) (more g1 (done 8)))
    (join (cover 10 (by decide) (more g2 (more g3 (more g4 (more g5 (more g6 (more g7 (more g8 (done 10)))))))))
      (cover 12 (by decide) (more g9 (more g10 (more g11 (more g12 (more g13 (more g14 (more g15 (more g16 (more g17 (more g18 (more g19 (more g20 (more g21 (more g22 (more g23 (more g24 (more g25 (more g26 (more g27 (more g28 (more g29 (more g30 (more g31 (more g32 (more g33 (more g34 (more g35 (more g36 (more g37 (more g38 (more g39 (more g40 (more g41 (more g42 (more g43 (more g44 (more g45 (more g46 (more g47 (more g48 (more g49 (more g50 (more g51 (more g52 (more g53 (more g54 (more g55 (more g56 (more g57 (more g58 (more g59 (more g60 (more g61 (more g62 (more g63 (more g64 (done 12))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Chroma.Board.QuadChart
end

/- QuadHas -/
section
namespace Chroma.Frame
open Finset QuadSheet Board

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}

theorem FourSide.has_quad (h : G.FourSide)
    (ho : ∃ z ∈ quadMarks, (quadBoard z).Occurs R) :
    ∃ n ∈ [6,8,10,12], ∃ t ∈ sheets n, G.Has (table n t) := by
  obtain ⟨z,hz,ho⟩ := ho
  obtain ⟨n,hn,t,ht,c,hc⟩ := QuadChart.covers z hz
  exact ⟨n,hn,t,ht,QuadChart.has h ho (wf ht) hc⟩

private def bridgeMap (i : ℕ) : ℕ := [1,4,0,3,2,5][i]?.getD 0

private def bridgeSheet : Table := table 6 0xf31f20521430f53f42

private theorem bridge_data :
    (range bridgeSheet.length).image bridgeMap = range House.tt.length ∧
    ∀ i < bridgeSheet.length, bridgeMap i < House.tt.length ∧
      typed House.tt (bridgeMap i) = (typed bridgeSheet i).image bridgeMap := by
  decide +kernel

theorem Has.quad_tt (h : G.Has House.tt) :
    ∃ n ∈ [6,8,10,12], ∃ t ∈ sheets n, G.Has (table n t) := by
  refine ⟨6,by decide,0xf31f20521430f53f42,by decide +kernel,?_⟩
  change G.Has bridgeSheet
  obtain ⟨f,hf⟩ := h
  have hv : G.verts = (range bridgeSheet.length).image (f ∘ bridgeMap) := by
    rw [← image_image,bridge_data.1,hf.verts]
  refine ⟨_,hv,card_image_iff.mp ?_,?_⟩
  · rw [← hv,hf.verts,card_image_of_injOn hf.inj,card_range,card_range]
    decide +kernel
  · intro i hi
    obtain ⟨hb,he⟩ := bridge_data.2 i hi
    rw [Function.comp_apply,hf.nb _ hb,he,image_image]

end Chroma.Frame
end

/- QuadShort -/
section
namespace Chroma.Frame
open Finset QuadSheet Board

/-- Every four-edge shore with six to twelve vertices is represented
in the list of short shores, including the two triangles joined by an edge. -/
theorem FourSide.short_table {V : Type} [DecidableEq V] {G : Frame V}
    (h : G.FourSide) (ha : 6 ≤ G.verts.card) (hb : G.verts.card ≤ 12) :
    ∃ n ∈ [6,8,10,12], ∃ t ∈ sheets n, G.Has (table n t) := by
  by_cases hl : G.Linked 2
  · have hn : 3 ≤ G.verts.card := by omega
    have he := hl.card_eq_holes_add_joints hn
    rw [h.holes] at he
    have hj : G.joints.Nonempty := card_pos.mp (by omega)
    obtain ⟨R⟩ := has_routes hl hn
    exact h.has_quad (quad_marks R h hl hj (quad_core R hl hj (by omega)))
  exact (h.has_tt hl).quad_tt

end Chroma.Frame
end

/- QuadJoin -/
section
/-! Attach an edge, a four-vertex shore or a six-vertex shore to an
arbitrary numbered row. The only alternatives to a colouring are the nine
exceptional isomorphisms for the two-vertex complement. -/
namespace Chroma.QuadSheet

variable {V : Type} [DecidableEq V] {H : Frame V} {f : ℕ → V} {n x : ℕ} {xs : List ℕ}

private theorem joinAt (hs : xs ∈ blocks n) (hx : x ∈ xs)
    (h : H.Models (table n (number n x)) f) (σ : Equiv.Perm (Fin 4))
    (j : ℕ) (hj : j < 7) (hd : j ≠ 0 ∧ (n = 12 ∨ n = 10 ∧ 3 ≤ j)) :
    ∃ p, H.Offers (f ∘ ports n x) p ∧
      ∃ c, Attached (Join.source j).s (Join.source j).b (p.reindex σ) c := by
  obtain ⟨k,r,hr,he⟩ := Join.order σ
  obtain ⟨u,hu,hc⟩ := Join.serve_ok hj hr σ he (Join.demanded (Join.done hs hx) hj hr hd)
  exact ⟨_,offer hs hx h hu,hc⟩

theorem joinPP (hs : xs ∈ blocks n) (hx : x ∈ xs)
    (h : H.Models (table n (number n x)) f) (σ : Equiv.Perm (Fin 4))
    (h0 : σ 0 = 0) (hlt : σ 2 < σ 3) :
    (∃ p, H.Offers (f ∘ ports n x) p ∧ ∃ c, Attached House.pp pairTips (p.reindex σ) c) ∨
    (∀ G : Frame V, G.Has (pairWhole (table n (number n x)) (ports n x ∘ σ)) → G.Exceptional) := by
  by_cases he : pairEx n x (σ 1).val = true
  · exact .inr (pairEx_sound σ h0 hlt he)
  obtain ⟨k,r,hr,hd,hm⟩ := Join.order_pair (Join.done hs hx) σ h0 hlt he
  obtain ⟨u,hu,hc⟩ := Join.serve_ok (show 0 < 7 by decide) hr σ hd hm
  exact .inl ⟨_,offer hs hx h hu,hc⟩

theorem joinSq (hs : xs ∈ blocks n) (hx : x ∈ xs)
    (h : H.Models (table n (number n x)) f) (σ : Equiv.Perm (Fin 4)) (hn : n = 12) :
    ∃ p, H.Offers (f ∘ ports n x) p ∧ ∃ c, Attached House.square squareTips (p.reindex σ) c :=
  joinAt hs hx h σ 1 (by decide) ⟨by decide,.inl hn⟩

theorem joinPt (hs : xs ∈ blocks n) (hx : x ∈ xs)
    (h : H.Models (table n (number n x)) f) (σ : Equiv.Perm (Fin 4)) (hn : n = 12) :
    ∃ p, H.Offers (f ∘ ports n x) p ∧ ∃ c, Attached House.pt ptTips (p.reindex σ) c :=
  joinAt hs hx h σ 2 (by decide) ⟨by decide,.inl hn⟩

theorem joinSix {ys : List ℕ} {y : ℕ} (hs : xs ∈ blocks n) (hx : x ∈ xs)
    (h : H.Models (table n (number n x)) f) (σ : Equiv.Perm (Fin 4))
    (hn : n = 10 ∨ n = 12) (hs' : ys ∈ blocks 6) (hy : y ∈ ys) :
    ∃ p, H.Offers (f ∘ ports n x) p ∧ ∃ c, Attached (table 6 (number 6 y))
      (ports 6 y) (p.reindex σ) c := by
  obtain ⟨j,hj,hl,ht,hb⟩ := Join.of_six hs' hy
  rw [← ht,← hb]
  exact joinAt hs hx h σ j hj ⟨by omega,hn.symm.imp_right (fun e => ⟨e,hl⟩)⟩

theorem closures (V : Type) [DecidableEq V] : Closures V :=
  ⟨joinPP,joinSq,joinPt,joinSix⟩

end Chroma.QuadSheet
end

/- LawGreedy -/
section
namespace Chroma.Law.Net
open Finset

variable {X J : Type} [DecidableEq X] [DecidableEq J] (A : Net X J)
variable {c : X → Ink} {x y : X} {j k : J} {T R : Finset X}

private theorem law_value_congr {d : X → Ink} (he : ∀ z ∈ A.line j, d z = c z) :
    A.value d j = A.value c j := by
  unfold value
  exact congrArg (A.bias j + ·) (sum_congr rfl fun z hz => by rw [he z hz])

private theorem law_value_change (c : X → Ink) (a : Ink) (hx : x ∈ A.line j) :
    A.value (Function.update c x a) j = A.value c j + A.weight j x * (a - c x) := by
  have he : ∑ z ∈ (A.line j).erase x, A.weight j z * Function.update c x a z =
      ∑ z ∈ (A.line j).erase x, A.weight j z * c z :=
    sum_congr rfl fun z hz => by rw [Function.update_of_ne (mem_erase.mp hz).1]
  unfold value
  rw [← add_sum_erase _ (fun z => A.weight j z * Function.update c x a z) hx,
    ← add_sum_erase _ (fun z => A.weight j z * c z) hx, he, Function.update_self]
  ring

private def lawBan (c : X → Ink) (x : X) (j : J) : Ink :=
  c x - A.value c j / A.weight j x

private theorem law_adjoin {a : Ink} (hc : A.Good c T)
    (ok : ∀ j ∈ A.rows, x ∈ A.line j → A.line j ⊆ insert x T → a ≠ A.lawBan c x j) :
    A.Good (Function.update c x a) (insert x T) := by
  intro j hj hs
  by_cases hx : x ∈ A.line j
  · rw [A.law_value_change c a hx]
    intro h
    have hq : A.value c j / A.weight j x = c x - a :=
      (div_eq_iff (A.unit j hj x hx)).mpr (by linear_combination h)
    exact ok j hj hx hs (by rw [lawBan, hq, sub_sub_cancel])
  have hne (z : X) (hz : z ∈ A.line j) : z ≠ x := fun e => hx (e ▸ hz)
  rw [A.law_value_congr (c := c) fun z hz => Function.update_of_ne (hne z hz) _ _]
  exact hc j hj fun z hz => (mem_insert.mp (hs hz)).resolve_left (hne z hz)

private theorem law_spare (c : X → Ink) (hx : x ∈ A.pts) (hj : j ∈ A.touch x) :
    ∃ a, ∀ k ∈ A.touch x, k ≠ j → a ≠ A.lawBan c x k := by
  have h : (((A.touch x).erase j).image (A.lawBan c x)).card < (univ : Finset Ink).card := by
    refine lt_of_le_of_lt card_image_le ?_
    rw [card_erase_of_mem hj, show (A.touch x).card = 3 from A.full x hx, card_univ,
      ZMod.card]
    decide
  obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨a, fun k hk hne h' => ha (mem_image.mpr ⟨k, mem_erase.mpr ⟨hne,hk⟩, h'.symm⟩)⟩

/-- Fill any proper part of a linked region. Outside that part the colours stay fixed. -/
theorem greedy_extend (hT : T ⊆ A.pts) (hconn : A.Linked T) (hc : A.Good c (A.pts \ T))
    (hR : R ⊂ T) : ∃ d, A.Good d ((A.pts \ T) ∪ R) ∧ ∀ z ∉ R, d z = c z := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases hn : R.Nonempty
    · obtain ⟨x, hx, y, hy, j, hj, hxj, hyj⟩ := hconn R hR hn
      obtain ⟨d, hd, he⟩ := ih (R.erase x) (erase_ssubset hx)
        ⟨(erase_subset x R).trans hR.1, fun sub => hR.2 (sub.trans (erase_subset x R))⟩
      obtain ⟨a, ha⟩ := A.law_spare d (hT (hR.1 hx)) (j := j) (mem_filter.mpr ⟨hj,hxj⟩)
      have eq : (A.pts \ T) ∪ R = insert x ((A.pts \ T) ∪ R.erase x) := by
        ext z
        by_cases h : z = x <;> simp [h,hx]
      refine ⟨Function.update d x a, ?_, ?_⟩
      · rw [eq]
        apply A.law_adjoin hd
        intro k hk hxk hs
        apply ha k (mem_filter.mpr ⟨hk,hxk⟩)
        rintro rfl
        rw [← eq] at hs
        exact (mem_union.mp (hs hyj)).elim
          (fun h => (mem_sdiff.mp h).2 (mem_sdiff.mp hy).1) (mem_sdiff.mp hy).2
      intro z hz
      have hzx : z ≠ x := fun e => hz (e.symm ▸ hx)
      rw [Function.update_of_ne hzx]
      exact he z fun h => hz (mem_erase.mp h).2
    rw [not_nonempty_iff_eq_empty.mp hn, union_empty]
    exact ⟨c,hc,fun _ _ => rfl⟩

theorem good_outside (hT : T ⊆ A.pts) (hne : T.Nonempty) (hconn : A.Linked A.pts) :
    ∃ c, A.Good c (A.pts \ T) := by
  have hs : A.pts \ T ⊂ A.pts := by
    obtain ⟨x,hx⟩ := hne
    exact ⟨sdiff_subset, fun h => (mem_sdiff.mp (h (hT hx))).2 hx⟩
  have hc : A.Good (fun _ => 0) (A.pts \ A.pts) := by
    rw [sdiff_self, bot_eq_empty]
    intro j hj h
    have hn := (A.small j hj).1.trans (card_le_card h)
    rw [card_empty] at hn
    omega
  obtain ⟨c,h,_⟩ := A.greedy_extend (Subset.refl _) hconn hc hs
  exact ⟨c,by simpa only [sdiff_self,bot_eq_empty,empty_union] using h⟩

/-- The slope of the forbidden colour at another variable on the row,
as a function of the colour at x. -/
private def lawSlope (x : X) (j : J) : Ink :=
  if x ∈ A.line j then if A.isM j then 1 else -1 else 0

private theorem law_affine (c : X → Ink) (t : Ink) (hxy : x ≠ y)
    (hj : j ∈ A.rows) (hy : y ∈ A.line j) :
    A.lawBan (Function.update c x (c x + t)) y j =
      A.lawBan c y j + A.lawSlope x j * t := by
  unfold lawBan lawSlope
  rw [Function.update_of_ne hxy.symm]
  by_cases hx : x ∈ A.line j
  · rw [ite_eq_left hx,A.law_value_change c _ hx,A.sign j hj x hx y hy hxy]
    have hw := A.unit j hj x hx
    split <;> field_simp <;> ring
  have he (z : X) (hz : z ∈ A.line j) : z ≠ x := fun e => hx (e ▸ hz)
  rw [ite_eq_right hx,zero_mul,add_zero,A.law_value_congr (c := c)
    fun z hz => Function.update_of_ne (he z hz) _ _]

private theorem law_align (c : X → Ink) (hxy : x ≠ y)
    (hj : j ∈ A.rows) (hyj : y ∈ A.line j) (hk : k ∈ A.rows) (hyk : y ∈ A.line k)
    (hne : A.lawSlope x j ≠ A.lawSlope x k) :
    ∃ a, A.lawBan (Function.update c x a) y j = A.lawBan (Function.update c x a) y k := by
  let t := (A.lawBan c y k - A.lawBan c y j) / (A.lawSlope x j - A.lawSlope x k)
  have he : (A.lawSlope x j - A.lawSlope x k) * t = A.lawBan c y k - A.lawBan c y j :=
    mul_div_cancel₀ _ (sub_ne_zero.mpr hne)
  refine ⟨c x + t, ?_⟩
  rw [A.law_affine c t hxy hj hyj, A.law_affine c t hxy hk hyk]
  linear_combination he

private theorem law_pair_ends (h : A.PairAt T j x y) : x ∈ A.line j ∧ y ∈ A.line j := by
  have hs : ({x,y} : Finset X) ⊆ A.line j := by
    rw [← h.2.2]
    exact inter_subset_left
  exact ⟨hs (by simp), hs (by simp)⟩

private theorem law_mate (hx : x ∈ T) (hj : A.PairAt T j x y)
    (alt : (∃ k, A.Alone T k y) ∨ (∃ k, A.PairAt T k x y ∧ A.isM j ≠ A.isM k)) :
    ∃ k ∈ A.rows, y ∈ A.line k ∧ A.line k ∩ T ⊆ {x,y} ∧ A.lawSlope x j ≠ A.lawSlope x k := by
  have hxj := (A.law_pair_ends hj).1
  rcases alt with ⟨k,hk,eq⟩ | ⟨k,hk,hm⟩
  · have hxk : x ∉ A.line k := by
      intro h
      have e := mem_inter.mpr ⟨h,hx⟩
      rw [eq,mem_singleton] at e
      exact hj.2.1 e
    have hyk : y ∈ A.line k ∩ T := by simp [eq]
    refine ⟨k, hk, (mem_inter.mp hyk).1, by simp [eq], ?_⟩
    rw [lawSlope, ite_eq_left hxj, lawSlope, ite_eq_right hxk]
    split <;> decide
  have hk' := A.law_pair_ends hk
  refine ⟨k, hk.1, hk'.2, hk.2.2.subset, ?_⟩
  rw [lawSlope, ite_eq_left hxj, lawSlope, ite_eq_left hk'.1]
  exact (show ∀ b d : Bool, b ≠ d → (if b then (1 : Ink) else -1) ≠
    (if d then (1 : Ink) else -1) by decide) _ _ hm

private theorem law_start (a : Ink) (hc : A.Good c (A.pts \ T)) (hT : T ⊆ A.pts)
    (hx : x ∈ T) (hf : A.Free T x) :
    A.Good (Function.update c x a) (A.pts \ T.erase x) := by
  have eq : A.pts \ T.erase x = insert x (A.pts \ T) := by
    ext z
    by_cases h : z = x <;> simp [h,hT hx]
  rw [eq]
  apply A.law_adjoin hc
  intro i hi hxi hs
  exfalso
  apply hf i
  refine ⟨hi, ?_⟩
  ext z
  rw [mem_inter, mem_singleton]
  constructor
  · rintro ⟨hz,ht⟩
    exact (mem_insert.mp (hs hz)).resolve_right (fun hd => (mem_sdiff.mp hd).2 ht)
  rintro rfl
  exact ⟨hxi,hx⟩

private theorem law_preserve {d : X → Ink} (he : ∀ z ∉ (T.erase x).erase y, d z = c z)
    (h : A.line j ∩ T ⊆ {x,y}) : A.lawBan d y j = A.lawBan c y j := by
  have eq : A.value d j = A.value c j := by
    apply A.law_value_congr
    intro z hz
    apply he
    intro h'
    obtain ⟨ne1, h'⟩ := mem_erase.mp h'
    obtain ⟨ne2, hzT⟩ := mem_erase.mp h'
    simpa [ne1, ne2] using h (mem_inter.mpr ⟨hz,hzT⟩)
  rw [lawBan, lawBan, eq, he y (by simp)]

private theorem law_erase (hT : T ⊆ A.pts) (hy : y ∈ T) :
    (A.pts \ T) ∪ T.erase y = A.pts.erase y := by
  ext z
  by_cases h : z ∈ T
  · simp [h,hT h]
  have hyz : z ≠ y := fun e => h (e.symm ▸ hy)
  simp [h,hyz]

private theorem law_last (hy : y ∈ A.pts) (hc : A.Good c (A.pts.erase y))
    (hj : j ∈ A.touch y) (hk : k ∈ A.touch y) (hjk : j ≠ k)
    (he : A.lawBan c y j = A.lawBan c y k) : A.Solves := by
  obtain ⟨a,ha⟩ := A.law_spare c hy hj
  refine ⟨Function.update c y a, ?_⟩
  rw [← insert_erase hy]
  apply A.law_adjoin hc
  intro i hi hyi _
  by_cases h : i = j
  · rw [h,he]
    exact ha k hk hjk.symm
  exact ha i (mem_filter.mpr ⟨hi,hyi⟩) h

theorem solves_of_break (hconn : A.Linked A.pts) (hT : T ⊆ A.pts)
    (herase : ∀ x ∈ T, A.Linked (T.erase x)) (hb : A.Break T) : A.Solves := by
  obtain ⟨x,hx,y,hy,hf,j,hj,alt⟩ := hb
  obtain ⟨c,hc⟩ := A.good_outside hT ⟨x,hx⟩ hconn
  have hyj := (A.law_pair_ends hj).2
  obtain ⟨k,hk,hyk,subk,hne⟩ := A.law_mate hx hj alt
  obtain ⟨a,ha⟩ := A.law_align c hj.2.1 hj.1 hyj hk hyk hne
  have sub := (erase_subset x T).trans hT
  have hy' := mem_erase.mpr ⟨hj.2.1.symm,hy⟩
  obtain ⟨d,hd,he⟩ := A.greedy_extend sub (herase x hx) (A.law_start a hc hT hx hf)
    (erase_ssubset hy')
  rw [A.law_erase sub hy'] at hd
  apply A.law_last (hT hy) hd (j := j) (k := k) (mem_filter.mpr ⟨hj.1,hyj⟩)
    (mem_filter.mpr ⟨hk,hyk⟩) (fun eq => hne (congrArg (A.lawSlope x) eq))
  rw [A.law_preserve he hj.2.2.subset, A.law_preserve he subk, ha]

end Chroma.Law.Net
end

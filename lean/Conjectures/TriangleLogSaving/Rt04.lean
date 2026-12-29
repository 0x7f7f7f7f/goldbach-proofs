import Mathlib
import Conjectures.TriangleLogSaving.Rq10.Yes
import Conjectures.TriangleLogSaving.Rq10.No

/- RT04. The RQ10 certificates for all 2380 four-subsets of the 17 rows
   are imported unchanged. We turn the 210 rejections into a graph on
   the 17 rows and classify its complete bipartite subgraphs. The final
   transition to the original arithmetic definitions follows RQ10. -/

/- The rejected masks come from the verified RQ10 catalogue. For a cover we
   only need its projection onto pairs of rows. Each neighbourhood below
   consists of the rows which never occur together with the given row. -/
namespace RT04
open Finset RQTenData

def left : Finset ℕ := {144,161}
def right : Finset ℕ := {109,151,154}
def isolated : Finset ℕ := {7,112,116,135,157,168,170,171}

def adj (x : ℕ) : Finset ℕ :=
  if x = 109 then {117,144,151,161}
  else if x = 117 then {109}
  else if x = 126 then {151}
  else if x = 144 then right
  else if x = 149 then {151}
  else if x = 151 then {109,126,144,149,161,162}
  else if x = 154 then left
  else if x = 161 then right
  else if x = 162 then {151}
  else ∅

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma sizes : ∀ m ∈ denied10, (pick m).card = 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma projection : ∀ x ∈ cols, ∀ y ∈ cols, y ∈ adj x ↔
    ∀ m ∈ denied10, ¬ (m.testBit (column x) = true ∧ m.testBit (column y) = true) := by
  decide +kernel

lemma unpaired : ∀ x ∈ isolated, adj x = ∅ := by decide +kernel

lemma rectangle : ∀ x ∈ left, ∀ y ∈ right, y ∈ adj x := by decide +kernel

lemma separate : Disjoint left right := by decide +kernel

lemma leftSize : left.card = 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma intersections : ∀ x ∈ cols, ∀ z ∈ cols, x ≠ z → 2 ≤ (adj x ∩ adj z).card →
    (x ∈ left ∧ adj x ∩ adj z ⊆ right) ∨
    (x ∈ right ∧ adj x ∩ adj z ⊆ left) := by decide +kernel

end RT04

namespace RT04
open Finset RQTenData

def cover (W : Finset (Finset ℕ)) (M N : Finset ℕ) : Prop :=
  ∀ J ∈ W, J ∩ M = ∅ ∨ J ∩ N = ∅

def fits (M N : Finset ℕ) : Prop := ∀ x ∈ M, ∀ y ∈ N, y ∈ adj x

def pattern (M N : Finset ℕ) : Prop := M = left ∧ N ⊆ right

variable {W : Finset (Finset ℕ)} {M N : Finset ℕ}

lemma exchange (h : cover W M N) : cover W N M :=
  fun J hj => (h J hj).symm

lemma criterion
    (spec : ∀ J, J ∈ W ↔ ∃ m ∈ denied10, J = pick m)
    (hm : M ⊆ cols) (hn : N ⊆ cols) :
    cover W M N ↔ fits M N := by
  constructor
  · intro h x hx y hy
    refine (projection x (hm hx) y (hn hy)).mpr ?_
    rintro m hmem ⟨bx, by'⟩
    have px : x ∈ pick m ∩ M := mem_inter.mpr ⟨mem_filter.mpr ⟨hm hx, bx⟩, hx⟩
    have py : y ∈ pick m ∩ N := mem_inter.mpr ⟨mem_filter.mpr ⟨hn hy, by'⟩, hy⟩
    rcases h (pick m) ((spec _).mpr ⟨m,hmem,rfl⟩) with e|e
    · exact (show (pick m ∩ M).Nonempty from ⟨x,px⟩).ne_empty e
    · exact (show (pick m ∩ N).Nonempty from ⟨y,py⟩).ne_empty e
  · intro h J hj
    obtain ⟨m,hmem,rfl⟩ := (spec J).mp hj
    by_cases e : pick m ∩ M = ∅
    · exact Or.inl e
    right
    by_contra f
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr e
    obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr f
    obtain ⟨px,hxm⟩ := mem_inter.mp hx
    obtain ⟨py,hyn⟩ := mem_inter.mp hy
    exact (projection x (hm hxm) y (hn hyn)).mp (h x hxm y hyn) m hmem
      ⟨(mem_filter.mp px).2, (mem_filter.mp py).2⟩

lemma avoids (h : fits M N) (hn : N.Nonempty) : ∀ x ∈ M, x ∉ isolated := by
  obtain ⟨y,hy⟩ := hn
  intro x hx hi
  have he := h x hx y hy
  rw [unpaired x hi] at he
  exact notMem_empty y he

/- In a rectangle with both sides nontrivial, every two vertices on one
   side have at least two common neighbours. The intersection table then
   determines the side of any particular vertex. -/
lemma side (hm : M ⊆ cols) (hm' : 2 ≤ M.card) (hn' : 2 ≤ N.card)
    (h : fits M N) (x : ℕ) (hx : x ∈ M) :
    (x ∈ left ∧ N ⊆ right) ∨ (x ∈ right ∧ N ⊆ left) := by
  obtain ⟨z,hz,hne⟩ := exists_mem_ne hm' x
  have sub : N ⊆ adj x ∩ adj z := fun y hy =>
    mem_inter.mpr ⟨h x hx y hy, h z hz y hy⟩
  rcases intersections x (hm hx) z (hm hz) (Ne.symm hne)
      (hn'.trans (card_le_card sub)) with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨a,Subset.trans sub b⟩
  · exact Or.inr ⟨a,Subset.trans sub b⟩

lemma classify (hm : M ⊆ cols) (hn : N ⊆ cols) (hm' : 2 ≤ M.card) (hn' : 2 ≤ N.card)
    (h : fits M N) (h' : fits N M) : pattern M N ∨ pattern N M := by
  obtain ⟨x,hx,_⟩ := one_lt_card.mp (show 1 < M.card from hm')
  obtain ⟨y,hy,_⟩ := one_lt_card.mp (show 1 < N.card from hn')
  rcases side hm hm' hn' h x hx with ⟨xl,nr⟩|⟨xr,nl⟩ <;>
    rcases side hn hn' hm' h' y hy with ⟨yl,mr⟩|⟨yr,ml⟩
  · exact False.elim (disjoint_left.mp separate xl (mr hx))
  · exact Or.inl ⟨eq_of_subset_of_card_le ml (leftSize.le.trans hm'), nr⟩
  · exact Or.inr ⟨eq_of_subset_of_card_le nl (leftSize.le.trans hn'), mr⟩
  · exact False.elim (disjoint_left.mp separate (ml hx) xr)

lemma sufficesFor (p : pattern M N) : fits M N := by
  obtain ⟨rfl,ns⟩ := p
  exact fun x hx y hy => rectangle x hx y (ns hy)

theorem solve (spec : ∀ J, J ∈ W ↔ ∃ m ∈ denied10, J = pick m) :
    ∀ M ∈ cols.powerset, ∀ N ∈ cols.powerset, M.Nonempty → N.Nonempty →
    (cover W M N → (M ∪ N) ∩ isolated = ∅ ∧ min M.card N.card ≤ 2) ∧
    (2 ≤ M.card → 2 ≤ N.card → (cover W M N ↔ pattern M N ∨ pattern N M)) := by
  intro M hM N hN m n
  have hm := mem_powerset.mp hM
  have hn := mem_powerset.mp hN
  have a := criterion spec hm hn
  have b := criterion spec hn hm
  have necessary (h : cover W M N) (u : 2 ≤ M.card) (v : 2 ≤ N.card) :=
    classify hm hn u v (a.mp h) (b.mp (exchange h))
  constructor
  · intro h
    constructor
    · apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hu,hz⟩ := mem_inter.mp hx
      rcases mem_union.mp hu with hxm | hxn
      · exact avoids (a.mp h) n x hxm hz
      · exact avoids (b.mp (exchange h)) m x hxn hz
    · by_cases u : 2 ≤ M.card
      · by_cases v : 2 ≤ N.card
        · rcases necessary h u v with ⟨rfl,_⟩ | ⟨rfl,_⟩
          · exact (min_le_left _ _).trans leftSize.le
          · exact (min_le_right _ _).trans leftSize.le
        exact (min_le_right _ _).trans (le_of_not_ge v)
      exact (min_le_left _ _).trans (le_of_not_ge u)
  · intro u v
    refine ⟨fun h => necessary h u v, ?_⟩
    rintro (p|p)
    · exact a.mpr (sufficesFor p)
    · exact exchange (b.mpr (sufficesFor p))
end RT04

namespace RT04
open Finset RQTenData

/- Transfer the verified yes/no tests to an explicit description of the
   whole family. This uses every four-row test, including those for which
   the catalogue supplies a positive witness. -/
open scoped Classical in
lemma family (can : Finset ℕ → Prop)
    (yes : ∀ i ∈ range 553, ∀ J ⊆ pick (width10.get i), can J)
    (no : ∀ m ∈ denied10, ¬can (pick m)) :
    ∀ J, J ∈ (cols.powerset.filter fun S => S.card = 4 ∧ ¬can S) ↔
      ∃ m ∈ denied10, J = pick m := by
  have total : cols.card.choose 4 = 2380 := by decide +kernel
  have checked := (indexed_spec cat10_4OK total can yes no).1
  intro J
  constructor
  · intro hj
    obtain ⟨hs,h4,hno⟩ := mem_filter.mp hj
    have row4 : J ∈ powersetCard 4 cols := mem_powersetCard.mpr ⟨mem_powerset.mp hs,h4⟩
    have hf : J ∈ failures cat10_4 2380 :=
      Classical.byContradiction fun hn => hno ((checked J row4).mpr hn)
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hf
    obtain ⟨hr,hbig⟩ := mem_filter.mp hj'
    have step := (cat10_4OK j hr).2.2.2
    rw [ite_eq_right (Nat.not_lt.mpr hbig)] at step
    exact ⟨keyAt cat10_4 j,step,rfl⟩
  · rintro ⟨m,hm,rfl⟩
    exact mem_filter.mpr ⟨mem_powerset.mpr (pick_subset m),sizes m hm,no m hm⟩
end RT04

theorem Conjectures.TriangleLogSaving.Rt04 : (open scoped Classical in
let D := Finset.range 171
let I := Finset.range 175
let tape : ℕ := 49015477768323113037693431032479005366124546488577395532876866348182464089039892595634842680280456982072754497318181909695750610079724134915354948163829532967745915050510842869726299290518533365589265300354211524454307310412393239900248180570514643611325489151810015883347030248500034381248294938729835242182588619059866131673238148097360387487502582612979532269689901445553443169542043022117901614751132132493125466845788887399511230601498184568777859750881213485856592474608501633625485228719414083440115436977579640326321494625918691237169599324710576970910273521141340719057952938950464220245381880281372963860378160127726537233278582462540746316742927158572723518895096552697698984448066712353835570223812906106062401658168667651565629802856289892297391463259252623660759903182556905994707792936486988670832773634536161387453685001641152430103220422584823323835646471361720555687579504353550339075486133416757658620240375444484998672181844816852006535340410213566680241949239509245611734664268804348213037404343543608399288780454690908191090478877558691537310894578288322389629697322243650589806613317417973143064925650735492051539679600300794962469745327021774626811428159978185390114648459989788486820435941566497625308872478569682427091985066199677960102444587830029526078755607871530787912864607162261788417906511078240990695986085596530032454461470994939990341044326548568896570608142867752363420406829903970240591044075051346174843115465880682404773750068125368960442384644740859679148278712220428463100108288505912877638696183018802098807696087702665099015325252587936763943299265989261828902417865471654713757508097605319340369557186426926340798012753801217482442877619322060201653753693832117947791150334842098355765649714171829024854305798083270641584542310395878760834410419945150637587394844646880894047082852649309727143174382492571785119220380713959502828353128239718735327009650928234998024649936136929244103171122988291859233181782788264192205528232027057343713599704862892659284270616566606125773745061690379077536847411315944883050841975432960169159053083159265780186872858672333772838893116820206622452277340912123097444027017050301849502579282981455506842345988563828517157844327641633394527283868732259092863458705405299932015267924257618168771517283272238507048051425968028986654822073627321269687984833499359813993254954245647387169886618913776851544176151971009382634108601265498827568863319676399621559986596268710162343725661022325307084552
let row := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let rows := fun N : ℕ => (Finset.range N).filter fun q =>
  N < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (N-q) ∧ Odd (N-q)
let nonres := fun q p : ℕ => ¬ ∃ x : ℕ, x < q ∧ (x*x) % q = p % q
let bit := fun q j : ℕ => if nonres q (Nat.nth Nat.Prime j) then (1:ℕ) else 0
let Q := rows 16814
let cut := fun V : Finset ℕ => Q.filter fun q => Odd (∑ j ∈ V, bit q j)
let bij := fun f : ℕ → ℕ => D.image f = Q ∧ Set.InjOn f (↑D : Set ℕ)
let matchRow := fun (f : ℕ → ℕ) (i : ℕ) (V : Finset ℕ) =>
  cut V = (row i).image f ∨ cut V = Q \ (row i).image f
let masks := (Finset.range 169).powerset
let valid := fun (f : ℕ → ℕ) (m : ℕ → Finset ℕ) => bij f ∧
  (∀ i ∈ I, m i ∈ masks ∧ matchRow f i (m i)) ∧ (I.image m).card = 175
let E := I.filter fun i => (row i).card = 2
let U := E.biUnion row
let short := fun (f : ℕ → ℕ) (J : Finset ℕ) =>
  ∃ m, valid f m ∧ ∀ i ∈ J, (m i).card ≤ 73
let B := I.filter fun i => (row i \ U).card ≤ 2
let T := I.filter fun i => (row i \ U).card = 3
let packed : ℕ := 7084036123302300199217467688750299621093086587221592295488588962438471911243944494557113350746604108913251001119540558692831657928660264031627775682935576710362137279042297399664605297906912824965438716144395800827974809144090878283446425779435717489869428572225403385067485048612552874925165518356064338890273450963685193783767131644532866775058604274421049352050048876444986508785887063382924496743124690580449462670817080485087341943665266896873898030224343112123720811818786332493305436590083285316298472774978943545805766151012477471243461424118780657221649671497694857818282549415405155559789707316831340477326163259987085292216115834323263425165291908261433225629797202791408007988135045876383013073318304768713480011038188316315299564980207333237103080237146351349
let f₀ := fun x : ℕ => (packed / 2^(15*x)) % 32768
let nbr := fun x : ℕ => U.filter fun y => x ≠ y ∧ ∃ i ∈ E, x ∈ row i ∧ y ∈ row i
let turn := fun f g : ℕ → ℕ => ∀ x ∈ U, (nbr x).card = 2 →
  g x = f x ∧ (nbr x).image g = (nbr x).image f
let can := fun (f : ℕ → ℕ) (J : Finset ℕ) =>
  ∃ g : ℕ → ℕ, turn f g ∧ short g (B ∪ J)
let τ := Equiv.swap (22 : ℕ) 83 * Equiv.swap (24 : ℕ) 87 * Equiv.swap (29 : ℕ) 93
let h := fun x => f₀ (τ x)
let W := T.powerset.filter fun (J : Finset ℕ) => J.card = 4 ∧ ¬ can h J
let cover := fun M N : Finset ℕ => ∀ J ∈ W, J ∩ M = ∅ ∨ J ∩ N = ∅
let pattern := fun M N : Finset ℕ => M = {144, 161} ∧ N ⊆ {109, 151, 154}
let Z : Finset ℕ := {7, 112, 116, 135, 157, 168, 170, 171}
∀ M ∈ T.powerset, ∀ N ∈ T.powerset, M.Nonempty → N.Nonempty →
  (cover M N → (M ∪ N) ∩ Z = ∅ ∧ min M.card N.card ≤ 2) ∧
  (2 ≤ M.card → 2 ≤ N.card → (cover M N ↔ pattern M N ∨ pattern N M))) := by
  classical
  intro D I tape row rows nonres bit
  have hbit : bit = PhaseRows.bit := by
    funext q j
    simp only [bit, nonres, PhaseRows.bit, ite_not]
  rw [hbit]
  intro Q cut bij matchRow masks valid E U short B T packed f₀ nbr turn can τ h W cover pattern Z
  have ht : T = RQTenData.cols := RQTenPub.trio_eq
  have hc (J : Finset ℕ) : can h J ↔ RQTenData.Can true J := by
    change (∃ g : ℕ → ℕ, RQTenData.turn (RQTenData.sourceF true) g ∧
        RQTenPub.short g (RQTenPub.B ∪ J)) ↔ _
    rw [RQTenPub.cheap_eq]
    rfl
  have hw : ∀ J, J ∈ W ↔ ∃ m ∈ RQTenData.denied10, J = RQTenData.pick m := by
    intro J
    have he := RT04.family (RQTenData.Can true) RQTenData.positive10 RQTenData.negative10 J
    refine Iff.trans ?_ he
    unfold W
    rw [Finset.mem_filter, Finset.mem_filter, ht, hc]
  intro M hM N hN m n
  rw [ht] at hM hN
  exact RT04.solve hw M hM N hN m n

import Mathlib
import Conjectures.TriangleLogSaving.Rt06.Archive
import Conjectures.TriangleLogSaving.Rt06.Palette

noncomputable section
namespace RT6
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma includes (e : Exchange) (he : e ∈ possible) (h : RGTwo.code e.1.1 = RGTwo.code e.2.1) :
    e ∈ catalog.map Prod.fst := by
  have test : ∀ a ∈ possible,
      (if RGTwo.code a.1.1 = RGTwo.code a.2.1 then (catalog.map Prod.fst).contains a else true) = true := by
    decide +kernel
  have hh := test e he
  rw [if_pos h] at hh
  exact List.contains_iff_mem.mp hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma routes : ∀ d ∈ catalog,
    d.1.1 ∈ paths ∧ d.1.2 ∈ paths ∧ d.1.1.1 < d.1.2.1 := by decide +kernel

lemma locate {e : Exchange} (he : e ∈ possible) {J : Finset ℕ} (h : attempt e J) :
    ∃ d ∈ catalog, d.1 = e := by
  obtain ⟨g,ht,hs⟩ := h
  exact List.mem_map.mp (includes e he (colors he ht hs))

def observed (use : Entry → Bool) : Finset Exchange :=
  ((catalog.filter use).map Prod.fst).toFinset

def allKeys : Entry → Bool := fun _ => true
def leftKeys : Entry → Bool := fun d => d.2.1
def rightKeys : Entry → Bool := fun d => d.2.2

open scoped Classical in
lemma recognize (use : Entry → Bool) (k : ℕ)
    (classify : ∀ d ∈ catalog, attempt d.1 (rowsOf k) ↔ use d = true) :
    (possible.filter fun e => attempt e (rowsOf k)) = observed use := by
  ext e
  rw [mem_filter,observed,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨he,h⟩
    obtain ⟨d,hd,rfl⟩ := locate he h
    exact ⟨d,List.mem_filter.mpr ⟨hd,(classify d hd).mp h⟩,rfl⟩
  rintro ⟨d,hd,rfl⟩
  obtain ⟨hd,ok⟩ := List.mem_filter.mp hd
  obtain ⟨ha,hb,hc⟩ := routes d hd
  exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hc⟩,(classify d hd).mpr ok⟩

lemma excluded : ¬ ∃ e ∈ possible, attempt e (rowsOf 3) := by
  rintro ⟨e,he,h⟩
  obtain ⟨d,hd,rfl⟩ := locate he h
  exact (covered d hd).2.2.2 h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma totals :
    (observed allKeys).card = 204 ∧ (observed leftKeys).card = 180 ∧
    (observed rightKeys).card = 150 ∧
    (observed leftKeys ∩ observed rightKeys).card = 149 ∧
    observed rightKeys \ observed leftKeys = {((14,16,19),(74,78,79))} := by
  decide +kernel

open scoped Classical in
def paper (E B C : Finset ℕ) : Prop :=
  let legal := possible.filter fun p => attempt p E
  let left := possible.filter fun p => attempt p B
  let right := possible.filter fun p => attempt p C
  legal.card = 204 ∧ left.card = 180 ∧ right.card = 150 ∧
    (left ∩ right).card = 149 ∧ right \ left = {((14,16,19),(74,78,79))} ∧
    ¬ ∃ e ∈ possible, attempt e (B ∪ C)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
lemma solved : paper (rowsOf 0) (rowsOf 1) (rowsOf 2) := by
  have a := recognize allKeys 0 (fun d hd => ⟨fun _ => rfl,fun _ => (covered d hd).1⟩)
  have b := recognize leftKeys 1 (fun d hd => (covered d hd).2.1)
  have c := recognize rightKeys 2 (fun d hd => (covered d hd).2.2.1)
  simp only [paper,a,b,c]
  obtain ⟨l,m,n,p,q⟩ := totals
  exact ⟨l,m,n,p,q,excluded⟩

end RT6
end

theorem Conjectures.TriangleLogSaving.Rt06 : (open scoped Classical in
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
let P : Finset (ℕ × ℕ × ℕ) := {(0, 1, 2), (3, 8, 17), (25, 28, 31), (32, 40, 48), (49, 51, 64), (69, 73, 76), (77, 81, 84), (85, 90, 95), (98, 105, 108), (110, 113, 115), (116, 120, 124), (126, 127, 129), (130, 134, 138), (139, 140, 147), (149, 151, 154), (163, 166, 169), (5, 11, 12), (14, 16, 19), (26, 27, 33), (36, 38, 39), (41, 45, 46), (54, 55, 61), (65, 67, 72), (74, 78, 79), (4, 7, 9), (10, 13, 15), (21, 23, 30), (42, 44, 57), (58, 59, 60), (63, 71, 80), (86, 88, 91), (92, 96, 101), (6, 18, 20), (22, 24, 29), (34, 35, 37), (43, 47, 50), (52, 53, 56), (62, 66, 68), (70, 75, 82), (83, 87, 93)}
let pairs := (P ×ˢ P).filter fun p => p.1.1 < p.2.1
let exch := fun (p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) =>
  Equiv.swap p.1.1 p.2.1 * Equiv.swap p.1.2.1 p.2.2.1 * Equiv.swap p.1.2.2 p.2.2.2
let trial := fun p (J : Finset ℕ) =>
  ∃ g : ℕ → ℕ, turn (fun x => f₀ (exch p x)) g ∧ short g J
let X := (I.filter (fun i => (row i \ U).card = 1 ∨ (row i \ U).card = 3)).biUnion
  (fun i => row i \ U)
let C := (B ∪ T).filter fun i => row i \ U ⊆ X
let legal := pairs.filter fun p => trial p E
let left := pairs.filter fun p => trial p B
let right := pairs.filter fun p => trial p C
legal.card = 204 ∧ left.card = 180 ∧ right.card = 150 ∧
  (left ∩ right).card = 149 ∧ right \ left = {((14, 16, 19), (74, 78, 79))} ∧
  ¬ ∃ p ∈ pairs, trial p (B ∪ C)) := by
  classical
  intro D I tape row rows nonres bit
  have eqBit : bit = PhaseRows.bit := by
    funext q j
    simp only [bit,nonres,PhaseRows.bit,ite_not]
  rw [eqBit]
  change RT6.paper RQTenPub.E RQTenPub.B RT6.goalRows
  rw [RQTenPub.edge_eq,RQTenPub.cheap_eq,RT6.goal_eq]
  exact RT6.solved

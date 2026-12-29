import Mathlib
import Conjectures.TriangleLogSaving.Rt02.Pos
import Conjectures.TriangleLogSaving.Rt02.Combine

/- RT02. A local relaxation removes one length bound and leaves all 175
   encoding requirements intact. The positive certificates give a separate
   permutation for each required combination of a row and a rejected set.
   The negative certificates exclude all other base rows and three further
   tests on sets avoiding the exchange. RQ10 supplies the initial catalogue. -/

open RTTwoSets

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in

theorem Conjectures.TriangleLogSaving.Rt02 : (open scoped Classical in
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
let relax := fun (i : ℕ) (J : Finset ℕ) =>
  ∃ g : ℕ → ℕ, turn h g ∧ short g (B.erase i ∪ J)
let P := (B \ E).filter fun i => ∀ J ∈ W, relax i J
let M : Finset ℕ := {22, 24, 29, 83, 87, 93}
let K := (B \ E).filter fun i => (row i ∩ M).Nonempty
let W' := W.filter fun J => ∀ i ∈ J, row i ∩ M = ∅
P = {0, 10, 11, 27, 108, 113, 115, 124, 125, 131, 137, 148, 174} ∧
  P ∩ K = {125} ∧ W'.card = 51 ∧ (W'.filter fun J => ∀ i ∈ K, relax i J).card = 48) := by
  classical
  intro D I tape row rows nonres bit
  have hbit : bit = PhaseRows.bit := by
    funext q j
    simp only [bit, nonres, PhaseRows.bit, ite_not]
  rw [hbit]
  intro Q cut bij matchRow masks valid E U short B T packed f₀ nbr turn can τ h W relax P M K W'
  have ht : T = RQTenData.cols := RQTenPub.trio_eq
  have hc (J : Finset ℕ) : can h J ↔ RQTenData.Can true J := by
    change (∃ g : ℕ → ℕ, RQTenData.turn (RQTenData.sourceF true) g ∧
        RQTenPub.short g (RQTenPub.B ∪ J)) ↔ _
    rw [RQTenPub.cheap_eq]
    rfl
  have hw : ∀ J, J ∈ W ↔ ∃ m ∈ RQTenData.denied10, J = RQTenData.pick m := by
    intro J
    have he := family (RQTenData.Can true) RQTenData.positive10 RQTenData.negative10 J
    refine Iff.trans ?_ he
    unfold W
    rw [Finset.mem_filter, Finset.mem_filter, ht, hc]
  have hr : relax = RTTwoPos.Relax := by
    funext i J
    change (∃ g : ℕ → ℕ, RQTenData.turn (RQTenData.sourceF true) g ∧
        RQTenPub.short g (RQTenPub.B.erase i ∪ J)) = _
    rw [RQTenPub.cheap_eq]
    rfl
  have hb : B \ E = baseRows := by
    change RQTenPub.B \ RQTenPub.E = _
    rw [RQTenPub.cheap_eq, RQTenPub.edge_eq]
    rfl
  have hp : P = RTTwoPos.rows := by
    unfold P
    rw [hb,hr]
    exact row_eq RTTwoPos.full hw
  have hrow : row = RQTenPub.tab := RQTenPub.full
  have hk : K = special := by
    unfold K
    rw [hb,hrow]
    exact touching_eq
  have hwhite : W' = images white := by
    unfold W'
    rw [hrow]
    exact keep_white hw
  rw [hp,hk,hwhite,hr]
  refine ⟨rfl,only_one,counts.1,?_⟩
  rw [survivors RTTwoPos.full RTTwoPos.partial_rows]
  exact counts.2

import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 21+1i, 21+2i, 21+3i, 21+4i, 21+5i, 21+6i, 21+7i, 21+8i, 21+9i, 21+10i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g21_1 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 43420090939⟩,
  ⟨37, 31, 10, 38836324496⟩,
  ⟨61, 11, 9, 1063567616133453526⟩,
  ⟨61, 50, 9, 594483983952249920⟩,
  ⟨73, 27, 9, 643240874749110788352⟩,
  ⟨73, 46, 9, 5018602448409779529758⟩,
  ⟨97, 22, 9, 14856575004485752871897586482⟩,
  ⟨97, 75, 9, 85041967743663665161590943933⟩,
  ⟨109, 33, 8, 21391924433254921290867094802593⟩,
  ⟨109, 76, 8, 49557337521901917381752095116168⟩,
  ⟨157, 28, 8, 140574293957344065062580285532957594383249622793⟩,
  ⟨157, 129, 8, 5981358703418089773193257031228206795587062801⟩,
  ⟨181, 19, 8, 440520138624274294130209803831965941829581617350449425⟩,
  ⟨181, 162, 8, 230685371282242289093911900229268861721979977616991310⟩,
  ⟨193, 81, 8, 3931623597726959089833654126670713331494736167509509080230⟩,
  ⟨193, 112, 8, 8049229855567584621566459975318840743902224382968324989093⟩,
  ⟨229, 107, 7, 337145176632202290559765790544605281221327796597225623657547735044247⟩,
  ⟨229, 122, 7, 240997411308985719730013489070059617963365260921707319428360339503429⟩,
  ⟨241, 64, 7, 745406053718900337444884468357673424840305946686111007766239405209128467⟩]

def l21_1 : List (Nat × Nat) := []

theorem a21_1 : (g21_1).all (G33.approved 21 1 11) = true := by decide +kernel

theorem s21_1_0 : G33.spanB (G33.checked g21_1 l21_1) 0 128 = true := by decide +kernel

theorem s21_1_128 : G33.spanB (G33.checked g21_1 l21_1) 128 128 = true := by decide +kernel

theorem s21_1_256 : G33.spanB (G33.checked g21_1 l21_1) 256 128 = true := by decide +kernel

theorem s21_1_384 : G33.spanB (G33.checked g21_1 l21_1) 384 128 = true := by decide +kernel

theorem s21_1_512 : G33.spanB (G33.checked g21_1 l21_1) 512 128 = true := by decide +kernel

theorem s21_1_640 : G33.spanB (G33.checked g21_1 l21_1) 640 128 = true := by decide +kernel

theorem s21_1_768 : G33.spanB (G33.checked g21_1 l21_1) 768 128 = true := by decide +kernel

theorem s21_1_896 : G33.spanB (G33.checked g21_1 l21_1) 896 128 = true := by decide +kernel

theorem s21_1_1024 : G33.spanB (G33.checked g21_1 l21_1) 1024 128 = true := by decide +kernel

theorem s21_1_1152 : G33.spanB (G33.checked g21_1 l21_1) 1152 128 = true := by decide +kernel

theorem s21_1_1280 : G33.spanB (G33.checked g21_1 l21_1) 1280 128 = true := by decide +kernel

theorem s21_1_1408 : G33.spanB (G33.checked g21_1 l21_1) 1408 128 = true := by decide +kernel

theorem s21_1_1536 : G33.spanB (G33.checked g21_1 l21_1) 1536 128 = true := by decide +kernel

theorem e21_1 : ∀ j, j < 1664 → G33.checked g21_1 l21_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s21_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s21_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s21_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s21_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s21_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s21_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s21_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s21_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s21_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s21_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s21_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s21_1_1408 (by omega) (by omega)
  exact G33.readSpan s21_1_1536 (by omega) (by omega)

theorem shut21_1 : G33.Shut 11 (21, 1) :=
  G33.finish (G33.packCert g21_1 a21_1 e21_1) (by
    intro t ht
    simp [l21_1] at ht)

def g21_2 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 51666259040⟩,
  ⟨37, 31, 10, 68766995050⟩,
  ⟨61, 11, 9, 1603271122103063098⟩,
  ⟨61, 50, 9, 1195726597358092429⟩,
  ⟨73, 27, 9, 376007390538536519682⟩,
  ⟨73, 46, 9, 526495861070182812448⟩,
  ⟨97, 22, 9, 139041359011524716689617854580⟩,
  ⟨97, 75, 9, 85622268134334961732016779416⟩,
  ⟨109, 33, 8, 147124087283907972610722881629394⟩,
  ⟨109, 76, 8, 83072026981828461281936474768931⟩,
  ⟨157, 28, 8, 54336119923456775618721436165909693437307404390⟩,
  ⟨157, 129, 8, 166458534156960149998875200009099958704739764248⟩,
  ⟨181, 19, 8, 96085346683763343331007303114815000419006472619820037⟩,
  ⟨181, 162, 8, 1200744334068912174268369241493704485735438863477934480⟩,
  ⟨193, 81, 8, 3264988233593659811793653599903177587901908548783238682672⟩,
  ⟨193, 112, 8, 8632681410538878233086087946632491372984657378172722087622⟩,
  ⟨229, 107, 7, 513935556828248121572080807362211181417268082217658334435038890038170⟩,
  ⟨229, 122, 7, 824810223309576840576628539373418626642606209277037264224276334102634⟩]

def l21_2 : List (Nat × Nat) := []

theorem a21_2 : (g21_2).all (G33.approved 21 2 11) = true := by decide +kernel

theorem s21_2_0 : G33.spanB (G33.checked g21_2 l21_2) 0 128 = true := by decide +kernel

theorem s21_2_128 : G33.spanB (G33.checked g21_2 l21_2) 128 128 = true := by decide +kernel

theorem s21_2_256 : G33.spanB (G33.checked g21_2 l21_2) 256 128 = true := by decide +kernel

theorem s21_2_384 : G33.spanB (G33.checked g21_2 l21_2) 384 128 = true := by decide +kernel

theorem s21_2_512 : G33.spanB (G33.checked g21_2 l21_2) 512 128 = true := by decide +kernel

theorem s21_2_640 : G33.spanB (G33.checked g21_2 l21_2) 640 128 = true := by decide +kernel

theorem s21_2_768 : G33.spanB (G33.checked g21_2 l21_2) 768 128 = true := by decide +kernel

theorem s21_2_896 : G33.spanB (G33.checked g21_2 l21_2) 896 128 = true := by decide +kernel

theorem s21_2_1024 : G33.spanB (G33.checked g21_2 l21_2) 1024 128 = true := by decide +kernel

theorem s21_2_1152 : G33.spanB (G33.checked g21_2 l21_2) 1152 128 = true := by decide +kernel

theorem s21_2_1280 : G33.spanB (G33.checked g21_2 l21_2) 1280 128 = true := by decide +kernel

theorem s21_2_1408 : G33.spanB (G33.checked g21_2 l21_2) 1408 128 = true := by decide +kernel

theorem s21_2_1536 : G33.spanB (G33.checked g21_2 l21_2) 1536 128 = true := by decide +kernel

theorem e21_2 : ∀ j, j < 1664 → G33.checked g21_2 l21_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s21_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s21_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s21_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s21_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s21_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s21_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s21_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s21_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s21_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s21_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s21_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s21_2_1408 (by omega) (by omega)
  exact G33.readSpan s21_2_1536 (by omega) (by omega)

theorem shut21_2 : G33.Shut 11 (21, 2) :=
  G33.finish (G33.packCert g21_2 a21_2 e21_2) (by
    intro t ht
    simp [l21_2] at ht)

def g21_3 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 112495597832⟩,
  ⟨37, 31, 10, 109003164194⟩,
  ⟨61, 11, 9, 604617091728933952⟩,
  ⟨61, 50, 9, 216317917686509568⟩,
  ⟨73, 27, 9, 3551635395061923993860⟩,
  ⟨73, 46, 9, 1125416351094983473172⟩,
  ⟨97, 22, 9, 39840244833388869272299676160⟩,
  ⟨97, 75, 9, 93833281100068227480159357735⟩,
  ⟨109, 33, 8, 355542975715965405222310497751744⟩,
  ⟨109, 76, 8, 63125421453005259892399314375718⟩,
  ⟨157, 28, 8, 161828368952207117777248865154734591293585371138⟩,
  ⟨157, 129, 8, 116730313436370813723855881243002038201592070272⟩,
  ⟨181, 19, 8, 2601254186956860402887215017921013918381479510986104904⟩,
  ⟨181, 162, 8, 892312705749142591806833340563600405193515026905043969⟩,
  ⟨193, 81, 8, 3894130149719934384988764480880185937872142551082232447761⟩,
  ⟨193, 112, 8, 4321972798947543746466043137445943169284789573485821703189⟩,
  ⟨229, 107, 7, 660547078350057762890158390204842607050389911682920265547294024719116⟩]

def l21_3 : List (Nat × Nat) := []

theorem a21_3 : (g21_3).all (G33.approved 21 3 11) = true := by decide +kernel

theorem s21_3_0 : G33.spanB (G33.checked g21_3 l21_3) 0 128 = true := by decide +kernel

theorem s21_3_128 : G33.spanB (G33.checked g21_3 l21_3) 128 128 = true := by decide +kernel

theorem s21_3_256 : G33.spanB (G33.checked g21_3 l21_3) 256 128 = true := by decide +kernel

theorem s21_3_384 : G33.spanB (G33.checked g21_3 l21_3) 384 128 = true := by decide +kernel

theorem s21_3_512 : G33.spanB (G33.checked g21_3 l21_3) 512 128 = true := by decide +kernel

theorem s21_3_640 : G33.spanB (G33.checked g21_3 l21_3) 640 128 = true := by decide +kernel

theorem s21_3_768 : G33.spanB (G33.checked g21_3 l21_3) 768 128 = true := by decide +kernel

theorem s21_3_896 : G33.spanB (G33.checked g21_3 l21_3) 896 128 = true := by decide +kernel

theorem s21_3_1024 : G33.spanB (G33.checked g21_3 l21_3) 1024 128 = true := by decide +kernel

theorem s21_3_1152 : G33.spanB (G33.checked g21_3 l21_3) 1152 128 = true := by decide +kernel

theorem s21_3_1280 : G33.spanB (G33.checked g21_3 l21_3) 1280 128 = true := by decide +kernel

theorem s21_3_1408 : G33.spanB (G33.checked g21_3 l21_3) 1408 128 = true := by decide +kernel

theorem s21_3_1536 : G33.spanB (G33.checked g21_3 l21_3) 1536 128 = true := by decide +kernel

theorem e21_3 : ∀ j, j < 1664 → G33.checked g21_3 l21_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s21_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s21_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s21_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s21_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s21_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s21_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s21_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s21_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s21_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s21_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s21_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s21_3_1408 (by omega) (by omega)
  exact G33.readSpan s21_3_1536 (by omega) (by omega)

theorem shut21_3 : G33.Shut 11 (21, 3) :=
  G33.finish (G33.packCert g21_3 a21_3 e21_3) (by
    intro t ht
    simp [l21_3] at ht)

def g21_4 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 6189514833⟩,
  ⟨37, 31, 10, 73358778790⟩,
  ⟨61, 11, 9, 775161744931950820⟩,
  ⟨61, 50, 9, 1276035479590248621⟩,
  ⟨73, 27, 9, 153054368656534031105⟩,
  ⟨73, 46, 9, 2836197050213879858262⟩,
  ⟨97, 22, 9, 141787807687589006809764135553⟩,
  ⟨97, 75, 9, 19849721686398993864824550211⟩,
  ⟨109, 33, 8, 8659239162015379701595123092510⟩,
  ⟨109, 76, 8, 203040119791100419818609037750665⟩,
  ⟨157, 28, 8, 105508707492464279575094680499621129011051749446⟩,
  ⟨157, 129, 8, 99468219733387531960228347034070811285299724352⟩,
  ⟨181, 19, 8, 1700130745766782979827465693898665460963234609719689474⟩,
  ⟨181, 162, 8, 354837681673794951600918664946613326939187006104156488⟩,
  ⟨193, 81, 8, 787420065760734481059375863032784158131516323961670474056⟩,
  ⟨193, 112, 8, 9962757134960067718114412333052320216940012003506800648⟩,
  ⟨229, 107, 7, 117136613561397141654203957484361893245731338609679953767082202972296⟩,
  ⟨229, 122, 7, 690858660898264648160853244457279491938466585666376315906291115529472⟩]

def l21_4 : List (Nat × Nat) := []

theorem a21_4 : (g21_4).all (G33.approved 21 4 11) = true := by decide +kernel

theorem s21_4_0 : G33.spanB (G33.checked g21_4 l21_4) 0 128 = true := by decide +kernel

theorem s21_4_128 : G33.spanB (G33.checked g21_4 l21_4) 128 128 = true := by decide +kernel

theorem s21_4_256 : G33.spanB (G33.checked g21_4 l21_4) 256 128 = true := by decide +kernel

theorem s21_4_384 : G33.spanB (G33.checked g21_4 l21_4) 384 128 = true := by decide +kernel

theorem s21_4_512 : G33.spanB (G33.checked g21_4 l21_4) 512 128 = true := by decide +kernel

theorem s21_4_640 : G33.spanB (G33.checked g21_4 l21_4) 640 128 = true := by decide +kernel

theorem s21_4_768 : G33.spanB (G33.checked g21_4 l21_4) 768 128 = true := by decide +kernel

theorem s21_4_896 : G33.spanB (G33.checked g21_4 l21_4) 896 128 = true := by decide +kernel

theorem s21_4_1024 : G33.spanB (G33.checked g21_4 l21_4) 1024 128 = true := by decide +kernel

theorem s21_4_1152 : G33.spanB (G33.checked g21_4 l21_4) 1152 128 = true := by decide +kernel

theorem s21_4_1280 : G33.spanB (G33.checked g21_4 l21_4) 1280 128 = true := by decide +kernel

theorem s21_4_1408 : G33.spanB (G33.checked g21_4 l21_4) 1408 128 = true := by decide +kernel

theorem s21_4_1536 : G33.spanB (G33.checked g21_4 l21_4) 1536 128 = true := by decide +kernel

theorem e21_4 : ∀ j, j < 1664 → G33.checked g21_4 l21_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s21_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s21_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s21_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s21_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s21_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s21_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s21_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s21_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s21_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s21_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s21_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s21_4_1408 (by omega) (by omega)
  exact G33.readSpan s21_4_1536 (by omega) (by omega)

theorem shut21_4 : G33.Shut 11 (21, 4) :=
  G33.finish (G33.packCert g21_4 a21_4 e21_4) (by
    intro t ht
    simp [l21_4] at ht)

def g21_5 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 19891106433⟩,
  ⟨37, 31, 10, 92646592514⟩,
  ⟨61, 11, 9, 480923568349519750⟩,
  ⟨61, 50, 9, 1239618005210603529⟩,
  ⟨73, 27, 9, 7108071833674472001593⟩,
  ⟨73, 46, 9, 4769709749097488486942⟩,
  ⟨97, 22, 9, 27859888209735410785096304649⟩,
  ⟨97, 75, 9, 32090653283933203044476453891⟩,
  ⟨109, 33, 8, 310666085778756597465528624240059⟩,
  ⟨109, 76, 8, 93274004336369293244742506709192⟩,
  ⟨157, 28, 8, 715585660375764471200303730591360885969651361⟩,
  ⟨157, 129, 8, 151491938626855916565114084202950293256810202122⟩,
  ⟨181, 19, 8, 1158795421068769613125223146287120717725217186778338480⟩,
  ⟨181, 162, 8, 178984607986240860841433400562558272608413539779468069⟩,
  ⟨193, 81, 8, 1778080162545594493067004857521277551402449373045442732432⟩,
  ⟨193, 112, 8, 9474251144575297587598664326130297487277766940696680614186⟩,
  ⟨229, 107, 7, 76904623232294359936394433412472060668071054224395060378870328514688⟩,
  ⟨229, 122, 7, 677595743086508634596478660263132946515905199844637899493368610299968⟩,
  ⟨241, 64, 7, 1752462893880860409626730795466225743553436437911549441341070816313488⟩]

def l21_5 : List (Nat × Nat) := []

theorem a21_5 : (g21_5).all (G33.approved 21 5 11) = true := by decide +kernel

theorem s21_5_0 : G33.spanB (G33.checked g21_5 l21_5) 0 128 = true := by decide +kernel

theorem s21_5_128 : G33.spanB (G33.checked g21_5 l21_5) 128 128 = true := by decide +kernel

theorem s21_5_256 : G33.spanB (G33.checked g21_5 l21_5) 256 128 = true := by decide +kernel

theorem s21_5_384 : G33.spanB (G33.checked g21_5 l21_5) 384 128 = true := by decide +kernel

theorem s21_5_512 : G33.spanB (G33.checked g21_5 l21_5) 512 128 = true := by decide +kernel

theorem s21_5_640 : G33.spanB (G33.checked g21_5 l21_5) 640 128 = true := by decide +kernel

theorem s21_5_768 : G33.spanB (G33.checked g21_5 l21_5) 768 128 = true := by decide +kernel

theorem s21_5_896 : G33.spanB (G33.checked g21_5 l21_5) 896 128 = true := by decide +kernel

theorem s21_5_1024 : G33.spanB (G33.checked g21_5 l21_5) 1024 128 = true := by decide +kernel

theorem s21_5_1152 : G33.spanB (G33.checked g21_5 l21_5) 1152 128 = true := by decide +kernel

theorem s21_5_1280 : G33.spanB (G33.checked g21_5 l21_5) 1280 128 = true := by decide +kernel

theorem s21_5_1408 : G33.spanB (G33.checked g21_5 l21_5) 1408 128 = true := by decide +kernel

theorem s21_5_1536 : G33.spanB (G33.checked g21_5 l21_5) 1536 128 = true := by decide +kernel

theorem e21_5 : ∀ j, j < 1664 → G33.checked g21_5 l21_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s21_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s21_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s21_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s21_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s21_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s21_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s21_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s21_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s21_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s21_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s21_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s21_5_1408 (by omega) (by omega)
  exact G33.readSpan s21_5_1536 (by omega) (by omega)

theorem shut21_5 : G33.Shut 11 (21, 5) :=
  G33.finish (G33.packCert g21_5 a21_5 e21_5) (by
    intro t ht
    simp [l21_5] at ht)

def g21_6 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 123621212740⟩,
  ⟨37, 31, 10, 9742504996⟩,
  ⟨61, 11, 9, 1492383756749522590⟩,
  ⟨61, 50, 9, 289180989854859826⟩,
  ⟨73, 27, 9, 4836514934569817429824⟩,
  ⟨73, 46, 9, 2704211633350644011086⟩,
  ⟨97, 22, 9, 23095471614564292570321533980⟩,
  ⟨97, 75, 9, 41671175102827201287595016456⟩,
  ⟨109, 33, 8, 496981439532638650077817075168259⟩,
  ⟨109, 76, 8, 94768049934157039347237984145417⟩,
  ⟨157, 28, 8, 18844130049329796208924371711686891894447933675⟩,
  ⟨157, 129, 8, 25872378932048817704008294020171332603486964292⟩,
  ⟨181, 19, 8, 3188564218646326806433703805402972849023969512523777⟩,
  ⟨181, 162, 8, 768522976431734922755032553984910986803782823046106656⟩,
  ⟨193, 81, 8, 1582472690790838842535505875244893180201631818021903696567⟩,
  ⟨193, 112, 8, 501893122701326454585189632716867539750576317621450633554⟩,
  ⟨229, 107, 7, 139246934473771666672151168540250592450446393649011792831213358288372⟩]

def l21_6 : List (Nat × Nat) := []

theorem a21_6 : (g21_6).all (G33.approved 21 6 11) = true := by decide +kernel

theorem s21_6_0 : G33.spanB (G33.checked g21_6 l21_6) 0 128 = true := by decide +kernel

theorem s21_6_128 : G33.spanB (G33.checked g21_6 l21_6) 128 128 = true := by decide +kernel

theorem s21_6_256 : G33.spanB (G33.checked g21_6 l21_6) 256 128 = true := by decide +kernel

theorem s21_6_384 : G33.spanB (G33.checked g21_6 l21_6) 384 128 = true := by decide +kernel

theorem s21_6_512 : G33.spanB (G33.checked g21_6 l21_6) 512 128 = true := by decide +kernel

theorem s21_6_640 : G33.spanB (G33.checked g21_6 l21_6) 640 128 = true := by decide +kernel

theorem s21_6_768 : G33.spanB (G33.checked g21_6 l21_6) 768 128 = true := by decide +kernel

theorem s21_6_896 : G33.spanB (G33.checked g21_6 l21_6) 896 128 = true := by decide +kernel

theorem s21_6_1024 : G33.spanB (G33.checked g21_6 l21_6) 1024 128 = true := by decide +kernel

theorem s21_6_1152 : G33.spanB (G33.checked g21_6 l21_6) 1152 128 = true := by decide +kernel

theorem s21_6_1280 : G33.spanB (G33.checked g21_6 l21_6) 1280 128 = true := by decide +kernel

theorem s21_6_1408 : G33.spanB (G33.checked g21_6 l21_6) 1408 128 = true := by decide +kernel

theorem s21_6_1536 : G33.spanB (G33.checked g21_6 l21_6) 1536 128 = true := by decide +kernel

theorem e21_6 : ∀ j, j < 1664 → G33.checked g21_6 l21_6 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s21_6_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s21_6_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s21_6_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s21_6_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s21_6_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s21_6_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s21_6_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s21_6_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s21_6_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s21_6_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s21_6_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s21_6_1408 (by omega) (by omega)
  exact G33.readSpan s21_6_1536 (by omega) (by omega)

theorem shut21_6 : G33.Shut 11 (21, 6) :=
  G33.finish (G33.packCert g21_6 a21_6 e21_6) (by
    intro t ht
    simp [l21_6] at ht)

def g21_7 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 90415661193⟩,
  ⟨37, 31, 10, 40139601664⟩,
  ⟨61, 11, 9, 541141263267657367⟩,
  ⟨61, 50, 9, 468520613507764870⟩,
  ⟨73, 27, 9, 5522498513125297529319⟩,
  ⟨73, 46, 9, 120606546741086521527⟩,
  ⟨97, 22, 9, 93477966942722785361774511201⟩,
  ⟨97, 75, 9, 52167569383636682353371124818⟩,
  ⟨109, 33, 8, 292595148110175388870228618290193⟩,
  ⟨109, 76, 8, 83670597992894213152881155074425⟩,
  ⟨157, 28, 8, 158800645465641717055162248972309573468575369860⟩,
  ⟨157, 129, 8, 253109451623979422855683630893211514248070214⟩,
  ⟨181, 19, 8, 160251159916463348385449022725281731833345705632204099⟩,
  ⟨181, 162, 8, 1704918087480684512088231073406245839062543577289737472⟩,
  ⟨193, 81, 8, 9709988527614225947550211776647866922985171082538433856833⟩,
  ⟨193, 112, 8, 1209272911564747753401781541896854638298145213629405167761⟩,
  ⟨229, 107, 7, 674529768748190691736394670789129769730270450786156598348732593341504⟩,
  ⟨229, 122, 7, 326284650729678827510401267122899707648255402938693562718097642375808⟩]

def l21_7 : List (Nat × Nat) := []

theorem a21_7 : (g21_7).all (G33.approved 21 7 11) = true := by decide +kernel

theorem s21_7_0 : G33.spanB (G33.checked g21_7 l21_7) 0 128 = true := by decide +kernel

theorem s21_7_128 : G33.spanB (G33.checked g21_7 l21_7) 128 128 = true := by decide +kernel

theorem s21_7_256 : G33.spanB (G33.checked g21_7 l21_7) 256 128 = true := by decide +kernel

theorem s21_7_384 : G33.spanB (G33.checked g21_7 l21_7) 384 128 = true := by decide +kernel

theorem s21_7_512 : G33.spanB (G33.checked g21_7 l21_7) 512 128 = true := by decide +kernel

theorem s21_7_640 : G33.spanB (G33.checked g21_7 l21_7) 640 128 = true := by decide +kernel

theorem s21_7_768 : G33.spanB (G33.checked g21_7 l21_7) 768 128 = true := by decide +kernel

theorem s21_7_896 : G33.spanB (G33.checked g21_7 l21_7) 896 128 = true := by decide +kernel

theorem s21_7_1024 : G33.spanB (G33.checked g21_7 l21_7) 1024 128 = true := by decide +kernel

theorem s21_7_1152 : G33.spanB (G33.checked g21_7 l21_7) 1152 128 = true := by decide +kernel

theorem s21_7_1280 : G33.spanB (G33.checked g21_7 l21_7) 1280 128 = true := by decide +kernel

theorem s21_7_1408 : G33.spanB (G33.checked g21_7 l21_7) 1408 128 = true := by decide +kernel

theorem s21_7_1536 : G33.spanB (G33.checked g21_7 l21_7) 1536 128 = true := by decide +kernel

theorem e21_7 : ∀ j, j < 1664 → G33.checked g21_7 l21_7 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s21_7_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s21_7_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s21_7_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s21_7_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s21_7_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s21_7_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s21_7_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s21_7_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s21_7_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s21_7_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s21_7_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s21_7_1408 (by omega) (by omega)
  exact G33.readSpan s21_7_1536 (by omega) (by omega)

theorem shut21_7 : G33.Shut 11 (21, 7) :=
  G33.finish (G33.packCert g21_7 a21_7 e21_7) (by
    intro t ht
    simp [l21_7] at ht)

def g21_8 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 77319957208⟩,
  ⟨37, 31, 10, 99053997589⟩,
  ⟨61, 11, 9, 217268926794037552⟩,
  ⟨61, 50, 9, 12790083061022752⟩,
  ⟨73, 27, 9, 4429236336294633690828⟩,
  ⟨73, 46, 9, 2071387388616267469833⟩,
  ⟨97, 22, 9, 16596799681247298847411634304⟩,
  ⟨97, 75, 9, 80653543111842362554224910376⟩,
  ⟨109, 33, 8, 103005873014161969412406165913864⟩,
  ⟨109, 76, 8, 336244874813032752188755113214258⟩,
  ⟨157, 28, 8, 1918005709018500718521825308562672352757862912⟩,
  ⟨157, 129, 8, 10834248528147444827066023000016749891110966493⟩,
  ⟨181, 19, 8, 1556443889799168400761379222518396904562137038983036931⟩,
  ⟨181, 162, 8, 149713120750778638662306166306292272724945635540734338⟩,
  ⟨193, 81, 8, 59052954849275801756840971563748900797098919514243400474⟩,
  ⟨193, 112, 8, 865191853125358718720332845658273369979214237774643019068⟩,
  ⟨229, 107, 7, 299641662466776410616359322314977555638045403846844178370317467523200⟩,
  ⟨229, 122, 7, 35437843692042776627825716739213816131086001157692480889400163993394⟩,
  ⟨241, 64, 7, 573839765483098202281159166413172659719060552634131365113561836985291040⟩,
  ⟨241, 177, 7, 1773755585687800305870606283599019808814820075503651175642228277494420320⟩,
  ⟨277, 60, 7, 135771835154669217389528030071001144363962429376499395290533871571760488914616721670⟩,
  ⟨277, 217, 7, 38328397503265972819899697305945979657767631877159199993320832422013828019289872072⟩]

def l21_8 : List (Nat × Nat) := []

theorem a21_8 : (g21_8).all (G33.approved 21 8 11) = true := by decide +kernel

theorem s21_8_0 : G33.spanB (G33.checked g21_8 l21_8) 0 128 = true := by decide +kernel

theorem s21_8_128 : G33.spanB (G33.checked g21_8 l21_8) 128 128 = true := by decide +kernel

theorem s21_8_256 : G33.spanB (G33.checked g21_8 l21_8) 256 128 = true := by decide +kernel

theorem s21_8_384 : G33.spanB (G33.checked g21_8 l21_8) 384 128 = true := by decide +kernel

theorem s21_8_512 : G33.spanB (G33.checked g21_8 l21_8) 512 128 = true := by decide +kernel

theorem s21_8_640 : G33.spanB (G33.checked g21_8 l21_8) 640 128 = true := by decide +kernel

theorem s21_8_768 : G33.spanB (G33.checked g21_8 l21_8) 768 128 = true := by decide +kernel

theorem s21_8_896 : G33.spanB (G33.checked g21_8 l21_8) 896 128 = true := by decide +kernel

theorem s21_8_1024 : G33.spanB (G33.checked g21_8 l21_8) 1024 128 = true := by decide +kernel

theorem s21_8_1152 : G33.spanB (G33.checked g21_8 l21_8) 1152 128 = true := by decide +kernel

theorem s21_8_1280 : G33.spanB (G33.checked g21_8 l21_8) 1280 128 = true := by decide +kernel

theorem s21_8_1408 : G33.spanB (G33.checked g21_8 l21_8) 1408 128 = true := by decide +kernel

theorem s21_8_1536 : G33.spanB (G33.checked g21_8 l21_8) 1536 128 = true := by decide +kernel

theorem e21_8 : ∀ j, j < 1664 → G33.checked g21_8 l21_8 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s21_8_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s21_8_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s21_8_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s21_8_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s21_8_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s21_8_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s21_8_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s21_8_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s21_8_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s21_8_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s21_8_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s21_8_1408 (by omega) (by omega)
  exact G33.readSpan s21_8_1536 (by omega) (by omega)

theorem shut21_8 : G33.Shut 11 (21, 8) :=
  G33.finish (G33.packCert g21_8 a21_8 e21_8) (by
    intro t ht
    simp [l21_8] at ht)

def g21_9 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 9848526983⟩,
  ⟨37, 31, 10, 6648789004⟩,
  ⟨61, 11, 9, 1762044358076399688⟩,
  ⟨61, 50, 9, 669198516234592352⟩,
  ⟨73, 27, 9, 3394617775697303962242⟩,
  ⟨73, 46, 9, 2658639180022775181469⟩,
  ⟨97, 22, 9, 35049380573128481008218290248⟩,
  ⟨97, 75, 9, 41554334370764415599890547904⟩,
  ⟨109, 33, 8, 250539849349475083259616227119616⟩,
  ⟨109, 76, 8, 208081685603178895503005664149520⟩,
  ⟨157, 28, 8, 39305602431808642509169142266548412942443961377⟩,
  ⟨157, 129, 8, 51522389374039025155333607042327527384168544530⟩,
  ⟨181, 19, 8, 404044117441105159550142592658573946921276761942905456⟩,
  ⟨181, 162, 8, 2683270617914571770011691911698453784635576326133189265⟩,
  ⟨193, 81, 8, 8082002886470803547121043621421860540645525651833672712224⟩,
  ⟨193, 112, 8, 2767210364333881292417140506874658624354834343935264961889⟩,
  ⟨229, 107, 7, 620788097804829667170138267871890807618113853038498047764328010553875⟩,
  ⟨229, 122, 7, 270339551695438631328287649694550652222957335426754522353341475979267⟩]

def l21_9 : List (Nat × Nat) := []

theorem a21_9 : (g21_9).all (G33.approved 21 9 11) = true := by decide +kernel

theorem s21_9_0 : G33.spanB (G33.checked g21_9 l21_9) 0 128 = true := by decide +kernel

theorem s21_9_128 : G33.spanB (G33.checked g21_9 l21_9) 128 128 = true := by decide +kernel

theorem s21_9_256 : G33.spanB (G33.checked g21_9 l21_9) 256 128 = true := by decide +kernel

theorem s21_9_384 : G33.spanB (G33.checked g21_9 l21_9) 384 128 = true := by decide +kernel

theorem s21_9_512 : G33.spanB (G33.checked g21_9 l21_9) 512 128 = true := by decide +kernel

theorem s21_9_640 : G33.spanB (G33.checked g21_9 l21_9) 640 128 = true := by decide +kernel

theorem s21_9_768 : G33.spanB (G33.checked g21_9 l21_9) 768 128 = true := by decide +kernel

theorem s21_9_896 : G33.spanB (G33.checked g21_9 l21_9) 896 128 = true := by decide +kernel

theorem s21_9_1024 : G33.spanB (G33.checked g21_9 l21_9) 1024 128 = true := by decide +kernel

theorem s21_9_1152 : G33.spanB (G33.checked g21_9 l21_9) 1152 128 = true := by decide +kernel

theorem s21_9_1280 : G33.spanB (G33.checked g21_9 l21_9) 1280 128 = true := by decide +kernel

theorem s21_9_1408 : G33.spanB (G33.checked g21_9 l21_9) 1408 128 = true := by decide +kernel

theorem s21_9_1536 : G33.spanB (G33.checked g21_9 l21_9) 1536 128 = true := by decide +kernel

theorem e21_9 : ∀ j, j < 1664 → G33.checked g21_9 l21_9 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s21_9_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s21_9_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s21_9_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s21_9_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s21_9_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s21_9_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s21_9_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s21_9_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s21_9_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s21_9_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s21_9_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s21_9_1408 (by omega) (by omega)
  exact G33.readSpan s21_9_1536 (by omega) (by omega)

theorem shut21_9 : G33.Shut 11 (21, 9) :=
  G33.finish (G33.packCert g21_9 a21_9 e21_9) (by
    intro t ht
    simp [l21_9] at ht)

def g21_10 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 13043770690⟩,
  ⟨37, 31, 10, 17822688022⟩,
  ⟨61, 11, 9, 1000934938590421703⟩,
  ⟨61, 50, 9, 883277358914093651⟩,
  ⟨73, 27, 9, 5368146953049295984401⟩,
  ⟨73, 46, 9, 1411248103568632422181⟩,
  ⟨97, 22, 9, 79315319644837829467618476325⟩,
  ⟨97, 75, 9, 108479940831253760641556534928⟩,
  ⟨109, 33, 8, 83051777655338168035330327123236⟩,
  ⟨109, 76, 8, 14619146703561740464892956135684⟩,
  ⟨157, 28, 8, 23272583777922335097446305992266140955360460960⟩,
  ⟨157, 129, 8, 45762680856417707029812792885754855800472642356⟩,
  ⟨181, 19, 8, 918216956573984823522470680811252805908180459283616547⟩,
  ⟨181, 162, 8, 1689739288775007466487891138980118830098459078352210372⟩,
  ⟨193, 81, 8, 11189748600263523873091570292330454651697919943566253494280⟩,
  ⟨193, 112, 8, 804219229072876273015455079499316728705421172555976819008⟩,
  ⟨229, 107, 7, 488657532441541426639926580283777698284047569272104191724312751800461⟩,
  ⟨229, 122, 7, 328170926365449331647577228589553186837722364283800674182055311363072⟩]

def l21_10 : List (Nat × Nat) := []

theorem a21_10 : (g21_10).all (G33.approved 21 10 11) = true := by decide +kernel

theorem s21_10_0 : G33.spanB (G33.checked g21_10 l21_10) 0 128 = true := by decide +kernel

theorem s21_10_128 : G33.spanB (G33.checked g21_10 l21_10) 128 128 = true := by decide +kernel

theorem s21_10_256 : G33.spanB (G33.checked g21_10 l21_10) 256 128 = true := by decide +kernel

theorem s21_10_384 : G33.spanB (G33.checked g21_10 l21_10) 384 128 = true := by decide +kernel

theorem s21_10_512 : G33.spanB (G33.checked g21_10 l21_10) 512 128 = true := by decide +kernel

theorem s21_10_640 : G33.spanB (G33.checked g21_10 l21_10) 640 128 = true := by decide +kernel

theorem s21_10_768 : G33.spanB (G33.checked g21_10 l21_10) 768 128 = true := by decide +kernel

theorem s21_10_896 : G33.spanB (G33.checked g21_10 l21_10) 896 128 = true := by decide +kernel

theorem s21_10_1024 : G33.spanB (G33.checked g21_10 l21_10) 1024 128 = true := by decide +kernel

theorem s21_10_1152 : G33.spanB (G33.checked g21_10 l21_10) 1152 128 = true := by decide +kernel

theorem s21_10_1280 : G33.spanB (G33.checked g21_10 l21_10) 1280 128 = true := by decide +kernel

theorem s21_10_1408 : G33.spanB (G33.checked g21_10 l21_10) 1408 128 = true := by decide +kernel

theorem s21_10_1536 : G33.spanB (G33.checked g21_10 l21_10) 1536 128 = true := by decide +kernel

theorem e21_10 : ∀ j, j < 1664 → G33.checked g21_10 l21_10 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s21_10_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s21_10_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s21_10_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s21_10_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s21_10_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s21_10_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s21_10_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s21_10_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s21_10_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s21_10_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s21_10_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s21_10_1408 (by omega) (by omega)
  exact G33.readSpan s21_10_1536 (by omega) (by omega)

theorem shut21_10 : G33.Shut 11 (21, 10) :=
  G33.finish (G33.packCert g21_10 a21_10 e21_10) (by
    intro t ht
    simp [l21_10] at ht)

end QEG

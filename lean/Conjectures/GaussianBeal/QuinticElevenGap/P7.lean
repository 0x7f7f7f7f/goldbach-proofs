import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 11+6i, 11+7i, 11+8i, 11+9i, 11+10i, 11+11i, 12+0i, 12+1i, 12+2i, 12+3i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g11_6 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 99053997589⟩,
  ⟨37, 31, 10, 86711124⟩,
  ⟨61, 11, 9, 289180989854859826⟩,
  ⟨61, 50, 9, 72058043671751936⟩,
  ⟨73, 27, 9, 1256724517122068481097⟩,
  ⟨73, 46, 9, 8414237359592412046628⟩,
  ⟨97, 22, 9, 60780976050897307662650967095⟩,
  ⟨97, 75, 9, 74079555823254701506482709184⟩,
  ⟨109, 33, 8, 250539849349475083259616227119616⟩,
  ⟨109, 76, 8, 63125421453005259892399314375718⟩,
  ⟨157, 28, 8, 47655349778928166326416861975526378351767733298⟩,
  ⟨157, 129, 8, 150588593749234706698728043656433775603576029591⟩,
  ⟨181, 19, 8, 517441740328655042947042322005651923841394445006209745⟩,
  ⟨181, 162, 8, 2601254186956860402887215017921013918381479510986104904⟩,
  ⟨193, 81, 8, 9145951794389680257493343372751961705489520105501277328288⟩,
  ⟨193, 112, 8, 8003252616260083938437277996488516459415358028175700754437⟩,
  ⟨229, 107, 7, 552762664778441350433006199874741471605688427214146415921940610032929⟩]

def l11_6 : List (Nat × Nat) := []

theorem a11_6 : (g11_6).all (G33.approved 11 6 11) = true := by decide +kernel

theorem s11_6_0 : G33.spanB (G33.checked g11_6 l11_6) 0 128 = true := by decide +kernel

theorem s11_6_128 : G33.spanB (G33.checked g11_6 l11_6) 128 128 = true := by decide +kernel

theorem s11_6_256 : G33.spanB (G33.checked g11_6 l11_6) 256 128 = true := by decide +kernel

theorem s11_6_384 : G33.spanB (G33.checked g11_6 l11_6) 384 128 = true := by decide +kernel

theorem s11_6_512 : G33.spanB (G33.checked g11_6 l11_6) 512 128 = true := by decide +kernel

theorem s11_6_640 : G33.spanB (G33.checked g11_6 l11_6) 640 128 = true := by decide +kernel

theorem s11_6_768 : G33.spanB (G33.checked g11_6 l11_6) 768 128 = true := by decide +kernel

theorem s11_6_896 : G33.spanB (G33.checked g11_6 l11_6) 896 128 = true := by decide +kernel

theorem s11_6_1024 : G33.spanB (G33.checked g11_6 l11_6) 1024 128 = true := by decide +kernel

theorem s11_6_1152 : G33.spanB (G33.checked g11_6 l11_6) 1152 128 = true := by decide +kernel

theorem s11_6_1280 : G33.spanB (G33.checked g11_6 l11_6) 1280 128 = true := by decide +kernel

theorem s11_6_1408 : G33.spanB (G33.checked g11_6 l11_6) 1408 128 = true := by decide +kernel

theorem s11_6_1536 : G33.spanB (G33.checked g11_6 l11_6) 1536 128 = true := by decide +kernel

theorem e11_6 : ∀ j, j < 1664 → G33.checked g11_6 l11_6 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s11_6_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s11_6_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s11_6_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s11_6_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s11_6_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s11_6_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s11_6_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s11_6_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s11_6_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s11_6_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s11_6_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s11_6_1408 (by omega) (by omega)
  exact G33.readSpan s11_6_1536 (by omega) (by omega)

theorem shut11_6 : G33.Shut 11 (11, 6) :=
  G33.finish (G33.packCert g11_6 a11_6 e11_6) (by
    intro t ht
    simp [l11_6] at ht)

def g11_7 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 40139601664⟩,
  ⟨37, 31, 10, 40863007037⟩,
  ⟨61, 11, 9, 1239618005210603529⟩,
  ⟨61, 50, 9, 1752474268973154392⟩,
  ⟨73, 27, 9, 2827013329070809191136⟩,
  ⟨73, 46, 9, 8875507814470579791106⟩,
  ⟨97, 22, 9, 2561500789462583126999014944⟩,
  ⟨97, 75, 9, 133853029458955238932417910925⟩,
  ⟨109, 33, 8, 83051777655338168035330327123236⟩,
  ⟨109, 76, 8, 203040119791100419818609037750665⟩,
  ⟨157, 28, 8, 166632719817047675010651417659030275135517065608⟩,
  ⟨157, 129, 8, 94582535533885958144116809533468999156961253407⟩,
  ⟨181, 19, 8, 1007970256509080416093350642002680417676991436824602504⟩,
  ⟨181, 162, 8, 96085346683763343331007303114815000419006472619820037⟩,
  ⟨193, 81, 8, 6333426932836344403005790149735012575068016990735764489749⟩,
  ⟨193, 112, 8, 2241095542755659582065314616306997790063776593246754184259⟩,
  ⟨229, 107, 7, 404512155439429411519766813441095181241479194618359761987218251467080⟩]

def l11_7 : List (Nat × Nat) := []

theorem a11_7 : (g11_7).all (G33.approved 11 7 11) = true := by decide +kernel

theorem s11_7_0 : G33.spanB (G33.checked g11_7 l11_7) 0 128 = true := by decide +kernel

theorem s11_7_128 : G33.spanB (G33.checked g11_7 l11_7) 128 128 = true := by decide +kernel

theorem s11_7_256 : G33.spanB (G33.checked g11_7 l11_7) 256 128 = true := by decide +kernel

theorem s11_7_384 : G33.spanB (G33.checked g11_7 l11_7) 384 128 = true := by decide +kernel

theorem s11_7_512 : G33.spanB (G33.checked g11_7 l11_7) 512 128 = true := by decide +kernel

theorem s11_7_640 : G33.spanB (G33.checked g11_7 l11_7) 640 128 = true := by decide +kernel

theorem s11_7_768 : G33.spanB (G33.checked g11_7 l11_7) 768 128 = true := by decide +kernel

theorem s11_7_896 : G33.spanB (G33.checked g11_7 l11_7) 896 128 = true := by decide +kernel

theorem s11_7_1024 : G33.spanB (G33.checked g11_7 l11_7) 1024 128 = true := by decide +kernel

theorem s11_7_1152 : G33.spanB (G33.checked g11_7 l11_7) 1152 128 = true := by decide +kernel

theorem s11_7_1280 : G33.spanB (G33.checked g11_7 l11_7) 1280 128 = true := by decide +kernel

theorem s11_7_1408 : G33.spanB (G33.checked g11_7 l11_7) 1408 128 = true := by decide +kernel

theorem s11_7_1536 : G33.spanB (G33.checked g11_7 l11_7) 1536 128 = true := by decide +kernel

theorem e11_7 : ∀ j, j < 1664 → G33.checked g11_7 l11_7 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s11_7_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s11_7_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s11_7_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s11_7_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s11_7_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s11_7_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s11_7_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s11_7_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s11_7_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s11_7_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s11_7_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s11_7_1408 (by omega) (by omega)
  exact G33.readSpan s11_7_1536 (by omega) (by omega)

theorem shut11_7 : G33.Shut 11 (11, 7) :=
  G33.finish (G33.packCert g11_7 a11_7 e11_7) (by
    intro t ht
    simp [l11_7] at ht)

def g11_8 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 9742504996⟩,
  ⟨37, 31, 10, 71613566275⟩,
  ⟨61, 11, 9, 1276035479590248621⟩,
  ⟨61, 50, 9, 1373745221078200328⟩,
  ⟨73, 27, 9, 5405527654548002844419⟩,
  ⟨73, 46, 9, 7831382018530307214948⟩,
  ⟨97, 22, 9, 115219480978931831999397234234⟩,
  ⟨97, 75, 9, 5539471731418081267142199360⟩,
  ⟨109, 33, 8, 289392024436859661586592447023136⟩,
  ⟨109, 76, 8, 93274004336369293244742506709192⟩,
  ⟨157, 28, 8, 24147184450962385260656806221453871456652106051⟩,
  ⟨157, 129, 8, 23305237660184675610889387409380218455604723749⟩,
  ⟨181, 19, 8, 670841626175555533562299014446590562446965996597289144⟩,
  ⟨181, 162, 8, 440520138624274294130209803831965941829581617350449425⟩,
  ⟨193, 81, 8, 35999113512425496275379812610112742159802284917794567808⟩,
  ⟨193, 112, 8, 276358340285212857102175375908041801963690698348133744906⟩,
  ⟨229, 107, 7, 17850641100039850303531372246594655985677760673299440707435862475266⟩,
  ⟨229, 122, 7, 74353023714759568603213589072578471577101181516324538508174722290008⟩]

def l11_8 : List (Nat × Nat) := []

theorem a11_8 : (g11_8).all (G33.approved 11 8 11) = true := by decide +kernel

theorem s11_8_0 : G33.spanB (G33.checked g11_8 l11_8) 0 128 = true := by decide +kernel

theorem s11_8_128 : G33.spanB (G33.checked g11_8 l11_8) 128 128 = true := by decide +kernel

theorem s11_8_256 : G33.spanB (G33.checked g11_8 l11_8) 256 128 = true := by decide +kernel

theorem s11_8_384 : G33.spanB (G33.checked g11_8 l11_8) 384 128 = true := by decide +kernel

theorem s11_8_512 : G33.spanB (G33.checked g11_8 l11_8) 512 128 = true := by decide +kernel

theorem s11_8_640 : G33.spanB (G33.checked g11_8 l11_8) 640 128 = true := by decide +kernel

theorem s11_8_768 : G33.spanB (G33.checked g11_8 l11_8) 768 128 = true := by decide +kernel

theorem s11_8_896 : G33.spanB (G33.checked g11_8 l11_8) 896 128 = true := by decide +kernel

theorem s11_8_1024 : G33.spanB (G33.checked g11_8 l11_8) 1024 128 = true := by decide +kernel

theorem s11_8_1152 : G33.spanB (G33.checked g11_8 l11_8) 1152 128 = true := by decide +kernel

theorem s11_8_1280 : G33.spanB (G33.checked g11_8 l11_8) 1280 128 = true := by decide +kernel

theorem s11_8_1408 : G33.spanB (G33.checked g11_8 l11_8) 1408 128 = true := by decide +kernel

theorem s11_8_1536 : G33.spanB (G33.checked g11_8 l11_8) 1536 128 = true := by decide +kernel

theorem e11_8 : ∀ j, j < 1664 → G33.checked g11_8 l11_8 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s11_8_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s11_8_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s11_8_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s11_8_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s11_8_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s11_8_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s11_8_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s11_8_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s11_8_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s11_8_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s11_8_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s11_8_1408 (by omega) (by omega)
  exact G33.readSpan s11_8_1536 (by omega) (by omega)

theorem shut11_8 : G33.Shut 11 (11, 8) :=
  G33.finish (G33.packCert g11_8 a11_8 e11_8) (by
    intro t ht
    simp [l11_8] at ht)

def g11_9 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 92646592514⟩,
  ⟨37, 31, 10, 64961474661⟩,
  ⟨61, 11, 9, 216317917686509568⟩,
  ⟨61, 50, 9, 288618383766719267⟩,
  ⟨73, 27, 9, 6826606703815942367232⟩,
  ⟨73, 46, 9, 2960003311336788919024⟩,
  ⟨97, 22, 9, 107866702104070013240786084138⟩,
  ⟨97, 75, 9, 114356197494416779239247005882⟩,
  ⟨109, 33, 8, 182543594197622043440820194031671⟩,
  ⟨109, 76, 8, 94768049934157039347237984145417⟩,
  ⟨157, 28, 8, 94569191828787693802235651248317410727076638292⟩,
  ⟨157, 129, 8, 124661799055870817995557045583525344538945436306⟩,
  ⟨181, 19, 8, 180536543744806519700983700520703367714032230401641415⟩,
  ⟨181, 162, 8, 6151463832858578950041964164737853888053313348312230⟩,
  ⟨193, 81, 8, 9656306152673759542483706051504056017605152948789871446480⟩,
  ⟨193, 112, 8, 4174231846960473948453543516639639825914012515814518905446⟩,
  ⟨229, 107, 7, 232712274684007068374886618028574032371484700313256052243715068921228⟩]

def l11_9 : List (Nat × Nat) := []

theorem a11_9 : (g11_9).all (G33.approved 11 9 11) = true := by decide +kernel

theorem s11_9_0 : G33.spanB (G33.checked g11_9 l11_9) 0 128 = true := by decide +kernel

theorem s11_9_128 : G33.spanB (G33.checked g11_9 l11_9) 128 128 = true := by decide +kernel

theorem s11_9_256 : G33.spanB (G33.checked g11_9 l11_9) 256 128 = true := by decide +kernel

theorem s11_9_384 : G33.spanB (G33.checked g11_9 l11_9) 384 128 = true := by decide +kernel

theorem s11_9_512 : G33.spanB (G33.checked g11_9 l11_9) 512 128 = true := by decide +kernel

theorem s11_9_640 : G33.spanB (G33.checked g11_9 l11_9) 640 128 = true := by decide +kernel

theorem s11_9_768 : G33.spanB (G33.checked g11_9 l11_9) 768 128 = true := by decide +kernel

theorem s11_9_896 : G33.spanB (G33.checked g11_9 l11_9) 896 128 = true := by decide +kernel

theorem s11_9_1024 : G33.spanB (G33.checked g11_9 l11_9) 1024 128 = true := by decide +kernel

theorem s11_9_1152 : G33.spanB (G33.checked g11_9 l11_9) 1152 128 = true := by decide +kernel

theorem s11_9_1280 : G33.spanB (G33.checked g11_9 l11_9) 1280 128 = true := by decide +kernel

theorem s11_9_1408 : G33.spanB (G33.checked g11_9 l11_9) 1408 128 = true := by decide +kernel

theorem s11_9_1536 : G33.spanB (G33.checked g11_9 l11_9) 1536 128 = true := by decide +kernel

theorem e11_9 : ∀ j, j < 1664 → G33.checked g11_9 l11_9 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s11_9_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s11_9_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s11_9_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s11_9_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s11_9_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s11_9_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s11_9_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s11_9_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s11_9_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s11_9_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s11_9_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s11_9_1408 (by omega) (by omega)
  exact G33.readSpan s11_9_1536 (by omega) (by omega)

theorem shut11_9 : G33.Shut 11 (11, 9) :=
  G33.finish (G33.packCert g11_9 a11_9 e11_9) (by
    intro t ht
    simp [l11_9] at ht)

def g11_10 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 73358778790⟩,
  ⟨37, 31, 10, 46006609920⟩,
  ⟨61, 11, 9, 1195726597358092429⟩,
  ⟨61, 50, 9, 955159924716972899⟩,
  ⟨73, 27, 9, 1296701423000696435908⟩,
  ⟨73, 46, 9, 355268182360602264800⟩,
  ⟨97, 22, 9, 2482094992818802343865876802⟩,
  ⟨97, 75, 9, 104639783245430526952011351274⟩,
  ⟨109, 33, 8, 447813113775751045174121944125826⟩,
  ⟨109, 76, 8, 83670597992894213152881155074425⟩,
  ⟨157, 28, 8, 68745673869117350613478856764863451465144897037⟩,
  ⟨157, 129, 8, 40026373914453883264181223530767422951972779905⟩,
  ⟨181, 19, 8, 660458484692645411163809668856069966826165820250415580⟩,
  ⟨181, 162, 8, 230685371282242289093911900229268861721979977616991310⟩,
  ⟨193, 81, 8, 1646373153187566586321279369289237720475051084777770722386⟩,
  ⟨193, 112, 8, 3250450894832917822237885447861523466068382073291394270469⟩,
  ⟨229, 107, 7, 505578524964175845276559281919682521257897925730457360488414128081671⟩,
  ⟨229, 122, 7, 233296345443554189543127084351977083425603678356932899235896228152261⟩]

def l11_10 : List (Nat × Nat) := []

theorem a11_10 : (g11_10).all (G33.approved 11 10 11) = true := by decide +kernel

theorem s11_10_0 : G33.spanB (G33.checked g11_10 l11_10) 0 128 = true := by decide +kernel

theorem s11_10_128 : G33.spanB (G33.checked g11_10 l11_10) 128 128 = true := by decide +kernel

theorem s11_10_256 : G33.spanB (G33.checked g11_10 l11_10) 256 128 = true := by decide +kernel

theorem s11_10_384 : G33.spanB (G33.checked g11_10 l11_10) 384 128 = true := by decide +kernel

theorem s11_10_512 : G33.spanB (G33.checked g11_10 l11_10) 512 128 = true := by decide +kernel

theorem s11_10_640 : G33.spanB (G33.checked g11_10 l11_10) 640 128 = true := by decide +kernel

theorem s11_10_768 : G33.spanB (G33.checked g11_10 l11_10) 768 128 = true := by decide +kernel

theorem s11_10_896 : G33.spanB (G33.checked g11_10 l11_10) 896 128 = true := by decide +kernel

theorem s11_10_1024 : G33.spanB (G33.checked g11_10 l11_10) 1024 128 = true := by decide +kernel

theorem s11_10_1152 : G33.spanB (G33.checked g11_10 l11_10) 1152 128 = true := by decide +kernel

theorem s11_10_1280 : G33.spanB (G33.checked g11_10 l11_10) 1280 128 = true := by decide +kernel

theorem s11_10_1408 : G33.spanB (G33.checked g11_10 l11_10) 1408 128 = true := by decide +kernel

theorem s11_10_1536 : G33.spanB (G33.checked g11_10 l11_10) 1536 128 = true := by decide +kernel

theorem e11_10 : ∀ j, j < 1664 → G33.checked g11_10 l11_10 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s11_10_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s11_10_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s11_10_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s11_10_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s11_10_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s11_10_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s11_10_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s11_10_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s11_10_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s11_10_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s11_10_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s11_10_1408 (by omega) (by omega)
  exact G33.readSpan s11_10_1536 (by omega) (by omega)

theorem shut11_10 : G33.Shut 11 (11, 10) :=
  G33.finish (G33.packCert g11_10 a11_10 e11_10) (by
    intro t ht
    simp [l11_10] at ht)

def g11_11 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 109003164194⟩,
  ⟨37, 31, 10, 16743794376⟩,
  ⟨61, 11, 9, 594483983952249920⟩,
  ⟨61, 50, 9, 950596522229808⟩,
  ⟨73, 27, 9, 11309735114307971424⟩,
  ⟨73, 46, 9, 8860788656999711883298⟩,
  ⟨97, 22, 9, 61987166462953948351398789252⟩,
  ⟨97, 75, 9, 82324330750202977733311627328⟩,
  ⟨109, 33, 8, 71052305476728445900742673697280⟩,
  ⟨109, 76, 8, 336244874813032752188755113214258⟩,
  ⟨157, 28, 8, 171312584775723229658651963909861141244772618288⟩,
  ⟨157, 129, 8, 115609167266492756478052353559248697174685704330⟩,
  ⟨181, 19, 8, 1916944110017549651368249934533729104789167819272340144⟩,
  ⟨181, 162, 8, 1200744334068912174268369241493704485735438863477934480⟩,
  ⟨193, 81, 8, 11184179023820482385353691666060568231328391688362501710984⟩,
  ⟨193, 112, 8, 151393844935268358995283470807033075396559343646140533040⟩,
  ⟨229, 107, 7, 117723628843936330756241702345125419659619772245222542594023437303857⟩,
  ⟨229, 122, 7, 661478139363519580455892603853664373135332214568791510840561054528513⟩,
  ⟨241, 64, 7, 698820361756567609908319407268717064594771875223452458565096186455398529⟩,
  ⟨241, 177, 7, 1007783658568007405994881424525671175985941932940758452667825984229671945⟩,
  ⟨277, 60, 7, 68738439764779473527231451495652142318001601925897793919759836673152470379296522908⟩,
  ⟨277, 217, 7, 36831408363932729459131692822515622333736714992972246375833874325536527498077023272⟩,
  ⟨313, 25, 7, 4432638307442633875143709301584139926346596339361731516403352858290010535030162990094711099409⟩]

def l11_11 : List (Nat × Nat) := []

theorem a11_11 : (g11_11).all (G33.approved 11 11 11) = true := by decide +kernel

theorem s11_11_0 : G33.spanB (G33.checked g11_11 l11_11) 0 128 = true := by decide +kernel

theorem s11_11_128 : G33.spanB (G33.checked g11_11 l11_11) 128 128 = true := by decide +kernel

theorem s11_11_256 : G33.spanB (G33.checked g11_11 l11_11) 256 128 = true := by decide +kernel

theorem s11_11_384 : G33.spanB (G33.checked g11_11 l11_11) 384 128 = true := by decide +kernel

theorem s11_11_512 : G33.spanB (G33.checked g11_11 l11_11) 512 128 = true := by decide +kernel

theorem s11_11_640 : G33.spanB (G33.checked g11_11 l11_11) 640 128 = true := by decide +kernel

theorem s11_11_768 : G33.spanB (G33.checked g11_11 l11_11) 768 128 = true := by decide +kernel

theorem s11_11_896 : G33.spanB (G33.checked g11_11 l11_11) 896 128 = true := by decide +kernel

theorem s11_11_1024 : G33.spanB (G33.checked g11_11 l11_11) 1024 128 = true := by decide +kernel

theorem s11_11_1152 : G33.spanB (G33.checked g11_11 l11_11) 1152 128 = true := by decide +kernel

theorem s11_11_1280 : G33.spanB (G33.checked g11_11 l11_11) 1280 128 = true := by decide +kernel

theorem s11_11_1408 : G33.spanB (G33.checked g11_11 l11_11) 1408 128 = true := by decide +kernel

theorem s11_11_1536 : G33.spanB (G33.checked g11_11 l11_11) 1536 128 = true := by decide +kernel

theorem e11_11 : ∀ j, j < 1664 → G33.checked g11_11 l11_11 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s11_11_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s11_11_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s11_11_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s11_11_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s11_11_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s11_11_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s11_11_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s11_11_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s11_11_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s11_11_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s11_11_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s11_11_1408 (by omega) (by omega)
  exact G33.readSpan s11_11_1536 (by omega) (by omega)

theorem shut11_11 : G33.Shut 11 (11, 11) :=
  G33.finish (G33.packCert g11_11 a11_11 e11_11) (by
    intro t ht
    simp [l11_11] at ht)

def g12_0 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 86711124⟩,
  ⟨37, 31, 10, 86711124⟩,
  ⟨61, 11, 9, 950596522229808⟩,
  ⟨61, 50, 9, 950596522229808⟩,
  ⟨73, 27, 9, 609089407597419709724⟩,
  ⟨73, 46, 9, 609089407597419709724⟩,
  ⟨97, 22, 9, 141787807687589006809764135553⟩,
  ⟨97, 75, 9, 141787807687589006809764135553⟩,
  ⟨109, 33, 8, 90325443959182476842817722278800⟩,
  ⟨109, 76, 8, 90325443959182476842817722278800⟩,
  ⟨157, 28, 8, 6781169354137801424045944001585147013586580782⟩,
  ⟨157, 129, 8, 6781169354137801424045944001585147013586580782⟩,
  ⟨181, 19, 8, 1689739288775007466487891138980118830098459078352210372⟩,
  ⟨181, 162, 8, 1689739288775007466487891138980118830098459078352210372⟩,
  ⟨193, 81, 8, 219734475749293117151774021906523430239138036861538341008⟩,
  ⟨193, 112, 8, 219734475749293117151774021906523430239138036861538341008⟩]

def l12_0 : List (Nat × Nat) := []

theorem a12_0 : (g12_0).all (G33.approved 12 0 11) = true := by decide +kernel

theorem s12_0_0 : G33.spanB (G33.checked g12_0 l12_0) 0 128 = true := by decide +kernel

theorem s12_0_128 : G33.spanB (G33.checked g12_0 l12_0) 128 128 = true := by decide +kernel

theorem s12_0_256 : G33.spanB (G33.checked g12_0 l12_0) 256 128 = true := by decide +kernel

theorem s12_0_384 : G33.spanB (G33.checked g12_0 l12_0) 384 128 = true := by decide +kernel

theorem s12_0_512 : G33.spanB (G33.checked g12_0 l12_0) 512 128 = true := by decide +kernel

theorem s12_0_640 : G33.spanB (G33.checked g12_0 l12_0) 640 128 = true := by decide +kernel

theorem s12_0_768 : G33.spanB (G33.checked g12_0 l12_0) 768 128 = true := by decide +kernel

theorem s12_0_896 : G33.spanB (G33.checked g12_0 l12_0) 896 128 = true := by decide +kernel

theorem s12_0_1024 : G33.spanB (G33.checked g12_0 l12_0) 1024 128 = true := by decide +kernel

theorem s12_0_1152 : G33.spanB (G33.checked g12_0 l12_0) 1152 128 = true := by decide +kernel

theorem s12_0_1280 : G33.spanB (G33.checked g12_0 l12_0) 1280 128 = true := by decide +kernel

theorem s12_0_1408 : G33.spanB (G33.checked g12_0 l12_0) 1408 128 = true := by decide +kernel

theorem s12_0_1536 : G33.spanB (G33.checked g12_0 l12_0) 1536 128 = true := by decide +kernel

theorem e12_0 : ∀ j, j < 1664 → G33.checked g12_0 l12_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s12_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s12_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s12_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s12_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s12_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s12_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s12_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s12_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s12_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s12_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s12_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s12_0_1408 (by omega) (by omega)
  exact G33.readSpan s12_0_1536 (by omega) (by omega)

theorem shut12_0 : G33.Shut 11 (12, 0) :=
  G33.finish (G33.packCert g12_0 a12_0 e12_0) (by
    intro t ht
    simp [l12_0] at ht)

def g12_1 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 20804803056⟩,
  ⟨37, 31, 10, 40863007037⟩,
  ⟨61, 11, 9, 955159924716972899⟩,
  ⟨61, 50, 9, 882714377284879939⟩,
  ⟨73, 27, 9, 4983071160895038410896⟩,
  ⟨73, 46, 9, 2808880319038849756872⟩,
  ⟨97, 22, 9, 27859888209735410785096304649⟩,
  ⟨97, 75, 9, 39840244833388869272299676160⟩,
  ⟨109, 33, 8, 346708517641909149893976400610825⟩,
  ⟨109, 76, 8, 20369549345152198503539020936458⟩,
  ⟨157, 28, 8, 53174822995961765272507214806307966231324477858⟩,
  ⟨157, 129, 8, 137440301310598031240919040705824330992325231061⟩,
  ⟨181, 19, 8, 2683270617914571770011691911698453784635576326133189265⟩,
  ⟨181, 162, 8, 2790025087203899434557699859245838994283148373899101427⟩,
  ⟨193, 81, 8, 6444645209893645278234295038383054372316310397404535873600⟩,
  ⟨193, 112, 8, 4145623481490651212814992264825206784847441811595785392191⟩,
  ⟨229, 107, 7, 338054414611422788311890752505170416447840760219001028415649354224604⟩]

def l12_1 : List (Nat × Nat) := []

theorem a12_1 : (g12_1).all (G33.approved 12 1 11) = true := by decide +kernel

theorem s12_1_0 : G33.spanB (G33.checked g12_1 l12_1) 0 128 = true := by decide +kernel

theorem s12_1_128 : G33.spanB (G33.checked g12_1 l12_1) 128 128 = true := by decide +kernel

theorem s12_1_256 : G33.spanB (G33.checked g12_1 l12_1) 256 128 = true := by decide +kernel

theorem s12_1_384 : G33.spanB (G33.checked g12_1 l12_1) 384 128 = true := by decide +kernel

theorem s12_1_512 : G33.spanB (G33.checked g12_1 l12_1) 512 128 = true := by decide +kernel

theorem s12_1_640 : G33.spanB (G33.checked g12_1 l12_1) 640 128 = true := by decide +kernel

theorem s12_1_768 : G33.spanB (G33.checked g12_1 l12_1) 768 128 = true := by decide +kernel

theorem s12_1_896 : G33.spanB (G33.checked g12_1 l12_1) 896 128 = true := by decide +kernel

theorem s12_1_1024 : G33.spanB (G33.checked g12_1 l12_1) 1024 128 = true := by decide +kernel

theorem s12_1_1152 : G33.spanB (G33.checked g12_1 l12_1) 1152 128 = true := by decide +kernel

theorem s12_1_1280 : G33.spanB (G33.checked g12_1 l12_1) 1280 128 = true := by decide +kernel

theorem s12_1_1408 : G33.spanB (G33.checked g12_1 l12_1) 1408 128 = true := by decide +kernel

theorem s12_1_1536 : G33.spanB (G33.checked g12_1 l12_1) 1536 128 = true := by decide +kernel

theorem e12_1 : ∀ j, j < 1664 → G33.checked g12_1 l12_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s12_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s12_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s12_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s12_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s12_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s12_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s12_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s12_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s12_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s12_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s12_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s12_1_1408 (by omega) (by omega)
  exact G33.readSpan s12_1_1536 (by omega) (by omega)

theorem shut12_1 : G33.Shut 11 (12, 1) :=
  G33.finish (G33.packCert g12_1 a12_1 e12_1) (by
    intro t ht
    simp [l12_1] at ht)

def g12_2 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 96276644108⟩,
  ⟨37, 31, 10, 71613566275⟩,
  ⟨61, 11, 9, 288618383766719267⟩,
  ⟨61, 50, 9, 38299293966401668⟩,
  ⟨73, 27, 9, 5017531991240971229513⟩,
  ⟨73, 46, 9, 1921965336199653982274⟩,
  ⟨97, 22, 9, 23095471614564292570321533980⟩,
  ⟨97, 75, 9, 139041359011524716689617854580⟩,
  ⟨109, 33, 8, 507863664736394783188921520016944⟩,
  ⟨109, 76, 8, 25569310481363634206547344628769⟩,
  ⟨157, 28, 8, 50048737388294817614183442593198515292271065878⟩,
  ⟨157, 129, 8, 58829742289168403729764340211618335530388853776⟩,
  ⟨181, 19, 8, 149713120750778638662306166306292272724945635540734338⟩,
  ⟨181, 162, 8, 2318269090281113765809446067068832677035085237244662979⟩,
  ⟨193, 81, 8, 6280645635734246272703049821441382404311180190876548881068⟩,
  ⟨193, 112, 8, 10201490400222569821740169574459876773477898033398795114257⟩,
  ⟨229, 107, 7, 58412019963438138701831449843478078229036172150286995365644302263360⟩,
  ⟨229, 122, 7, 33780710952133211790101518789482159828366339022481751695132747169859⟩,
  ⟨241, 64, 7, 2556278180393711751420861637853455747573438114586417268319347419309965453⟩]

def l12_2 : List (Nat × Nat) := []

theorem a12_2 : (g12_2).all (G33.approved 12 2 11) = true := by decide +kernel

theorem s12_2_0 : G33.spanB (G33.checked g12_2 l12_2) 0 128 = true := by decide +kernel

theorem s12_2_128 : G33.spanB (G33.checked g12_2 l12_2) 128 128 = true := by decide +kernel

theorem s12_2_256 : G33.spanB (G33.checked g12_2 l12_2) 256 128 = true := by decide +kernel

theorem s12_2_384 : G33.spanB (G33.checked g12_2 l12_2) 384 128 = true := by decide +kernel

theorem s12_2_512 : G33.spanB (G33.checked g12_2 l12_2) 512 128 = true := by decide +kernel

theorem s12_2_640 : G33.spanB (G33.checked g12_2 l12_2) 640 128 = true := by decide +kernel

theorem s12_2_768 : G33.spanB (G33.checked g12_2 l12_2) 768 128 = true := by decide +kernel

theorem s12_2_896 : G33.spanB (G33.checked g12_2 l12_2) 896 128 = true := by decide +kernel

theorem s12_2_1024 : G33.spanB (G33.checked g12_2 l12_2) 1024 128 = true := by decide +kernel

theorem s12_2_1152 : G33.spanB (G33.checked g12_2 l12_2) 1152 128 = true := by decide +kernel

theorem s12_2_1280 : G33.spanB (G33.checked g12_2 l12_2) 1280 128 = true := by decide +kernel

theorem s12_2_1408 : G33.spanB (G33.checked g12_2 l12_2) 1408 128 = true := by decide +kernel

theorem s12_2_1536 : G33.spanB (G33.checked g12_2 l12_2) 1536 128 = true := by decide +kernel

theorem e12_2 : ∀ j, j < 1664 → G33.checked g12_2 l12_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s12_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s12_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s12_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s12_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s12_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s12_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s12_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s12_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s12_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s12_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s12_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s12_2_1408 (by omega) (by omega)
  exact G33.readSpan s12_2_1536 (by omega) (by omega)

theorem shut12_2 : G33.Shut 11 (12, 2) :=
  G33.finish (G33.packCert g12_2 a12_2 e12_2) (by
    intro t ht
    simp [l12_2] at ht)

def g12_3 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 71555327024⟩,
  ⟨37, 31, 10, 64961474661⟩,
  ⟨61, 11, 9, 1373745221078200328⟩,
  ⟨61, 50, 9, 921013671251281606⟩,
  ⟨73, 27, 9, 3579957647053561934384⟩,
  ⟨73, 46, 9, 4780626548345253554920⟩,
  ⟨97, 22, 9, 93477966942722785361774511201⟩,
  ⟨97, 75, 9, 14856575004485752871897586482⟩,
  ⟨109, 33, 8, 88990250625258916038749604761621⟩,
  ⟨109, 76, 8, 381367450436453319373476274618552⟩,
  ⟨157, 28, 8, 29640512005498096571859009953190306038293761034⟩,
  ⟨157, 129, 8, 3083814231669728481155921124055361615852212268⟩,
  ⟨181, 19, 8, 1704918087480684512088231073406245839062543577289737472⟩,
  ⟨181, 162, 8, 708278892258645789961021094138207763677572660319497434⟩,
  ⟨193, 81, 8, 1374702530254548827674180347155331018587541706143649244864⟩,
  ⟨193, 112, 8, 7998167007859370687102229280316804432344239692303847948420⟩,
  ⟨229, 107, 7, 64510662997231620292879950488629528283803947356620009173500663687169⟩]

def l12_3 : List (Nat × Nat) := []

theorem a12_3 : (g12_3).all (G33.approved 12 3 11) = true := by decide +kernel

theorem s12_3_0 : G33.spanB (G33.checked g12_3 l12_3) 0 128 = true := by decide +kernel

theorem s12_3_128 : G33.spanB (G33.checked g12_3 l12_3) 128 128 = true := by decide +kernel

theorem s12_3_256 : G33.spanB (G33.checked g12_3 l12_3) 256 128 = true := by decide +kernel

theorem s12_3_384 : G33.spanB (G33.checked g12_3 l12_3) 384 128 = true := by decide +kernel

theorem s12_3_512 : G33.spanB (G33.checked g12_3 l12_3) 512 128 = true := by decide +kernel

theorem s12_3_640 : G33.spanB (G33.checked g12_3 l12_3) 640 128 = true := by decide +kernel

theorem s12_3_768 : G33.spanB (G33.checked g12_3 l12_3) 768 128 = true := by decide +kernel

theorem s12_3_896 : G33.spanB (G33.checked g12_3 l12_3) 896 128 = true := by decide +kernel

theorem s12_3_1024 : G33.spanB (G33.checked g12_3 l12_3) 1024 128 = true := by decide +kernel

theorem s12_3_1152 : G33.spanB (G33.checked g12_3 l12_3) 1152 128 = true := by decide +kernel

theorem s12_3_1280 : G33.spanB (G33.checked g12_3 l12_3) 1280 128 = true := by decide +kernel

theorem s12_3_1408 : G33.spanB (G33.checked g12_3 l12_3) 1408 128 = true := by decide +kernel

theorem s12_3_1536 : G33.spanB (G33.checked g12_3 l12_3) 1536 128 = true := by decide +kernel

theorem e12_3 : ∀ j, j < 1664 → G33.checked g12_3 l12_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s12_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s12_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s12_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s12_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s12_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s12_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s12_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s12_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s12_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s12_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s12_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s12_3_1408 (by omega) (by omega)
  exact G33.readSpan s12_3_1536 (by omega) (by omega)

theorem shut12_3 : G33.Shut 11 (12, 3) :=
  G33.finish (G33.packCert g12_3 a12_3 e12_3) (by
    intro t ht
    simp [l12_3] at ht)

end QEG

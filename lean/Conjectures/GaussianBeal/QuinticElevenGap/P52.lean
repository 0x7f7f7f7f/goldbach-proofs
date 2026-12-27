import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 33+4i, 33+5i, 33+6i, 33+7i, 33+8i, 33+9i, 33+10i, 33+11i, 33+12i, 33+13i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g33_4 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 123621212740⟩,
  ⟨37, 31, 10, 68766995050⟩,
  ⟨61, 11, 9, 289180989854859826⟩,
  ⟨61, 50, 9, 951009107527985⟩,
  ⟨73, 27, 9, 8414237359592412046628⟩,
  ⟨73, 46, 9, 4727213260444483524768⟩,
  ⟨97, 22, 9, 4048090183411913345354361820⟩,
  ⟨97, 75, 9, 119483039480790704982183647105⟩,
  ⟨109, 33, 8, 418649968486022692532834208370786⟩,
  ⟨109, 76, 8, 16610839447268358468131596624674⟩,
  ⟨157, 28, 8, 166534147867778590734620356844345576682043343648⟩,
  ⟨157, 129, 8, 24147184450962385260656806221453871456652106051⟩,
  ⟨181, 19, 8, 2698797794019514690363029343456484925206068493218089172⟩,
  ⟨181, 162, 8, 817881584254918839478076315015198320519072300111432454⟩,
  ⟨193, 81, 8, 4321972798947543746466043137445943169284789573485821703189⟩,
  ⟨193, 112, 8, 1582720688515721643227504134438648562457355714555187072014⟩,
  ⟨229, 107, 7, 14476893883318961303402045863464989215882643572002659028970740733200⟩]

def l33_4 : List (Nat × Nat) := []

theorem a33_4 : (g33_4).all (G33.approved 33 4 11) = true := by decide +kernel

theorem s33_4_0 : G33.spanB (G33.checked g33_4 l33_4) 0 128 = true := by decide +kernel

theorem s33_4_128 : G33.spanB (G33.checked g33_4 l33_4) 128 128 = true := by decide +kernel

theorem s33_4_256 : G33.spanB (G33.checked g33_4 l33_4) 256 128 = true := by decide +kernel

theorem s33_4_384 : G33.spanB (G33.checked g33_4 l33_4) 384 128 = true := by decide +kernel

theorem s33_4_512 : G33.spanB (G33.checked g33_4 l33_4) 512 128 = true := by decide +kernel

theorem s33_4_640 : G33.spanB (G33.checked g33_4 l33_4) 640 128 = true := by decide +kernel

theorem s33_4_768 : G33.spanB (G33.checked g33_4 l33_4) 768 128 = true := by decide +kernel

theorem s33_4_896 : G33.spanB (G33.checked g33_4 l33_4) 896 128 = true := by decide +kernel

theorem s33_4_1024 : G33.spanB (G33.checked g33_4 l33_4) 1024 128 = true := by decide +kernel

theorem s33_4_1152 : G33.spanB (G33.checked g33_4 l33_4) 1152 128 = true := by decide +kernel

theorem s33_4_1280 : G33.spanB (G33.checked g33_4 l33_4) 1280 128 = true := by decide +kernel

theorem s33_4_1408 : G33.spanB (G33.checked g33_4 l33_4) 1408 128 = true := by decide +kernel

theorem s33_4_1536 : G33.spanB (G33.checked g33_4 l33_4) 1536 128 = true := by decide +kernel

theorem e33_4 : ∀ j, j < 1664 → G33.checked g33_4 l33_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s33_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s33_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s33_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s33_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s33_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s33_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s33_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s33_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s33_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s33_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s33_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s33_4_1408 (by omega) (by omega)
  exact G33.readSpan s33_4_1536 (by omega) (by omega)

theorem shut33_4 : G33.Shut 11 (33, 4) :=
  G33.finish (G33.packCert g33_4 a33_4 e33_4) (by
    intro t ht
    simp [l33_4] at ht)

def g33_5 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 90415661193⟩,
  ⟨37, 31, 10, 109003164194⟩,
  ⟨61, 11, 9, 1239618005210603529⟩,
  ⟨61, 50, 9, 1229485310019217672⟩,
  ⟨73, 27, 9, 8047464833799917815169⟩,
  ⟨73, 46, 9, 2405575522276334126092⟩,
  ⟨97, 22, 9, 60780976050897307662650967095⟩,
  ⟨97, 75, 9, 9904172331765665814202315313⟩,
  ⟨109, 33, 8, 123608119730747906220096810254536⟩,
  ⟨109, 76, 8, 36603541804409774878313322961547⟩,
  ⟨157, 28, 8, 62085677646881079212706577339780810323523809799⟩,
  ⟨157, 129, 8, 166632719817047675010651417659030275135517065608⟩,
  ⟨181, 19, 8, 503423014414298073017204255576087166807972859082702896⟩,
  ⟨181, 162, 8, 2032213830686732935622787376674034001235587488203215440⟩,
  ⟨193, 81, 8, 8632681410538878233086087946632491372984657378172722087622⟩,
  ⟨193, 112, 8, 7478581233631370002326867529672628725363839248319834792077⟩,
  ⟨229, 107, 7, 402935523718972399989633778703226650681374604145712792893550093669452⟩,
  ⟨229, 122, 7, 485322138526533062736084904833987358166214735873780912912810911699997⟩,
  ⟨241, 64, 7, 180308255006545630407253705873573079379697322425890311759285302677833010⟩]

def l33_5 : List (Nat × Nat) := []

theorem a33_5 : (g33_5).all (G33.approved 33 5 11) = true := by decide +kernel

theorem s33_5_0 : G33.spanB (G33.checked g33_5 l33_5) 0 128 = true := by decide +kernel

theorem s33_5_128 : G33.spanB (G33.checked g33_5 l33_5) 128 128 = true := by decide +kernel

theorem s33_5_256 : G33.spanB (G33.checked g33_5 l33_5) 256 128 = true := by decide +kernel

theorem s33_5_384 : G33.spanB (G33.checked g33_5 l33_5) 384 128 = true := by decide +kernel

theorem s33_5_512 : G33.spanB (G33.checked g33_5 l33_5) 512 128 = true := by decide +kernel

theorem s33_5_640 : G33.spanB (G33.checked g33_5 l33_5) 640 128 = true := by decide +kernel

theorem s33_5_768 : G33.spanB (G33.checked g33_5 l33_5) 768 128 = true := by decide +kernel

theorem s33_5_896 : G33.spanB (G33.checked g33_5 l33_5) 896 128 = true := by decide +kernel

theorem s33_5_1024 : G33.spanB (G33.checked g33_5 l33_5) 1024 128 = true := by decide +kernel

theorem s33_5_1152 : G33.spanB (G33.checked g33_5 l33_5) 1152 128 = true := by decide +kernel

theorem s33_5_1280 : G33.spanB (G33.checked g33_5 l33_5) 1280 128 = true := by decide +kernel

theorem s33_5_1408 : G33.spanB (G33.checked g33_5 l33_5) 1408 128 = true := by decide +kernel

theorem s33_5_1536 : G33.spanB (G33.checked g33_5 l33_5) 1536 128 = true := by decide +kernel

theorem e33_5 : ∀ j, j < 1664 → G33.checked g33_5 l33_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s33_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s33_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s33_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s33_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s33_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s33_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s33_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s33_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s33_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s33_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s33_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s33_5_1408 (by omega) (by omega)
  exact G33.readSpan s33_5_1536 (by omega) (by omega)

theorem shut33_5 : G33.Shut 11 (33, 5) :=
  G33.finish (G33.packCert g33_5 a33_5 e33_5) (by
    intro t ht
    simp [l33_5] at ht)

def g33_6 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 77319957208⟩,
  ⟨37, 31, 10, 73358778790⟩,
  ⟨61, 11, 9, 1276035479590248621⟩,
  ⟨61, 50, 9, 1337717523566825613⟩,
  ⟨73, 27, 9, 1192342709014253619257⟩,
  ⟨73, 46, 9, 60571629494693054529⟩,
  ⟨97, 22, 9, 2561500789462583126999014944⟩,
  ⟨97, 75, 9, 261142373214653776867551298⟩,
  ⟨109, 33, 8, 507080199585290615445975003562138⟩,
  ⟨109, 76, 8, 355160432422227890847272169507146⟩,
  ⟨157, 28, 8, 11646630217080461157990919617943658361929604244⟩,
  ⟨157, 129, 8, 47655349778928166326416861975526378351767733298⟩,
  ⟨181, 19, 8, 808497592943986612962760419347855823932221679981303904⟩,
  ⟨181, 162, 8, 395657909170431588809173223572044970816381333820147922⟩,
  ⟨193, 81, 8, 8049229855567584621566459975318840743902224382968324989093⟩,
  ⟨193, 112, 8, 7380944566388045136296417004489605161862061729214756391341⟩,
  ⟨229, 107, 7, 505514838631721866616917939228302364803850549942535269281768445968394⟩,
  ⟨229, 122, 7, 470219386760979467562272516216077744803985454272798968509120697874694⟩]

def l33_6 : List (Nat × Nat) := []

theorem a33_6 : (g33_6).all (G33.approved 33 6 11) = true := by decide +kernel

theorem s33_6_0 : G33.spanB (G33.checked g33_6 l33_6) 0 128 = true := by decide +kernel

theorem s33_6_128 : G33.spanB (G33.checked g33_6 l33_6) 128 128 = true := by decide +kernel

theorem s33_6_256 : G33.spanB (G33.checked g33_6 l33_6) 256 128 = true := by decide +kernel

theorem s33_6_384 : G33.spanB (G33.checked g33_6 l33_6) 384 128 = true := by decide +kernel

theorem s33_6_512 : G33.spanB (G33.checked g33_6 l33_6) 512 128 = true := by decide +kernel

theorem s33_6_640 : G33.spanB (G33.checked g33_6 l33_6) 640 128 = true := by decide +kernel

theorem s33_6_768 : G33.spanB (G33.checked g33_6 l33_6) 768 128 = true := by decide +kernel

theorem s33_6_896 : G33.spanB (G33.checked g33_6 l33_6) 896 128 = true := by decide +kernel

theorem s33_6_1024 : G33.spanB (G33.checked g33_6 l33_6) 1024 128 = true := by decide +kernel

theorem s33_6_1152 : G33.spanB (G33.checked g33_6 l33_6) 1152 128 = true := by decide +kernel

theorem s33_6_1280 : G33.spanB (G33.checked g33_6 l33_6) 1280 128 = true := by decide +kernel

theorem s33_6_1408 : G33.spanB (G33.checked g33_6 l33_6) 1408 128 = true := by decide +kernel

theorem s33_6_1536 : G33.spanB (G33.checked g33_6 l33_6) 1536 128 = true := by decide +kernel

theorem e33_6 : ∀ j, j < 1664 → G33.checked g33_6 l33_6 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s33_6_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s33_6_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s33_6_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s33_6_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s33_6_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s33_6_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s33_6_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s33_6_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s33_6_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s33_6_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s33_6_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s33_6_1408 (by omega) (by omega)
  exact G33.readSpan s33_6_1536 (by omega) (by omega)

theorem shut33_6 : G33.Shut 11 (33, 6) :=
  G33.finish (G33.packCert g33_6 a33_6 e33_6) (by
    intro t ht
    simp [l33_6] at ht)

def g33_7 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 9848526983⟩,
  ⟨37, 31, 10, 92646592514⟩,
  ⟨61, 11, 9, 216317917686509568⟩,
  ⟨61, 50, 9, 108475105466098852⟩,
  ⟨73, 27, 9, 4209976859513008951333⟩,
  ⟨73, 46, 9, 2068636702444840593927⟩,
  ⟨97, 22, 9, 115219480978931831999397234234⟩,
  ⟨97, 75, 9, 74079555823254701506482709184⟩,
  ⟨109, 33, 8, 53917327995385081034756955817927⟩,
  ⟨109, 76, 8, 96351141808699941631406766622232⟩,
  ⟨157, 28, 8, 74261572717700865581061119375073322030776751168⟩,
  ⟨157, 129, 8, 17182768327405006128995408948668048504837833020⟩,
  ⟨181, 19, 8, 677631818506780910068673105407840271305851514321484314⟩,
  ⟨181, 162, 8, 1797401528421415455153887561665167144537155215168659720⟩,
  ⟨193, 81, 8, 6303938407732546630472748420024394841893163928525901416156⟩,
  ⟨193, 112, 8, 6669674757444445778198052142801018145118693867184112282142⟩]

def l33_7 : List (Nat × Nat) := []

theorem a33_7 : (g33_7).all (G33.approved 33 7 11) = true := by decide +kernel

theorem s33_7_0 : G33.spanB (G33.checked g33_7 l33_7) 0 128 = true := by decide +kernel

theorem s33_7_128 : G33.spanB (G33.checked g33_7 l33_7) 128 128 = true := by decide +kernel

theorem s33_7_256 : G33.spanB (G33.checked g33_7 l33_7) 256 128 = true := by decide +kernel

theorem s33_7_384 : G33.spanB (G33.checked g33_7 l33_7) 384 128 = true := by decide +kernel

theorem s33_7_512 : G33.spanB (G33.checked g33_7 l33_7) 512 128 = true := by decide +kernel

theorem s33_7_640 : G33.spanB (G33.checked g33_7 l33_7) 640 128 = true := by decide +kernel

theorem s33_7_768 : G33.spanB (G33.checked g33_7 l33_7) 768 128 = true := by decide +kernel

theorem s33_7_896 : G33.spanB (G33.checked g33_7 l33_7) 896 128 = true := by decide +kernel

theorem s33_7_1024 : G33.spanB (G33.checked g33_7 l33_7) 1024 128 = true := by decide +kernel

theorem s33_7_1152 : G33.spanB (G33.checked g33_7 l33_7) 1152 128 = true := by decide +kernel

theorem s33_7_1280 : G33.spanB (G33.checked g33_7 l33_7) 1280 128 = true := by decide +kernel

theorem s33_7_1408 : G33.spanB (G33.checked g33_7 l33_7) 1408 128 = true := by decide +kernel

theorem s33_7_1536 : G33.spanB (G33.checked g33_7 l33_7) 1536 128 = true := by decide +kernel

theorem e33_7 : ∀ j, j < 1664 → G33.checked g33_7 l33_7 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s33_7_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s33_7_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s33_7_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s33_7_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s33_7_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s33_7_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s33_7_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s33_7_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s33_7_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s33_7_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s33_7_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s33_7_1408 (by omega) (by omega)
  exact G33.readSpan s33_7_1536 (by omega) (by omega)

theorem shut33_7 : G33.Shut 11 (33, 7) :=
  G33.finish (G33.packCert g33_7 a33_7 e33_7) (by
    intro t ht
    simp [l33_7] at ht)

def g33_8 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 13043770690⟩,
  ⟨37, 31, 10, 9742504996⟩,
  ⟨61, 11, 9, 1195726597358092429⟩,
  ⟨61, 50, 9, 72058043671751936⟩,
  ⟨73, 27, 9, 2728316738730371187913⟩,
  ⟨73, 46, 9, 215192750293779493250⟩,
  ⟨97, 22, 9, 107866702104070013240786084138⟩,
  ⟨97, 75, 9, 133853029458955238932417910925⟩,
  ⟨109, 33, 8, 81545745394770704942985676412180⟩,
  ⟨109, 76, 8, 451284697686327999375553054408742⟩,
  ⟨157, 28, 8, 148837118838990163529424955224296534006054258690⟩,
  ⟨157, 129, 8, 24367251526180673866158693201215587313670773064⟩,
  ⟨181, 19, 8, 1749781751203194839966020213955963375300006446606870536⟩,
  ⟨181, 162, 8, 246246025593207103913848564552318578873979138553772842⟩,
  ⟨193, 81, 8, 3931623597726959089833654126670713331494736167509509080230⟩,
  ⟨193, 112, 8, 796919756826097194531656347980416107756319629446214688052⟩,
  ⟨229, 107, 7, 444857886058257352463678391658796716945826938820632359970413145014433⟩]

def l33_8 : List (Nat × Nat) := []

theorem a33_8 : (g33_8).all (G33.approved 33 8 11) = true := by decide +kernel

theorem s33_8_0 : G33.spanB (G33.checked g33_8 l33_8) 0 128 = true := by decide +kernel

theorem s33_8_128 : G33.spanB (G33.checked g33_8 l33_8) 128 128 = true := by decide +kernel

theorem s33_8_256 : G33.spanB (G33.checked g33_8 l33_8) 256 128 = true := by decide +kernel

theorem s33_8_384 : G33.spanB (G33.checked g33_8 l33_8) 384 128 = true := by decide +kernel

theorem s33_8_512 : G33.spanB (G33.checked g33_8 l33_8) 512 128 = true := by decide +kernel

theorem s33_8_640 : G33.spanB (G33.checked g33_8 l33_8) 640 128 = true := by decide +kernel

theorem s33_8_768 : G33.spanB (G33.checked g33_8 l33_8) 768 128 = true := by decide +kernel

theorem s33_8_896 : G33.spanB (G33.checked g33_8 l33_8) 896 128 = true := by decide +kernel

theorem s33_8_1024 : G33.spanB (G33.checked g33_8 l33_8) 1024 128 = true := by decide +kernel

theorem s33_8_1152 : G33.spanB (G33.checked g33_8 l33_8) 1152 128 = true := by decide +kernel

theorem s33_8_1280 : G33.spanB (G33.checked g33_8 l33_8) 1280 128 = true := by decide +kernel

theorem s33_8_1408 : G33.spanB (G33.checked g33_8 l33_8) 1408 128 = true := by decide +kernel

theorem s33_8_1536 : G33.spanB (G33.checked g33_8 l33_8) 1536 128 = true := by decide +kernel

theorem e33_8 : ∀ j, j < 1664 → G33.checked g33_8 l33_8 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s33_8_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s33_8_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s33_8_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s33_8_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s33_8_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s33_8_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s33_8_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s33_8_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s33_8_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s33_8_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s33_8_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s33_8_1408 (by omega) (by omega)
  exact G33.readSpan s33_8_1536 (by omega) (by omega)

theorem shut33_8 : G33.Shut 11 (33, 8) :=
  G33.finish (G33.packCert g33_8 a33_8 e33_8) (by
    intro t ht
    simp [l33_8] at ht)

def g33_9 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 52078859674⟩,
  ⟨37, 31, 10, 40139601664⟩,
  ⟨61, 11, 9, 594483983952249920⟩,
  ⟨61, 50, 9, 1752474268973154392⟩,
  ⟨73, 27, 9, 485785401994503840768⟩,
  ⟨73, 46, 9, 7638467513223500274515⟩,
  ⟨97, 22, 9, 2482094992818802343865876802⟩,
  ⟨97, 75, 9, 5539471731418081267142199360⟩,
  ⟨109, 33, 8, 494393338786247387250052802699648⟩,
  ⟨109, 76, 8, 506501370916866443328265730147665⟩,
  ⟨157, 28, 8, 117080722651824928168735947856846338473521750077⟩,
  ⟨157, 129, 8, 4357890256886119813446073895616897110868813056⟩,
  ⟨181, 19, 8, 1538644023625034627948257590240039737542708164906225670⟩,
  ⟨181, 162, 8, 2318270811853987115747444463242098646214987756261610564⟩,
  ⟨193, 81, 8, 3264988233593659811793653599903177587901908548783238682672⟩,
  ⟨193, 112, 8, 5497257577787814028252494274912631647976125861124925390861⟩]

def l33_9 : List (Nat × Nat) := []

theorem a33_9 : (g33_9).all (G33.approved 33 9 11) = true := by decide +kernel

theorem s33_9_0 : G33.spanB (G33.checked g33_9 l33_9) 0 128 = true := by decide +kernel

theorem s33_9_128 : G33.spanB (G33.checked g33_9 l33_9) 128 128 = true := by decide +kernel

theorem s33_9_256 : G33.spanB (G33.checked g33_9 l33_9) 256 128 = true := by decide +kernel

theorem s33_9_384 : G33.spanB (G33.checked g33_9 l33_9) 384 128 = true := by decide +kernel

theorem s33_9_512 : G33.spanB (G33.checked g33_9 l33_9) 512 128 = true := by decide +kernel

theorem s33_9_640 : G33.spanB (G33.checked g33_9 l33_9) 640 128 = true := by decide +kernel

theorem s33_9_768 : G33.spanB (G33.checked g33_9 l33_9) 768 128 = true := by decide +kernel

theorem s33_9_896 : G33.spanB (G33.checked g33_9 l33_9) 896 128 = true := by decide +kernel

theorem s33_9_1024 : G33.spanB (G33.checked g33_9 l33_9) 1024 128 = true := by decide +kernel

theorem s33_9_1152 : G33.spanB (G33.checked g33_9 l33_9) 1152 128 = true := by decide +kernel

theorem s33_9_1280 : G33.spanB (G33.checked g33_9 l33_9) 1280 128 = true := by decide +kernel

theorem s33_9_1408 : G33.spanB (G33.checked g33_9 l33_9) 1408 128 = true := by decide +kernel

theorem s33_9_1536 : G33.spanB (G33.checked g33_9 l33_9) 1536 128 = true := by decide +kernel

theorem e33_9 : ∀ j, j < 1664 → G33.checked g33_9 l33_9 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s33_9_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s33_9_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s33_9_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s33_9_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s33_9_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s33_9_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s33_9_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s33_9_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s33_9_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s33_9_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s33_9_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s33_9_1408 (by omega) (by omega)
  exact G33.readSpan s33_9_1536 (by omega) (by omega)

theorem shut33_9 : G33.Shut 11 (33, 9) :=
  G33.finish (G33.packCert g33_9 a33_9 e33_9) (by
    intro t ht
    simp [l33_9] at ht)

def g33_10 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 16743794376⟩,
  ⟨37, 31, 10, 99053997589⟩,
  ⟨61, 11, 9, 1790210581310342348⟩,
  ⟨61, 50, 9, 1373745221078200328⟩,
  ⟨73, 27, 9, 2595568738776138860936⟩,
  ⟨73, 46, 9, 3793690925656793210940⟩,
  ⟨97, 22, 9, 61987166462953948351398789252⟩,
  ⟨97, 75, 9, 114356197494416779239247005882⟩,
  ⟨109, 33, 8, 566739651453469154718096764815360⟩,
  ⟨109, 76, 8, 206205250904079884900161323837448⟩,
  ⟨157, 28, 8, 102552868538451587513692841731604528369482335267⟩,
  ⟨157, 129, 8, 25807054013310163973753292444318228801401755655⟩,
  ⟨181, 19, 8, 829983118426033496467124721666344907769751850217588705⟩,
  ⟨181, 162, 8, 289612817228668217978422486522393428274382363141940874⟩,
  ⟨193, 81, 8, 3894130149719934384988764480880185937872142551082232447761⟩,
  ⟨193, 112, 8, 6423122731881392399074541863562251672266461538075624884868⟩,
  ⟨229, 107, 7, 241053461111954850455250303942262392256349931966257630545721271897669⟩,
  ⟨229, 122, 7, 664338091026608389931437429501937001597058268471795193690283715906827⟩,
  ⟨241, 64, 7, 1107798202234240685428312973371336083359765852844183384585537744184836476⟩]

def l33_10 : List (Nat × Nat) := []

theorem a33_10 : (g33_10).all (G33.approved 33 10 11) = true := by decide +kernel

theorem s33_10_0 : G33.spanB (G33.checked g33_10 l33_10) 0 128 = true := by decide +kernel

theorem s33_10_128 : G33.spanB (G33.checked g33_10 l33_10) 128 128 = true := by decide +kernel

theorem s33_10_256 : G33.spanB (G33.checked g33_10 l33_10) 256 128 = true := by decide +kernel

theorem s33_10_384 : G33.spanB (G33.checked g33_10 l33_10) 384 128 = true := by decide +kernel

theorem s33_10_512 : G33.spanB (G33.checked g33_10 l33_10) 512 128 = true := by decide +kernel

theorem s33_10_640 : G33.spanB (G33.checked g33_10 l33_10) 640 128 = true := by decide +kernel

theorem s33_10_768 : G33.spanB (G33.checked g33_10 l33_10) 768 128 = true := by decide +kernel

theorem s33_10_896 : G33.spanB (G33.checked g33_10 l33_10) 896 128 = true := by decide +kernel

theorem s33_10_1024 : G33.spanB (G33.checked g33_10 l33_10) 1024 128 = true := by decide +kernel

theorem s33_10_1152 : G33.spanB (G33.checked g33_10 l33_10) 1152 128 = true := by decide +kernel

theorem s33_10_1280 : G33.spanB (G33.checked g33_10 l33_10) 1280 128 = true := by decide +kernel

theorem s33_10_1408 : G33.spanB (G33.checked g33_10 l33_10) 1408 128 = true := by decide +kernel

theorem s33_10_1536 : G33.spanB (G33.checked g33_10 l33_10) 1536 128 = true := by decide +kernel

theorem e33_10 : ∀ j, j < 1664 → G33.checked g33_10 l33_10 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s33_10_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s33_10_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s33_10_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s33_10_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s33_10_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s33_10_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s33_10_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s33_10_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s33_10_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s33_10_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s33_10_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s33_10_1408 (by omega) (by omega)
  exact G33.readSpan s33_10_1536 (by omega) (by omega)

theorem shut33_10 : G33.Shut 11 (33, 10) :=
  G33.finish (G33.packCert g33_10 a33_10 e33_10) (by
    intro t ht
    simp [l33_10] at ht)

def g33_11 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 46006609920⟩,
  ⟨37, 31, 10, 6648789004⟩,
  ⟨61, 11, 9, 1063567616133453526⟩,
  ⟨61, 50, 9, 288618383766719267⟩,
  ⟨73, 27, 9, 6450925638230548794⟩,
  ⟨73, 46, 9, 4814652127975501103220⟩,
  ⟨97, 22, 9, 28359098631189663360118506112⟩,
  ⟨97, 75, 9, 104639783245430526952011351274⟩,
  ⟨109, 33, 8, 367085213334742642329431117510800⟩,
  ⟨109, 76, 8, 7731163579137463670203572158854⟩,
  ⟨157, 28, 8, 6739851408741242331764316286319873353404395557⟩,
  ⟨157, 129, 8, 20895802516615146698940338125480190613437690565⟩,
  ⟨181, 19, 8, 24988756246849090777736397533163361998864852236485126⟩,
  ⟨181, 162, 8, 48662501067352160436090355212018296692052883270864641⟩,
  ⟨193, 81, 8, 787420065760734481059375863032784158131516323961670474056⟩,
  ⟨193, 112, 8, 3163271484009365306446924230304209830292824460343594213024⟩,
  ⟨229, 107, 7, 262941935662416055648801742954834682782612587960782126256343824211044⟩,
  ⟨229, 122, 7, 598173817294769150589913994626835989183169840910447603827186570953307⟩]

def l33_11 : List (Nat × Nat) := []

theorem a33_11 : (g33_11).all (G33.approved 33 11 11) = true := by decide +kernel

theorem s33_11_0 : G33.spanB (G33.checked g33_11 l33_11) 0 128 = true := by decide +kernel

theorem s33_11_128 : G33.spanB (G33.checked g33_11 l33_11) 128 128 = true := by decide +kernel

theorem s33_11_256 : G33.spanB (G33.checked g33_11 l33_11) 256 128 = true := by decide +kernel

theorem s33_11_384 : G33.spanB (G33.checked g33_11 l33_11) 384 128 = true := by decide +kernel

theorem s33_11_512 : G33.spanB (G33.checked g33_11 l33_11) 512 128 = true := by decide +kernel

theorem s33_11_640 : G33.spanB (G33.checked g33_11 l33_11) 640 128 = true := by decide +kernel

theorem s33_11_768 : G33.spanB (G33.checked g33_11 l33_11) 768 128 = true := by decide +kernel

theorem s33_11_896 : G33.spanB (G33.checked g33_11 l33_11) 896 128 = true := by decide +kernel

theorem s33_11_1024 : G33.spanB (G33.checked g33_11 l33_11) 1024 128 = true := by decide +kernel

theorem s33_11_1152 : G33.spanB (G33.checked g33_11 l33_11) 1152 128 = true := by decide +kernel

theorem s33_11_1280 : G33.spanB (G33.checked g33_11 l33_11) 1280 128 = true := by decide +kernel

theorem s33_11_1408 : G33.spanB (G33.checked g33_11 l33_11) 1408 128 = true := by decide +kernel

theorem s33_11_1536 : G33.spanB (G33.checked g33_11 l33_11) 1536 128 = true := by decide +kernel

theorem e33_11 : ∀ j, j < 1664 → G33.checked g33_11 l33_11 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s33_11_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s33_11_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s33_11_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s33_11_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s33_11_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s33_11_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s33_11_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s33_11_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s33_11_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s33_11_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s33_11_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s33_11_1408 (by omega) (by omega)
  exact G33.readSpan s33_11_1536 (by omega) (by omega)

theorem shut33_11 : G33.Shut 11 (33, 11) :=
  G33.finish (G33.packCert g33_11 a33_11 e33_11) (by
    intro t ht
    simp [l33_11] at ht)

def g33_12 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 64961474661⟩,
  ⟨37, 31, 10, 17822688022⟩,
  ⟨61, 11, 9, 1603271122103063098⟩,
  ⟨61, 50, 9, 955159924716972899⟩,
  ⟨73, 27, 9, 4792717408779564237459⟩,
  ⟨73, 46, 9, 657538356078578828051⟩,
  ⟨97, 22, 9, 22903857121004596615316605584⟩,
  ⟨97, 75, 9, 82324330750202977733311627328⟩,
  ⟨109, 33, 8, 399766045253557673627454167059488⟩,
  ⟨109, 76, 8, 387026203330745492358455927798⟩,
  ⟨157, 28, 8, 45762680856417707029812792885754855800472642356⟩,
  ⟨157, 129, 8, 12178625989780362815100609275566819750548549664⟩,
  ⟨181, 19, 8, 98132911268077969671666835421135156374143831973118466⟩,
  ⟨181, 162, 8, 12092844741756913115213456356567457679268430352534754⟩,
  ⟨193, 81, 8, 1778080162545594493067004857521277551402449373045442732432⟩,
  ⟨193, 112, 8, 5106660620221257237799452669156556293884470431333336933416⟩,
  ⟨229, 107, 7, 45201319836173112902031683798592461336636477107219311834789028399171⟩,
  ⟨229, 122, 7, 221159386965475402983039845055376383985224576735831243567617072989543⟩,
  ⟨241, 64, 7, 1993075354658632748737349404319581458903283956666877789893187738429292738⟩,
  ⟨241, 177, 7, 726211438719909443447616667031600890947582259580809494965660266630504744⟩]

def l33_12 : List (Nat × Nat) := []

theorem a33_12 : (g33_12).all (G33.approved 33 12 11) = true := by decide +kernel

theorem s33_12_0 : G33.spanB (G33.checked g33_12 l33_12) 0 128 = true := by decide +kernel

theorem s33_12_128 : G33.spanB (G33.checked g33_12 l33_12) 128 128 = true := by decide +kernel

theorem s33_12_256 : G33.spanB (G33.checked g33_12 l33_12) 256 128 = true := by decide +kernel

theorem s33_12_384 : G33.spanB (G33.checked g33_12 l33_12) 384 128 = true := by decide +kernel

theorem s33_12_512 : G33.spanB (G33.checked g33_12 l33_12) 512 128 = true := by decide +kernel

theorem s33_12_640 : G33.spanB (G33.checked g33_12 l33_12) 640 128 = true := by decide +kernel

theorem s33_12_768 : G33.spanB (G33.checked g33_12 l33_12) 768 128 = true := by decide +kernel

theorem s33_12_896 : G33.spanB (G33.checked g33_12 l33_12) 896 128 = true := by decide +kernel

theorem s33_12_1024 : G33.spanB (G33.checked g33_12 l33_12) 1024 128 = true := by decide +kernel

theorem s33_12_1152 : G33.spanB (G33.checked g33_12 l33_12) 1152 128 = true := by decide +kernel

theorem s33_12_1280 : G33.spanB (G33.checked g33_12 l33_12) 1280 128 = true := by decide +kernel

theorem s33_12_1408 : G33.spanB (G33.checked g33_12 l33_12) 1408 128 = true := by decide +kernel

theorem s33_12_1536 : G33.spanB (G33.checked g33_12 l33_12) 1536 128 = true := by decide +kernel

theorem e33_12 : ∀ j, j < 1664 → G33.checked g33_12 l33_12 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s33_12_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s33_12_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s33_12_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s33_12_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s33_12_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s33_12_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s33_12_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s33_12_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s33_12_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s33_12_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s33_12_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s33_12_1408 (by omega) (by omega)
  exact G33.readSpan s33_12_1536 (by omega) (by omega)

theorem shut33_12 : G33.Shut 11 (33, 12) :=
  G33.finish (G33.packCert g33_12 a33_12 e33_12) (by
    intro t ht
    simp [l33_12] at ht)

def g33_13 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 71613566275⟩,
  ⟨37, 31, 10, 10742514593⟩,
  ⟨61, 11, 9, 604617091728933952⟩,
  ⟨61, 50, 9, 950596522229808⟩,
  ⟨73, 27, 9, 537558683001046698596⟩,
  ⟨73, 46, 9, 87929357781159085078⟩,
  ⟨97, 22, 9, 99170617689733078878650162567⟩,
  ⟨97, 75, 9, 40869362154748009321844787276⟩,
  ⟨109, 33, 8, 163452713362502187848955859767878⟩,
  ⟨109, 76, 8, 46220039428172553364249499969042⟩,
  ⟨157, 28, 8, 51522389374039025155333607042327527384168544530⟩,
  ⟨157, 129, 8, 115646868404830872983448166084778389853463511178⟩,
  ⟨181, 19, 8, 1006460603080448808958751861107683001144582321903575819⟩,
  ⟨181, 162, 8, 682916611129769319596486826499229154234765346908709082⟩,
  ⟨193, 81, 8, 1582472690790838842535505875244893180201631818021903696567⟩,
  ⟨193, 112, 8, 1668696576852378742209238356601309890810645221358058161542⟩]

def l33_13 : List (Nat × Nat) := []

theorem a33_13 : (g33_13).all (G33.approved 33 13 11) = true := by decide +kernel

theorem s33_13_0 : G33.spanB (G33.checked g33_13 l33_13) 0 128 = true := by decide +kernel

theorem s33_13_128 : G33.spanB (G33.checked g33_13 l33_13) 128 128 = true := by decide +kernel

theorem s33_13_256 : G33.spanB (G33.checked g33_13 l33_13) 256 128 = true := by decide +kernel

theorem s33_13_384 : G33.spanB (G33.checked g33_13 l33_13) 384 128 = true := by decide +kernel

theorem s33_13_512 : G33.spanB (G33.checked g33_13 l33_13) 512 128 = true := by decide +kernel

theorem s33_13_640 : G33.spanB (G33.checked g33_13 l33_13) 640 128 = true := by decide +kernel

theorem s33_13_768 : G33.spanB (G33.checked g33_13 l33_13) 768 128 = true := by decide +kernel

theorem s33_13_896 : G33.spanB (G33.checked g33_13 l33_13) 896 128 = true := by decide +kernel

theorem s33_13_1024 : G33.spanB (G33.checked g33_13 l33_13) 1024 128 = true := by decide +kernel

theorem s33_13_1152 : G33.spanB (G33.checked g33_13 l33_13) 1152 128 = true := by decide +kernel

theorem s33_13_1280 : G33.spanB (G33.checked g33_13 l33_13) 1280 128 = true := by decide +kernel

theorem s33_13_1408 : G33.spanB (G33.checked g33_13 l33_13) 1408 128 = true := by decide +kernel

theorem s33_13_1536 : G33.spanB (G33.checked g33_13 l33_13) 1536 128 = true := by decide +kernel

theorem e33_13 : ∀ j, j < 1664 → G33.checked g33_13 l33_13 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s33_13_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s33_13_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s33_13_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s33_13_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s33_13_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s33_13_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s33_13_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s33_13_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s33_13_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s33_13_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s33_13_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s33_13_1408 (by omega) (by omega)
  exact G33.readSpan s33_13_1536 (by omega) (by omega)

theorem shut33_13 : G33.Shut 11 (33, 13) :=
  G33.finish (G33.packCert g33_13 a33_13 e33_13) (by
    intro t ht
    simp [l33_13] at ht)

end QEG

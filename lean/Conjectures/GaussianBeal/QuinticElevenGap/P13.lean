import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 15+12i, 15+13i, 15+14i, 15+15i, 16+0i, 16+1i, 16+2i, 16+3i, 16+4i, 16+5i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g15_12 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 52078859674⟩,
  ⟨37, 31, 10, 36777329870⟩,
  ⟨61, 11, 9, 156662828856512512⟩,
  ⟨61, 50, 9, 468520613507764870⟩,
  ⟨73, 27, 9, 87929357781159085078⟩,
  ⟨73, 46, 9, 153054368656534031105⟩,
  ⟨97, 22, 9, 1551065606736047658585067855⟩,
  ⟨97, 75, 9, 119483039480790704982183647105⟩,
  ⟨109, 33, 8, 336244874813032752188755113214258⟩,
  ⟨109, 76, 8, 25569310481363634206547344628769⟩,
  ⟨157, 28, 8, 17737507640275085443154918531622904214325862664⟩,
  ⟨157, 129, 8, 5981358703418089773193257031228206795587062801⟩,
  ⟨181, 19, 8, 246246025593207103913848564552318578873979138553772842⟩,
  ⟨181, 162, 8, 629942441599400733289910077188632575567708579203987224⟩,
  ⟨193, 81, 8, 393157335111704125278494496944730969740655880252040472138⟩,
  ⟨193, 112, 8, 6798226737879856583107142665791855306391293814414346683501⟩,
  ⟨229, 107, 7, 148545253211160957979482298531344875253024480568246863465845746701312⟩]

def l15_12 : List (Nat × Nat) := []

theorem a15_12 : (g15_12).all (G33.approved 15 12 11) = true := by decide +kernel

theorem s15_12_0 : G33.spanB (G33.checked g15_12 l15_12) 0 128 = true := by decide +kernel

theorem s15_12_128 : G33.spanB (G33.checked g15_12 l15_12) 128 128 = true := by decide +kernel

theorem s15_12_256 : G33.spanB (G33.checked g15_12 l15_12) 256 128 = true := by decide +kernel

theorem s15_12_384 : G33.spanB (G33.checked g15_12 l15_12) 384 128 = true := by decide +kernel

theorem s15_12_512 : G33.spanB (G33.checked g15_12 l15_12) 512 128 = true := by decide +kernel

theorem s15_12_640 : G33.spanB (G33.checked g15_12 l15_12) 640 128 = true := by decide +kernel

theorem s15_12_768 : G33.spanB (G33.checked g15_12 l15_12) 768 128 = true := by decide +kernel

theorem s15_12_896 : G33.spanB (G33.checked g15_12 l15_12) 896 128 = true := by decide +kernel

theorem s15_12_1024 : G33.spanB (G33.checked g15_12 l15_12) 1024 128 = true := by decide +kernel

theorem s15_12_1152 : G33.spanB (G33.checked g15_12 l15_12) 1152 128 = true := by decide +kernel

theorem s15_12_1280 : G33.spanB (G33.checked g15_12 l15_12) 1280 128 = true := by decide +kernel

theorem s15_12_1408 : G33.spanB (G33.checked g15_12 l15_12) 1408 128 = true := by decide +kernel

theorem s15_12_1536 : G33.spanB (G33.checked g15_12 l15_12) 1536 128 = true := by decide +kernel

theorem e15_12 : ∀ j, j < 1664 → G33.checked g15_12 l15_12 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s15_12_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s15_12_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s15_12_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s15_12_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s15_12_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s15_12_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s15_12_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s15_12_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s15_12_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s15_12_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s15_12_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s15_12_1408 (by omega) (by omega)
  exact G33.readSpan s15_12_1536 (by omega) (by omega)

theorem shut15_12 : G33.Shut 11 (15, 12) :=
  G33.finish (G33.packCert g15_12 a15_12 e15_12) (by
    intro t ht
    simp [l15_12] at ht)

def g15_13 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 16743794376⟩,
  ⟨37, 31, 10, 18260110379⟩,
  ⟨61, 11, 9, 563468302961936⟩,
  ⟨61, 50, 9, 12790083061022752⟩,
  ⟨73, 27, 9, 657538356078578828051⟩,
  ⟨73, 46, 9, 3551635395061923993860⟩,
  ⟨97, 22, 9, 333780288764204729065763844⟩,
  ⟨97, 75, 9, 9904172331765665814202315313⟩,
  ⟨109, 33, 8, 83670597992894213152881155074425⟩,
  ⟨109, 76, 8, 381367450436453319373476274618552⟩,
  ⟨157, 28, 8, 286969738518145824185845020107450112542842883⟩,
  ⟨157, 129, 8, 166458534156960149998875200009099958704739764248⟩,
  ⟨181, 19, 8, 1797401528421415455153887561665167144537155215168659720⟩,
  ⟨181, 162, 8, 1620190820173968168989003136534925580073680034087937⟩,
  ⟨193, 81, 8, 8704798003823829136476112882801320271732530804591205570816⟩,
  ⟨193, 112, 8, 9852249250361331741695091817234262580356694437206512806880⟩,
  ⟨229, 107, 7, 242962148488581112649932265351083020580414396715014303639126547784705⟩,
  ⟨229, 122, 7, 192998560010227821823303526920818918951246585136809947778537043957001⟩]

def l15_13 : List (Nat × Nat) := []

theorem a15_13 : (g15_13).all (G33.approved 15 13 11) = true := by decide +kernel

theorem s15_13_0 : G33.spanB (G33.checked g15_13 l15_13) 0 128 = true := by decide +kernel

theorem s15_13_128 : G33.spanB (G33.checked g15_13 l15_13) 128 128 = true := by decide +kernel

theorem s15_13_256 : G33.spanB (G33.checked g15_13 l15_13) 256 128 = true := by decide +kernel

theorem s15_13_384 : G33.spanB (G33.checked g15_13 l15_13) 384 128 = true := by decide +kernel

theorem s15_13_512 : G33.spanB (G33.checked g15_13 l15_13) 512 128 = true := by decide +kernel

theorem s15_13_640 : G33.spanB (G33.checked g15_13 l15_13) 640 128 = true := by decide +kernel

theorem s15_13_768 : G33.spanB (G33.checked g15_13 l15_13) 768 128 = true := by decide +kernel

theorem s15_13_896 : G33.spanB (G33.checked g15_13 l15_13) 896 128 = true := by decide +kernel

theorem s15_13_1024 : G33.spanB (G33.checked g15_13 l15_13) 1024 128 = true := by decide +kernel

theorem s15_13_1152 : G33.spanB (G33.checked g15_13 l15_13) 1152 128 = true := by decide +kernel

theorem s15_13_1280 : G33.spanB (G33.checked g15_13 l15_13) 1280 128 = true := by decide +kernel

theorem s15_13_1408 : G33.spanB (G33.checked g15_13 l15_13) 1408 128 = true := by decide +kernel

theorem s15_13_1536 : G33.spanB (G33.checked g15_13 l15_13) 1536 128 = true := by decide +kernel

theorem e15_13 : ∀ j, j < 1664 → G33.checked g15_13 l15_13 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s15_13_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s15_13_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s15_13_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s15_13_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s15_13_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s15_13_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s15_13_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s15_13_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s15_13_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s15_13_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s15_13_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s15_13_1408 (by omega) (by omega)
  exact G33.readSpan s15_13_1536 (by omega) (by omega)

theorem shut15_13 : G33.Shut 11 (15, 13) :=
  G33.finish (G33.packCert g15_13 a15_13 e15_13) (by
    intro t ht
    simp [l15_13] at ht)

def g15_14 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 46006609920⟩,
  ⟨37, 31, 10, 29356015634⟩,
  ⟨61, 11, 9, 229108037791757344⟩,
  ⟨61, 50, 9, 669198516234592352⟩,
  ⟨73, 27, 9, 4814652127975501103220⟩,
  ⟨73, 46, 9, 376007390538536519682⟩,
  ⟨97, 22, 9, 56964747322276977756544207374⟩,
  ⟨97, 75, 9, 261142373214653776867551298⟩,
  ⟨109, 33, 8, 94768049934157039347237984145417⟩,
  ⟨109, 76, 8, 16642257227175271927845246105698⟩,
  ⟨157, 28, 8, 4109360979752849092444928892710450074568442017⟩,
  ⟨157, 129, 8, 116730313436370813723855881243002038201592070272⟩,
  ⟨181, 19, 8, 395657909170431588809173223572044970816381333820147922⟩,
  ⟨181, 162, 8, 2324196827408494127623643795919244029299721612342329472⟩,
  ⟨193, 81, 8, 258520363209403925579712897537798769562432418891513856199⟩,
  ⟨193, 112, 8, 3360798639498861229389052622210197221800860386018638043969⟩,
  ⟨229, 107, 7, 482083515254383136651038824451114776858748206373295339354768389196946⟩]

def l15_14 : List (Nat × Nat) := []

theorem a15_14 : (g15_14).all (G33.approved 15 14 11) = true := by decide +kernel

theorem s15_14_0 : G33.spanB (G33.checked g15_14 l15_14) 0 128 = true := by decide +kernel

theorem s15_14_128 : G33.spanB (G33.checked g15_14 l15_14) 128 128 = true := by decide +kernel

theorem s15_14_256 : G33.spanB (G33.checked g15_14 l15_14) 256 128 = true := by decide +kernel

theorem s15_14_384 : G33.spanB (G33.checked g15_14 l15_14) 384 128 = true := by decide +kernel

theorem s15_14_512 : G33.spanB (G33.checked g15_14 l15_14) 512 128 = true := by decide +kernel

theorem s15_14_640 : G33.spanB (G33.checked g15_14 l15_14) 640 128 = true := by decide +kernel

theorem s15_14_768 : G33.spanB (G33.checked g15_14 l15_14) 768 128 = true := by decide +kernel

theorem s15_14_896 : G33.spanB (G33.checked g15_14 l15_14) 896 128 = true := by decide +kernel

theorem s15_14_1024 : G33.spanB (G33.checked g15_14 l15_14) 1024 128 = true := by decide +kernel

theorem s15_14_1152 : G33.spanB (G33.checked g15_14 l15_14) 1152 128 = true := by decide +kernel

theorem s15_14_1280 : G33.spanB (G33.checked g15_14 l15_14) 1280 128 = true := by decide +kernel

theorem s15_14_1408 : G33.spanB (G33.checked g15_14 l15_14) 1408 128 = true := by decide +kernel

theorem s15_14_1536 : G33.spanB (G33.checked g15_14 l15_14) 1536 128 = true := by decide +kernel

theorem e15_14 : ∀ j, j < 1664 → G33.checked g15_14 l15_14 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s15_14_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s15_14_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s15_14_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s15_14_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s15_14_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s15_14_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s15_14_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s15_14_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s15_14_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s15_14_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s15_14_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s15_14_1408 (by omega) (by omega)
  exact G33.readSpan s15_14_1536 (by omega) (by omega)

theorem shut15_14 : G33.Shut 11 (15, 14) :=
  G33.finish (G33.packCert g15_14 a15_14 e15_14) (by
    intro t ht
    simp [l15_14] at ht)

def g15_15 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 64961474661⟩,
  ⟨37, 31, 10, 104258352273⟩,
  ⟨61, 11, 9, 82190738863137793⟩,
  ⟨61, 50, 9, 883277358914093651⟩,
  ⟨73, 27, 9, 3793690925656793210940⟩,
  ⟨73, 46, 9, 643240874749110788352⟩,
  ⟨97, 22, 9, 95143076018432509207541579824⟩,
  ⟨97, 75, 9, 74079555823254701506482709184⟩,
  ⟨109, 33, 8, 93274004336369293244742506709192⟩,
  ⟨109, 76, 8, 609428635648191612111003468475776⟩,
  ⟨157, 28, 8, 48659545729127077580830555680716880219604009088⟩,
  ⟨157, 129, 8, 99468219733387531960228347034070811285299724352⟩,
  ⟨181, 19, 8, 2032213830686732935622787376674034001235587488203215440⟩,
  ⟨181, 162, 8, 591555591662007534316778881664065914796494231034832124⟩,
  ⟨193, 81, 8, 10715739478188679752343020229997419001481653413224565851145⟩,
  ⟨193, 112, 8, 6891280263122027524609778384270328079231314425802434809865⟩,
  ⟨229, 107, 7, 15753303972547362058222728405750674079891380309504048710061845528699⟩]

def l15_15 : List (Nat × Nat) := []

theorem a15_15 : (g15_15).all (G33.approved 15 15 11) = true := by decide +kernel

theorem s15_15_0 : G33.spanB (G33.checked g15_15 l15_15) 0 128 = true := by decide +kernel

theorem s15_15_128 : G33.spanB (G33.checked g15_15 l15_15) 128 128 = true := by decide +kernel

theorem s15_15_256 : G33.spanB (G33.checked g15_15 l15_15) 256 128 = true := by decide +kernel

theorem s15_15_384 : G33.spanB (G33.checked g15_15 l15_15) 384 128 = true := by decide +kernel

theorem s15_15_512 : G33.spanB (G33.checked g15_15 l15_15) 512 128 = true := by decide +kernel

theorem s15_15_640 : G33.spanB (G33.checked g15_15 l15_15) 640 128 = true := by decide +kernel

theorem s15_15_768 : G33.spanB (G33.checked g15_15 l15_15) 768 128 = true := by decide +kernel

theorem s15_15_896 : G33.spanB (G33.checked g15_15 l15_15) 896 128 = true := by decide +kernel

theorem s15_15_1024 : G33.spanB (G33.checked g15_15 l15_15) 1024 128 = true := by decide +kernel

theorem s15_15_1152 : G33.spanB (G33.checked g15_15 l15_15) 1152 128 = true := by decide +kernel

theorem s15_15_1280 : G33.spanB (G33.checked g15_15 l15_15) 1280 128 = true := by decide +kernel

theorem s15_15_1408 : G33.spanB (G33.checked g15_15 l15_15) 1408 128 = true := by decide +kernel

theorem s15_15_1536 : G33.spanB (G33.checked g15_15 l15_15) 1536 128 = true := by decide +kernel

theorem e15_15 : ∀ j, j < 1664 → G33.checked g15_15 l15_15 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s15_15_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s15_15_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s15_15_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s15_15_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s15_15_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s15_15_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s15_15_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s15_15_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s15_15_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s15_15_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s15_15_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s15_15_1408 (by omega) (by omega)
  exact G33.readSpan s15_15_1536 (by omega) (by omega)

theorem shut15_15 : G33.Shut 11 (15, 15) :=
  G33.finish (G33.packCert g15_15 a15_15 e15_15) (by
    intro t ht
    simp [l15_15] at ht)

def g16_0 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 40139601664⟩,
  ⟨37, 31, 10, 40139601664⟩,
  ⟨61, 11, 9, 289180989854859826⟩,
  ⟨61, 50, 9, 289180989854859826⟩,
  ⟨73, 27, 9, 11309735114307971424⟩,
  ⟨73, 46, 9, 11309735114307971424⟩,
  ⟨97, 22, 9, 1559541798184799316178179944⟩,
  ⟨97, 75, 9, 1559541798184799316178179944⟩,
  ⟨109, 33, 8, 111802857565338404018058686931137⟩,
  ⟨109, 76, 8, 111802857565338404018058686931137⟩,
  ⟨157, 28, 8, 62085677646881079212706577339780810323523809799⟩,
  ⟨157, 129, 8, 62085677646881079212706577339780810323523809799⟩,
  ⟨181, 19, 8, 2539906121875022761228297268201511252370069927208478092⟩,
  ⟨181, 162, 8, 2539906121875022761228297268201511252370069927208478092⟩,
  ⟨193, 81, 8, 7287415203670170517672745500114205383491827722436862809094⟩,
  ⟨193, 112, 8, 7287415203670170517672745500114205383491827722436862809094⟩,
  ⟨229, 107, 7, 307169686507824000391353552216064286873260799239962826425549812013169⟩,
  ⟨229, 122, 7, 307169686507824000391353552216064286873260799239962826425549812013169⟩]

def l16_0 : List (Nat × Nat) := []

theorem a16_0 : (g16_0).all (G33.approved 16 0 11) = true := by decide +kernel

theorem s16_0_0 : G33.spanB (G33.checked g16_0 l16_0) 0 128 = true := by decide +kernel

theorem s16_0_128 : G33.spanB (G33.checked g16_0 l16_0) 128 128 = true := by decide +kernel

theorem s16_0_256 : G33.spanB (G33.checked g16_0 l16_0) 256 128 = true := by decide +kernel

theorem s16_0_384 : G33.spanB (G33.checked g16_0 l16_0) 384 128 = true := by decide +kernel

theorem s16_0_512 : G33.spanB (G33.checked g16_0 l16_0) 512 128 = true := by decide +kernel

theorem s16_0_640 : G33.spanB (G33.checked g16_0 l16_0) 640 128 = true := by decide +kernel

theorem s16_0_768 : G33.spanB (G33.checked g16_0 l16_0) 768 128 = true := by decide +kernel

theorem s16_0_896 : G33.spanB (G33.checked g16_0 l16_0) 896 128 = true := by decide +kernel

theorem s16_0_1024 : G33.spanB (G33.checked g16_0 l16_0) 1024 128 = true := by decide +kernel

theorem s16_0_1152 : G33.spanB (G33.checked g16_0 l16_0) 1152 128 = true := by decide +kernel

theorem s16_0_1280 : G33.spanB (G33.checked g16_0 l16_0) 1280 128 = true := by decide +kernel

theorem s16_0_1408 : G33.spanB (G33.checked g16_0 l16_0) 1408 128 = true := by decide +kernel

theorem s16_0_1536 : G33.spanB (G33.checked g16_0 l16_0) 1536 128 = true := by decide +kernel

theorem e16_0 : ∀ j, j < 1664 → G33.checked g16_0 l16_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s16_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s16_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s16_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s16_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s16_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s16_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s16_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s16_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s16_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s16_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s16_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s16_0_1408 (by omega) (by omega)
  exact G33.readSpan s16_0_1536 (by omega) (by omega)

theorem shut16_0 : G33.Shut 11 (16, 0) :=
  G33.finish (G33.packCert g16_0 a16_0 e16_0) (by
    intro t ht
    simp [l16_0] at ht)

def g16_1 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 9742504996⟩,
  ⟨37, 31, 10, 99053997589⟩,
  ⟨61, 11, 9, 1239618005210603529⟩,
  ⟨61, 50, 9, 468520613507764870⟩,
  ⟨73, 27, 9, 1411248103568632422181⟩,
  ⟨73, 46, 9, 1296701423000696435908⟩,
  ⟨97, 22, 9, 40869362154748009321844787276⟩,
  ⟨97, 75, 9, 11535575195864282903063429448⟩,
  ⟨109, 33, 8, 334680199941382779427446386383384⟩,
  ⟨109, 76, 8, 492571086474707018172565221574881⟩,
  ⟨157, 28, 8, 11646630217080461157990919617943658361929604244⟩,
  ⟨157, 129, 8, 166534147867778590734620356844345576682043343648⟩,
  ⟨181, 19, 8, 438929910161461234736584722358454858744915428611461399⟩,
  ⟨181, 162, 8, 425759920239926622052791789152678369543587003922125906⟩,
  ⟨193, 81, 8, 4977548757669761021236463873924611941748748582537432993540⟩,
  ⟨193, 112, 8, 1692392152110633498778711106202565119915729522739664478680⟩,
  ⟨229, 107, 7, 221159386965475402983039845055376383985224576735831243567617072989543⟩,
  ⟨229, 122, 7, 35889106836388635711018563966705903900062203699857550230118727458896⟩]

def l16_1 : List (Nat × Nat) := []

theorem a16_1 : (g16_1).all (G33.approved 16 1 11) = true := by decide +kernel

theorem s16_1_0 : G33.spanB (G33.checked g16_1 l16_1) 0 128 = true := by decide +kernel

theorem s16_1_128 : G33.spanB (G33.checked g16_1 l16_1) 128 128 = true := by decide +kernel

theorem s16_1_256 : G33.spanB (G33.checked g16_1 l16_1) 256 128 = true := by decide +kernel

theorem s16_1_384 : G33.spanB (G33.checked g16_1 l16_1) 384 128 = true := by decide +kernel

theorem s16_1_512 : G33.spanB (G33.checked g16_1 l16_1) 512 128 = true := by decide +kernel

theorem s16_1_640 : G33.spanB (G33.checked g16_1 l16_1) 640 128 = true := by decide +kernel

theorem s16_1_768 : G33.spanB (G33.checked g16_1 l16_1) 768 128 = true := by decide +kernel

theorem s16_1_896 : G33.spanB (G33.checked g16_1 l16_1) 896 128 = true := by decide +kernel

theorem s16_1_1024 : G33.spanB (G33.checked g16_1 l16_1) 1024 128 = true := by decide +kernel

theorem s16_1_1152 : G33.spanB (G33.checked g16_1 l16_1) 1152 128 = true := by decide +kernel

theorem s16_1_1280 : G33.spanB (G33.checked g16_1 l16_1) 1280 128 = true := by decide +kernel

theorem s16_1_1408 : G33.spanB (G33.checked g16_1 l16_1) 1408 128 = true := by decide +kernel

theorem s16_1_1536 : G33.spanB (G33.checked g16_1 l16_1) 1536 128 = true := by decide +kernel

theorem e16_1 : ∀ j, j < 1664 → G33.checked g16_1 l16_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s16_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s16_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s16_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s16_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s16_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s16_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s16_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s16_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s16_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s16_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s16_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s16_1_1408 (by omega) (by omega)
  exact G33.readSpan s16_1_1536 (by omega) (by omega)

theorem shut16_1 : G33.Shut 11 (16, 1) :=
  G33.finish (G33.packCert g16_1 a16_1 e16_1) (by
    intro t ht
    simp [l16_1] at ht)

def g16_2 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 92646592514⟩,
  ⟨37, 31, 10, 6648789004⟩,
  ⟨61, 11, 9, 1276035479590248621⟩,
  ⟨61, 50, 9, 12790083061022752⟩,
  ⟨73, 27, 9, 2658639180022775181469⟩,
  ⟨73, 46, 9, 6826606703815942367232⟩,
  ⟨97, 22, 9, 82324330750202977733311627328⟩,
  ⟨97, 75, 9, 120985367535822317944806848523⟩,
  ⟨109, 33, 8, 238793683348706957236184988074759⟩,
  ⟨109, 76, 8, 187874816465361356768785197302114⟩,
  ⟨157, 28, 8, 74261572717700865581061119375073322030776751168⟩,
  ⟨157, 129, 8, 99296886301335325892503439994171339904884376228⟩,
  ⟨181, 19, 8, 2701033820680725213173070037645703134111514740801525332⟩,
  ⟨181, 162, 8, 206715285457905217094445542095969743715462792555421929⟩,
  ⟨193, 81, 8, 3019234997952893257560997378512209472269065289282716075016⟩,
  ⟨193, 112, 8, 3058930425181305775302469746936780819857099029052872416920⟩,
  ⟨229, 107, 7, 598173817294769150589913994626835989183169840910447603827186570953307⟩]

def l16_2 : List (Nat × Nat) := []

theorem a16_2 : (g16_2).all (G33.approved 16 2 11) = true := by decide +kernel

theorem s16_2_0 : G33.spanB (G33.checked g16_2 l16_2) 0 128 = true := by decide +kernel

theorem s16_2_128 : G33.spanB (G33.checked g16_2 l16_2) 128 128 = true := by decide +kernel

theorem s16_2_256 : G33.spanB (G33.checked g16_2 l16_2) 256 128 = true := by decide +kernel

theorem s16_2_384 : G33.spanB (G33.checked g16_2 l16_2) 384 128 = true := by decide +kernel

theorem s16_2_512 : G33.spanB (G33.checked g16_2 l16_2) 512 128 = true := by decide +kernel

theorem s16_2_640 : G33.spanB (G33.checked g16_2 l16_2) 640 128 = true := by decide +kernel

theorem s16_2_768 : G33.spanB (G33.checked g16_2 l16_2) 768 128 = true := by decide +kernel

theorem s16_2_896 : G33.spanB (G33.checked g16_2 l16_2) 896 128 = true := by decide +kernel

theorem s16_2_1024 : G33.spanB (G33.checked g16_2 l16_2) 1024 128 = true := by decide +kernel

theorem s16_2_1152 : G33.spanB (G33.checked g16_2 l16_2) 1152 128 = true := by decide +kernel

theorem s16_2_1280 : G33.spanB (G33.checked g16_2 l16_2) 1280 128 = true := by decide +kernel

theorem s16_2_1408 : G33.spanB (G33.checked g16_2 l16_2) 1408 128 = true := by decide +kernel

theorem s16_2_1536 : G33.spanB (G33.checked g16_2 l16_2) 1536 128 = true := by decide +kernel

theorem e16_2 : ∀ j, j < 1664 → G33.checked g16_2 l16_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s16_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s16_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s16_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s16_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s16_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s16_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s16_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s16_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s16_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s16_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s16_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s16_2_1408 (by omega) (by omega)
  exact G33.readSpan s16_2_1536 (by omega) (by omega)

theorem shut16_2 : G33.Shut 11 (16, 2) :=
  G33.finish (G33.packCert g16_2 a16_2 e16_2) (by
    intro t ht
    simp [l16_2] at ht)

def g16_3 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 73358778790⟩,
  ⟨37, 31, 10, 17822688022⟩,
  ⟨61, 11, 9, 216317917686509568⟩,
  ⟨61, 50, 9, 669198516234592352⟩,
  ⟨73, 27, 9, 2071387388616267469833⟩,
  ⟨73, 46, 9, 5405527654548002844419⟩,
  ⟨97, 22, 9, 104639783245430526952011351274⟩,
  ⟨97, 75, 9, 79315319644837829467618476325⟩,
  ⟨109, 33, 8, 297267572869758349733689570311794⟩,
  ⟨109, 76, 8, 163452713362502187848955859767878⟩,
  ⟨157, 28, 8, 148837118838990163529424955224296534006054258690⟩,
  ⟨157, 129, 8, 149666142023599952980044794337085626587173390532⟩,
  ⟨181, 19, 8, 44874908871917779898845184727203950565108505428996⟩,
  ⟨181, 162, 8, 1641958194210281611418570084624750604671535269286251618⟩,
  ⟨193, 81, 8, 214762172195263951072718368293061436734757097853062087726⟩,
  ⟨193, 112, 8, 9268925336241114564280411846173900039592697952037888872530⟩,
  ⟨229, 107, 7, 664338091026608389931437429501937001597058268471795193690283715906827⟩,
  ⟨229, 122, 7, 96847946694670317710575256739340160267867982257023054997726943877504⟩]

def l16_3 : List (Nat × Nat) := []

theorem a16_3 : (g16_3).all (G33.approved 16 3 11) = true := by decide +kernel

theorem s16_3_0 : G33.spanB (G33.checked g16_3 l16_3) 0 128 = true := by decide +kernel

theorem s16_3_128 : G33.spanB (G33.checked g16_3 l16_3) 128 128 = true := by decide +kernel

theorem s16_3_256 : G33.spanB (G33.checked g16_3 l16_3) 256 128 = true := by decide +kernel

theorem s16_3_384 : G33.spanB (G33.checked g16_3 l16_3) 384 128 = true := by decide +kernel

theorem s16_3_512 : G33.spanB (G33.checked g16_3 l16_3) 512 128 = true := by decide +kernel

theorem s16_3_640 : G33.spanB (G33.checked g16_3 l16_3) 640 128 = true := by decide +kernel

theorem s16_3_768 : G33.spanB (G33.checked g16_3 l16_3) 768 128 = true := by decide +kernel

theorem s16_3_896 : G33.spanB (G33.checked g16_3 l16_3) 896 128 = true := by decide +kernel

theorem s16_3_1024 : G33.spanB (G33.checked g16_3 l16_3) 1024 128 = true := by decide +kernel

theorem s16_3_1152 : G33.spanB (G33.checked g16_3 l16_3) 1152 128 = true := by decide +kernel

theorem s16_3_1280 : G33.spanB (G33.checked g16_3 l16_3) 1280 128 = true := by decide +kernel

theorem s16_3_1408 : G33.spanB (G33.checked g16_3 l16_3) 1408 128 = true := by decide +kernel

theorem s16_3_1536 : G33.spanB (G33.checked g16_3 l16_3) 1536 128 = true := by decide +kernel

theorem e16_3 : ∀ j, j < 1664 → G33.checked g16_3 l16_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s16_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s16_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s16_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s16_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s16_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s16_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s16_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s16_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s16_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s16_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s16_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s16_3_1408 (by omega) (by omega)
  exact G33.readSpan s16_3_1536 (by omega) (by omega)

theorem shut16_3 : G33.Shut 11 (16, 3) :=
  G33.finish (G33.packCert g16_3 a16_3 e16_3) (by
    intro t ht
    simp [l16_3] at ht)

def g16_4 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 109003164194⟩,
  ⟨37, 31, 10, 10742514593⟩,
  ⟨61, 11, 9, 1195726597358092429⟩,
  ⟨61, 50, 9, 883277358914093651⟩,
  ⟨73, 27, 9, 120606546741086521527⟩,
  ⟨73, 46, 9, 2827013329070809191136⟩,
  ⟨97, 22, 9, 114356197494416779239247005882⟩,
  ⟨97, 75, 9, 35049380573128481008218290248⟩,
  ⟨109, 33, 8, 170845938579744570213554092513964⟩,
  ⟨109, 76, 8, 399766045253557673627454167059488⟩,
  ⟨157, 28, 8, 117080722651824928168735947856846338473521750077⟩,
  ⟨157, 129, 8, 114453014573225049127687875119285278766817944360⟩,
  ⟨181, 19, 8, 591555591662007534316778881664065914796494231034832124⟩,
  ⟨181, 162, 8, 297892224377877365782636171597641836014993507527603338⟩,
  ⟨193, 81, 8, 9317784859275729231352399089305123684860254845392790956548⟩,
  ⟨193, 112, 8, 6755507680737548435172380720181937781496237725448768869794⟩,
  ⟨229, 107, 7, 72876724938913647482656689431985211548183666673009250906523170376866⟩]

def l16_4 : List (Nat × Nat) := []

theorem a16_4 : (g16_4).all (G33.approved 16 4 11) = true := by decide +kernel

theorem s16_4_0 : G33.spanB (G33.checked g16_4 l16_4) 0 128 = true := by decide +kernel

theorem s16_4_128 : G33.spanB (G33.checked g16_4 l16_4) 128 128 = true := by decide +kernel

theorem s16_4_256 : G33.spanB (G33.checked g16_4 l16_4) 256 128 = true := by decide +kernel

theorem s16_4_384 : G33.spanB (G33.checked g16_4 l16_4) 384 128 = true := by decide +kernel

theorem s16_4_512 : G33.spanB (G33.checked g16_4 l16_4) 512 128 = true := by decide +kernel

theorem s16_4_640 : G33.spanB (G33.checked g16_4 l16_4) 640 128 = true := by decide +kernel

theorem s16_4_768 : G33.spanB (G33.checked g16_4 l16_4) 768 128 = true := by decide +kernel

theorem s16_4_896 : G33.spanB (G33.checked g16_4 l16_4) 896 128 = true := by decide +kernel

theorem s16_4_1024 : G33.spanB (G33.checked g16_4 l16_4) 1024 128 = true := by decide +kernel

theorem s16_4_1152 : G33.spanB (G33.checked g16_4 l16_4) 1152 128 = true := by decide +kernel

theorem s16_4_1280 : G33.spanB (G33.checked g16_4 l16_4) 1280 128 = true := by decide +kernel

theorem s16_4_1408 : G33.spanB (G33.checked g16_4 l16_4) 1408 128 = true := by decide +kernel

theorem s16_4_1536 : G33.spanB (G33.checked g16_4 l16_4) 1536 128 = true := by decide +kernel

theorem e16_4 : ∀ j, j < 1664 → G33.checked g16_4 l16_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s16_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s16_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s16_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s16_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s16_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s16_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s16_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s16_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s16_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s16_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s16_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s16_4_1408 (by omega) (by omega)
  exact G33.readSpan s16_4_1536 (by omega) (by omega)

theorem shut16_4 : G33.Shut 11 (16, 4) :=
  G33.finish (G33.packCert g16_4 a16_4 e16_4) (by
    intro t ht
    simp [l16_4] at ht)

def g16_5 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 68766995050⟩,
  ⟨37, 31, 10, 1393975625⟩,
  ⟨61, 11, 9, 594483983952249920⟩,
  ⟨61, 50, 9, 298751078958105122⟩,
  ⟨73, 27, 9, 2704211633350644011086⟩,
  ⟨73, 46, 9, 1256724517122068481097⟩,
  ⟨97, 22, 9, 5539471731418081267142199360⟩,
  ⟨97, 75, 9, 16596799681247298847411634304⟩,
  ⟨109, 33, 8, 179145523669573597535401557533704⟩,
  ⟨109, 76, 8, 367085213334742642329431117510800⟩,
  ⟨157, 28, 8, 102552868538451587513692841731604528369482335267⟩,
  ⟨157, 129, 8, 108861851398643915791708850944298119122343189820⟩,
  ⟨181, 19, 8, 2324196827408494127623643795919244029299721612342329472⟩,
  ⟨181, 162, 8, 59956689066190398027682362798980437434721620227785024⟩,
  ⟨193, 81, 8, 7077172787770423005847598405861501507827649626137527477347⟩,
  ⟨193, 112, 8, 490487631144667847592451894111971483351017808234601203145⟩,
  ⟨229, 107, 7, 115752833568977362524167892084322271409758037190745691379882118494349⟩]

def l16_5 : List (Nat × Nat) := []

theorem a16_5 : (g16_5).all (G33.approved 16 5 11) = true := by decide +kernel

theorem s16_5_0 : G33.spanB (G33.checked g16_5 l16_5) 0 128 = true := by decide +kernel

theorem s16_5_128 : G33.spanB (G33.checked g16_5 l16_5) 128 128 = true := by decide +kernel

theorem s16_5_256 : G33.spanB (G33.checked g16_5 l16_5) 256 128 = true := by decide +kernel

theorem s16_5_384 : G33.spanB (G33.checked g16_5 l16_5) 384 128 = true := by decide +kernel

theorem s16_5_512 : G33.spanB (G33.checked g16_5 l16_5) 512 128 = true := by decide +kernel

theorem s16_5_640 : G33.spanB (G33.checked g16_5 l16_5) 640 128 = true := by decide +kernel

theorem s16_5_768 : G33.spanB (G33.checked g16_5 l16_5) 768 128 = true := by decide +kernel

theorem s16_5_896 : G33.spanB (G33.checked g16_5 l16_5) 896 128 = true := by decide +kernel

theorem s16_5_1024 : G33.spanB (G33.checked g16_5 l16_5) 1024 128 = true := by decide +kernel

theorem s16_5_1152 : G33.spanB (G33.checked g16_5 l16_5) 1152 128 = true := by decide +kernel

theorem s16_5_1280 : G33.spanB (G33.checked g16_5 l16_5) 1280 128 = true := by decide +kernel

theorem s16_5_1408 : G33.spanB (G33.checked g16_5 l16_5) 1408 128 = true := by decide +kernel

theorem s16_5_1536 : G33.spanB (G33.checked g16_5 l16_5) 1536 128 = true := by decide +kernel

theorem e16_5 : ∀ j, j < 1664 → G33.checked g16_5 l16_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s16_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s16_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s16_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s16_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s16_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s16_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s16_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s16_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s16_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s16_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s16_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s16_5_1408 (by omega) (by omega)
  exact G33.readSpan s16_5_1536 (by omega) (by omega)

theorem shut16_5 : G33.Shut 11 (16, 5) :=
  G33.finish (G33.packCert g16_5 a16_5 e16_5) (by
    intro t ht
    simp [l16_5] at ht)

end QEG

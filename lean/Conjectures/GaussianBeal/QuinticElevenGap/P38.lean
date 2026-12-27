import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 27+4i, 27+5i, 27+6i, 27+7i, 27+8i, 27+9i, 27+10i, 27+11i, 27+12i, 27+13i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g27_4 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 19891106433⟩,
  ⟨37, 31, 10, 109003164194⟩,
  ⟨61, 11, 9, 594483983952249920⟩,
  ⟨61, 50, 9, 669198516234592352⟩,
  ⟨73, 27, 9, 1296701423000696435908⟩,
  ⟨73, 46, 9, 4792717408779564237459⟩,
  ⟨97, 22, 9, 50373750854901302928747594337⟩,
  ⟨97, 75, 9, 91803207086048836858889118804⟩,
  ⟨109, 33, 8, 357485093366153538551667189002404⟩,
  ⟨109, 76, 8, 204211217647823240795691923567627⟩,
  ⟨157, 28, 8, 253109451623979422855683630893211514248070214⟩,
  ⟨157, 129, 8, 74261572717700865581061119375073322030776751168⟩,
  ⟨181, 19, 8, 431507125514672134076520193170112223949184272864396598⟩,
  ⟨181, 162, 8, 1940717558308754276076055025450811572816259999962056369⟩,
  ⟨193, 81, 8, 6880306351445335633489567732097115571545829696893231436819⟩,
  ⟨193, 112, 8, 3139191445568182875794792503400358782743539342811933350283⟩,
  ⟨229, 107, 7, 58412019963438138701831449843478078229036172150286995365644302263360⟩]

def l27_4 : List (Nat × Nat) := []

theorem a27_4 : (g27_4).all (G33.approved 27 4 11) = true := by decide +kernel

theorem s27_4_0 : G33.spanB (G33.checked g27_4 l27_4) 0 128 = true := by decide +kernel

theorem s27_4_128 : G33.spanB (G33.checked g27_4 l27_4) 128 128 = true := by decide +kernel

theorem s27_4_256 : G33.spanB (G33.checked g27_4 l27_4) 256 128 = true := by decide +kernel

theorem s27_4_384 : G33.spanB (G33.checked g27_4 l27_4) 384 128 = true := by decide +kernel

theorem s27_4_512 : G33.spanB (G33.checked g27_4 l27_4) 512 128 = true := by decide +kernel

theorem s27_4_640 : G33.spanB (G33.checked g27_4 l27_4) 640 128 = true := by decide +kernel

theorem s27_4_768 : G33.spanB (G33.checked g27_4 l27_4) 768 128 = true := by decide +kernel

theorem s27_4_896 : G33.spanB (G33.checked g27_4 l27_4) 896 128 = true := by decide +kernel

theorem s27_4_1024 : G33.spanB (G33.checked g27_4 l27_4) 1024 128 = true := by decide +kernel

theorem s27_4_1152 : G33.spanB (G33.checked g27_4 l27_4) 1152 128 = true := by decide +kernel

theorem s27_4_1280 : G33.spanB (G33.checked g27_4 l27_4) 1280 128 = true := by decide +kernel

theorem s27_4_1408 : G33.spanB (G33.checked g27_4 l27_4) 1408 128 = true := by decide +kernel

theorem s27_4_1536 : G33.spanB (G33.checked g27_4 l27_4) 1536 128 = true := by decide +kernel

theorem e27_4 : ∀ j, j < 1664 → G33.checked g27_4 l27_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s27_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s27_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s27_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s27_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s27_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s27_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s27_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s27_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s27_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s27_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s27_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s27_4_1408 (by omega) (by omega)
  exact G33.readSpan s27_4_1536 (by omega) (by omega)

theorem shut27_4 : G33.Shut 11 (27, 4) :=
  G33.finish (G33.packCert g27_4 a27_4 e27_4) (by
    intro t ht
    simp [l27_4] at ht)

def g27_5 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 123621212740⟩,
  ⟨37, 31, 10, 73358778790⟩,
  ⟨61, 11, 9, 1790210581310342348⟩,
  ⟨61, 50, 9, 883277358914093651⟩,
  ⟨73, 27, 9, 11309735114307971424⟩,
  ⟨73, 46, 9, 6450925638230548794⟩,
  ⟨97, 22, 9, 49894846123303265566216842754⟩,
  ⟨97, 75, 9, 20440678486120149003908060548⟩,
  ⟨109, 33, 8, 498361488248156074004048370613252⟩,
  ⟨109, 76, 8, 276413441998823216785268488537662⟩,
  ⟨157, 28, 8, 25872378932048817704008294020171332603486964292⟩,
  ⟨157, 129, 8, 11646630217080461157990919617943658361929604244⟩,
  ⟨181, 19, 8, 769251888576280607373766043299348430727568924023636001⟩,
  ⟨181, 162, 8, 2161605545153936234349178269309810540449399303205614911⟩,
  ⟨193, 81, 8, 3171029599364211455925636287838190543881065865899712512250⟩,
  ⟨193, 112, 8, 6798226737879856583107142665791855306391293814414346683501⟩,
  ⟨229, 107, 7, 64510662997231620292879950488629528283803947356620009173500663687169⟩,
  ⟨229, 122, 7, 94874451887534896728832078525830305603523419130845694404889598431770⟩,
  ⟨241, 64, 7, 1776128543141669406260388759231260854541082348199938891043824321205175717⟩,
  ⟨241, 177, 7, 2486358091304952675484263306396659523202416861027898632319623463150031054⟩]

def l27_5 : List (Nat × Nat) := []

theorem a27_5 : (g27_5).all (G33.approved 27 5 11) = true := by decide +kernel

theorem s27_5_0 : G33.spanB (G33.checked g27_5 l27_5) 0 128 = true := by decide +kernel

theorem s27_5_128 : G33.spanB (G33.checked g27_5 l27_5) 128 128 = true := by decide +kernel

theorem s27_5_256 : G33.spanB (G33.checked g27_5 l27_5) 256 128 = true := by decide +kernel

theorem s27_5_384 : G33.spanB (G33.checked g27_5 l27_5) 384 128 = true := by decide +kernel

theorem s27_5_512 : G33.spanB (G33.checked g27_5 l27_5) 512 128 = true := by decide +kernel

theorem s27_5_640 : G33.spanB (G33.checked g27_5 l27_5) 640 128 = true := by decide +kernel

theorem s27_5_768 : G33.spanB (G33.checked g27_5 l27_5) 768 128 = true := by decide +kernel

theorem s27_5_896 : G33.spanB (G33.checked g27_5 l27_5) 896 128 = true := by decide +kernel

theorem s27_5_1024 : G33.spanB (G33.checked g27_5 l27_5) 1024 128 = true := by decide +kernel

theorem s27_5_1152 : G33.spanB (G33.checked g27_5 l27_5) 1152 128 = true := by decide +kernel

theorem s27_5_1280 : G33.spanB (G33.checked g27_5 l27_5) 1280 128 = true := by decide +kernel

theorem s27_5_1408 : G33.spanB (G33.checked g27_5 l27_5) 1408 128 = true := by decide +kernel

theorem s27_5_1536 : G33.spanB (G33.checked g27_5 l27_5) 1536 128 = true := by decide +kernel

theorem e27_5 : ∀ j, j < 1664 → G33.checked g27_5 l27_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s27_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s27_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s27_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s27_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s27_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s27_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s27_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s27_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s27_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s27_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s27_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s27_5_1408 (by omega) (by omega)
  exact G33.readSpan s27_5_1536 (by omega) (by omega)

theorem shut27_5 : G33.Shut 11 (27, 5) :=
  G33.finish (G33.packCert g27_5 a27_5 e27_5) (by
    intro t ht
    simp [l27_5] at ht)

def g27_6 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 90415661193⟩,
  ⟨37, 31, 10, 92646592514⟩,
  ⟨61, 11, 9, 1063567616133453526⟩,
  ⟨61, 50, 9, 298751078958105122⟩,
  ⟨73, 27, 9, 1411248103568632422181⟩,
  ⟨73, 46, 9, 2595568738776138860936⟩,
  ⟨97, 22, 9, 23329864984186832636912943184⟩,
  ⟨97, 75, 9, 79385334689752081963403720601⟩,
  ⟨109, 33, 8, 21234563475427803035440133499762⟩,
  ⟨109, 76, 8, 71052305476728445900742673697280⟩,
  ⟨157, 28, 8, 151491938626855916565114084202950293256810202122⟩,
  ⟨157, 129, 8, 62085677646881079212706577339780810323523809799⟩,
  ⟨181, 19, 8, 205805920331595352734530302209281873043354504688674377⟩,
  ⟨181, 162, 8, 54235642428971553298404485607279390686091494160358656⟩,
  ⟨193, 81, 8, 11389621291224863913093583352823996747248811578244497214528⟩,
  ⟨193, 112, 8, 9852249250361331741695091817234262580356694437206512806880⟩,
  ⟨229, 107, 7, 297667661463054452760952140929686375124248550514049547668258669675398⟩]

def l27_6 : List (Nat × Nat) := []

theorem a27_6 : (g27_6).all (G33.approved 27 6 11) = true := by decide +kernel

theorem s27_6_0 : G33.spanB (G33.checked g27_6 l27_6) 0 128 = true := by decide +kernel

theorem s27_6_128 : G33.spanB (G33.checked g27_6 l27_6) 128 128 = true := by decide +kernel

theorem s27_6_256 : G33.spanB (G33.checked g27_6 l27_6) 256 128 = true := by decide +kernel

theorem s27_6_384 : G33.spanB (G33.checked g27_6 l27_6) 384 128 = true := by decide +kernel

theorem s27_6_512 : G33.spanB (G33.checked g27_6 l27_6) 512 128 = true := by decide +kernel

theorem s27_6_640 : G33.spanB (G33.checked g27_6 l27_6) 640 128 = true := by decide +kernel

theorem s27_6_768 : G33.spanB (G33.checked g27_6 l27_6) 768 128 = true := by decide +kernel

theorem s27_6_896 : G33.spanB (G33.checked g27_6 l27_6) 896 128 = true := by decide +kernel

theorem s27_6_1024 : G33.spanB (G33.checked g27_6 l27_6) 1024 128 = true := by decide +kernel

theorem s27_6_1152 : G33.spanB (G33.checked g27_6 l27_6) 1152 128 = true := by decide +kernel

theorem s27_6_1280 : G33.spanB (G33.checked g27_6 l27_6) 1280 128 = true := by decide +kernel

theorem s27_6_1408 : G33.spanB (G33.checked g27_6 l27_6) 1408 128 = true := by decide +kernel

theorem s27_6_1536 : G33.spanB (G33.checked g27_6 l27_6) 1536 128 = true := by decide +kernel

theorem e27_6 : ∀ j, j < 1664 → G33.checked g27_6 l27_6 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s27_6_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s27_6_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s27_6_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s27_6_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s27_6_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s27_6_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s27_6_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s27_6_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s27_6_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s27_6_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s27_6_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s27_6_1408 (by omega) (by omega)
  exact G33.readSpan s27_6_1536 (by omega) (by omega)

theorem shut27_6 : G33.Shut 11 (27, 6) :=
  G33.finish (G33.packCert g27_6 a27_6 e27_6) (by
    intro t ht
    simp [l27_6] at ht)

def g27_7 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 77319957208⟩,
  ⟨37, 31, 10, 9742504996⟩,
  ⟨61, 11, 9, 1603271122103063098⟩,
  ⟨61, 50, 9, 226451025463193601⟩,
  ⟨73, 27, 9, 2658639180022775181469⟩,
  ⟨73, 46, 9, 485785401994503840768⟩,
  ⟨97, 22, 9, 50143388594986066453230805764⟩,
  ⟨97, 75, 9, 82703222778294630267965083657⟩,
  ⟨109, 33, 8, 46220039428172553364249499969042⟩,
  ⟨109, 76, 8, 447813113775751045174121944125826⟩,
  ⟨157, 28, 8, 99468219733387531960228347034070811285299724352⟩,
  ⟨157, 129, 8, 166534147867778590734620356844345576682043343648⟩,
  ⟨181, 19, 8, 2423710967019794327378733053950065675967141739105583616⟩,
  ⟨181, 162, 8, 1944543462224120279229943634319303714696395027375882384⟩,
  ⟨193, 81, 8, 1582014490120227497338225325732374581429654938680126149496⟩,
  ⟨193, 112, 8, 3360798639498861229389052622210197221800860386018638043969⟩,
  ⟨229, 107, 7, 539463046919940341877736909236024145852756375453152102450956021269192⟩,
  ⟨229, 122, 7, 270665779423560134371817539008124707291617545105488275684043621736578⟩,
  ⟨241, 64, 7, 1237786827161358190845624347234943994353319412780775008414866922803429504⟩]

def l27_7 : List (Nat × Nat) := []

theorem a27_7 : (g27_7).all (G33.approved 27 7 11) = true := by decide +kernel

theorem s27_7_0 : G33.spanB (G33.checked g27_7 l27_7) 0 128 = true := by decide +kernel

theorem s27_7_128 : G33.spanB (G33.checked g27_7 l27_7) 128 128 = true := by decide +kernel

theorem s27_7_256 : G33.spanB (G33.checked g27_7 l27_7) 256 128 = true := by decide +kernel

theorem s27_7_384 : G33.spanB (G33.checked g27_7 l27_7) 384 128 = true := by decide +kernel

theorem s27_7_512 : G33.spanB (G33.checked g27_7 l27_7) 512 128 = true := by decide +kernel

theorem s27_7_640 : G33.spanB (G33.checked g27_7 l27_7) 640 128 = true := by decide +kernel

theorem s27_7_768 : G33.spanB (G33.checked g27_7 l27_7) 768 128 = true := by decide +kernel

theorem s27_7_896 : G33.spanB (G33.checked g27_7 l27_7) 896 128 = true := by decide +kernel

theorem s27_7_1024 : G33.spanB (G33.checked g27_7 l27_7) 1024 128 = true := by decide +kernel

theorem s27_7_1152 : G33.spanB (G33.checked g27_7 l27_7) 1152 128 = true := by decide +kernel

theorem s27_7_1280 : G33.spanB (G33.checked g27_7 l27_7) 1280 128 = true := by decide +kernel

theorem s27_7_1408 : G33.spanB (G33.checked g27_7 l27_7) 1408 128 = true := by decide +kernel

theorem s27_7_1536 : G33.spanB (G33.checked g27_7 l27_7) 1536 128 = true := by decide +kernel

theorem e27_7 : ∀ j, j < 1664 → G33.checked g27_7 l27_7 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s27_7_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s27_7_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s27_7_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s27_7_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s27_7_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s27_7_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s27_7_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s27_7_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s27_7_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s27_7_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s27_7_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s27_7_1408 (by omega) (by omega)
  exact G33.readSpan s27_7_1536 (by omega) (by omega)

theorem shut27_7 : G33.Shut 11 (27, 7) :=
  G33.finish (G33.packCert g27_7 a27_7 e27_7) (by
    intro t ht
    simp [l27_7] at ht)

def g27_8 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 9848526983⟩,
  ⟨37, 31, 10, 40139601664⟩,
  ⟨61, 11, 9, 604617091728933952⟩,
  ⟨61, 50, 9, 1455791217086302987⟩,
  ⟨73, 27, 9, 2071387388616267469833⟩,
  ⟨73, 46, 9, 2728316738730371187913⟩,
  ⟨97, 22, 9, 56075434448839902036503301730⟩,
  ⟨97, 75, 9, 124807103836035010787583079379⟩,
  ⟨109, 33, 8, 387026203330745492358455927798⟩,
  ⟨109, 76, 8, 182543594197622043440820194031671⟩,
  ⟨157, 28, 8, 116730313436370813723855881243002038201592070272⟩,
  ⟨157, 129, 8, 99296886301335325892503439994171339904884376228⟩,
  ⟨181, 19, 8, 2733150253202620955920103674914141116207831041890731408⟩,
  ⟨181, 162, 8, 269430912559847375175267000478038098439732366306982313⟩,
  ⟨193, 81, 8, 3230704570291488601768335761619211888451203048303881093964⟩,
  ⟨193, 112, 8, 6891280263122027524609778384270328079231314425802434809865⟩,
  ⟨229, 107, 7, 249460586564370602997122988851978875685660950350276676724521268421528⟩]

def l27_8 : List (Nat × Nat) := []

theorem a27_8 : (g27_8).all (G33.approved 27 8 11) = true := by decide +kernel

theorem s27_8_0 : G33.spanB (G33.checked g27_8 l27_8) 0 128 = true := by decide +kernel

theorem s27_8_128 : G33.spanB (G33.checked g27_8 l27_8) 128 128 = true := by decide +kernel

theorem s27_8_256 : G33.spanB (G33.checked g27_8 l27_8) 256 128 = true := by decide +kernel

theorem s27_8_384 : G33.spanB (G33.checked g27_8 l27_8) 384 128 = true := by decide +kernel

theorem s27_8_512 : G33.spanB (G33.checked g27_8 l27_8) 512 128 = true := by decide +kernel

theorem s27_8_640 : G33.spanB (G33.checked g27_8 l27_8) 640 128 = true := by decide +kernel

theorem s27_8_768 : G33.spanB (G33.checked g27_8 l27_8) 768 128 = true := by decide +kernel

theorem s27_8_896 : G33.spanB (G33.checked g27_8 l27_8) 896 128 = true := by decide +kernel

theorem s27_8_1024 : G33.spanB (G33.checked g27_8 l27_8) 1024 128 = true := by decide +kernel

theorem s27_8_1152 : G33.spanB (G33.checked g27_8 l27_8) 1152 128 = true := by decide +kernel

theorem s27_8_1280 : G33.spanB (G33.checked g27_8 l27_8) 1280 128 = true := by decide +kernel

theorem s27_8_1408 : G33.spanB (G33.checked g27_8 l27_8) 1408 128 = true := by decide +kernel

theorem s27_8_1536 : G33.spanB (G33.checked g27_8 l27_8) 1536 128 = true := by decide +kernel

theorem e27_8 : ∀ j, j < 1664 → G33.checked g27_8 l27_8 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s27_8_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s27_8_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s27_8_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s27_8_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s27_8_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s27_8_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s27_8_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s27_8_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s27_8_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s27_8_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s27_8_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s27_8_1408 (by omega) (by omega)
  exact G33.readSpan s27_8_1536 (by omega) (by omega)

theorem shut27_8 : G33.Shut 11 (27, 8) :=
  G33.finish (G33.packCert g27_8 a27_8 e27_8) (by
    intro t ht
    simp [l27_8] at ht)

def g27_9 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 13043770690⟩,
  ⟨37, 31, 10, 99053997589⟩,
  ⟨61, 11, 9, 775161744931950820⟩,
  ⟨61, 50, 9, 951009107527985⟩,
  ⟨73, 27, 9, 120606546741086521527⟩,
  ⟨73, 46, 9, 4209976859513008951333⟩,
  ⟨97, 22, 9, 50238520734370324090439862790⟩,
  ⟨97, 75, 9, 31014698012442837261041685666⟩,
  ⟨109, 33, 8, 7731163579137463670203572158854⟩,
  ⟨109, 76, 8, 289392024436859661586592447023136⟩,
  ⟨157, 28, 8, 166458534156960149998875200009099958704739764248⟩,
  ⟨157, 129, 8, 149666142023599952980044794337085626587173390532⟩,
  ⟨181, 19, 8, 229096410593973492201390493024547128480176407599424588⟩,
  ⟨181, 162, 8, 428647848055086819141298695359707265553218988117465172⟩,
  ⟨193, 81, 8, 9430978449688017110234309945086572005476715328904700670546⟩,
  ⟨193, 112, 8, 394120182721641693261075600677018428623534076619035128086⟩,
  ⟨229, 107, 7, 757783491324464741759469988947957758644841151562995046623859443218370⟩]

def l27_9 : List (Nat × Nat) := []

theorem a27_9 : (g27_9).all (G33.approved 27 9 11) = true := by decide +kernel

theorem s27_9_0 : G33.spanB (G33.checked g27_9 l27_9) 0 128 = true := by decide +kernel

theorem s27_9_128 : G33.spanB (G33.checked g27_9 l27_9) 128 128 = true := by decide +kernel

theorem s27_9_256 : G33.spanB (G33.checked g27_9 l27_9) 256 128 = true := by decide +kernel

theorem s27_9_384 : G33.spanB (G33.checked g27_9 l27_9) 384 128 = true := by decide +kernel

theorem s27_9_512 : G33.spanB (G33.checked g27_9 l27_9) 512 128 = true := by decide +kernel

theorem s27_9_640 : G33.spanB (G33.checked g27_9 l27_9) 640 128 = true := by decide +kernel

theorem s27_9_768 : G33.spanB (G33.checked g27_9 l27_9) 768 128 = true := by decide +kernel

theorem s27_9_896 : G33.spanB (G33.checked g27_9 l27_9) 896 128 = true := by decide +kernel

theorem s27_9_1024 : G33.spanB (G33.checked g27_9 l27_9) 1024 128 = true := by decide +kernel

theorem s27_9_1152 : G33.spanB (G33.checked g27_9 l27_9) 1152 128 = true := by decide +kernel

theorem s27_9_1280 : G33.spanB (G33.checked g27_9 l27_9) 1280 128 = true := by decide +kernel

theorem s27_9_1408 : G33.spanB (G33.checked g27_9 l27_9) 1408 128 = true := by decide +kernel

theorem s27_9_1536 : G33.spanB (G33.checked g27_9 l27_9) 1536 128 = true := by decide +kernel

theorem e27_9 : ∀ j, j < 1664 → G33.checked g27_9 l27_9 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s27_9_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s27_9_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s27_9_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s27_9_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s27_9_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s27_9_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s27_9_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s27_9_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s27_9_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s27_9_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s27_9_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s27_9_1408 (by omega) (by omega)
  exact G33.readSpan s27_9_1536 (by omega) (by omega)

theorem shut27_9 : G33.Shut 11 (27, 9) :=
  G33.finish (G33.packCert g27_9 a27_9 e27_9) (by
    intro t ht
    simp [l27_9] at ht)

def g27_10 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 52078859674⟩,
  ⟨37, 31, 10, 6648789004⟩,
  ⟨61, 11, 9, 480923568349519750⟩,
  ⟨61, 50, 9, 1229485310019217672⟩,
  ⟨73, 27, 9, 2704211633350644011086⟩,
  ⟨73, 46, 9, 1192342709014253619257⟩,
  ⟨97, 22, 9, 27971407857486238550571828394⟩,
  ⟨97, 75, 9, 75573892214834200191837556003⟩,
  ⟨109, 33, 8, 206205250904079884900161323837448⟩,
  ⟨109, 76, 8, 83051777655338168035330327123236⟩,
  ⟨157, 28, 8, 5981358703418089773193257031228206795587062801⟩,
  ⟨157, 129, 8, 114453014573225049127687875119285278766817944360⟩,
  ⟨181, 19, 8, 3756439569478444777224411865973049870985052851258021⟩,
  ⟨181, 162, 8, 694799460551652340224913043496952186951817142030311480⟩,
  ⟨193, 81, 8, 2699695442804913343851611058115267564247223513164231115400⟩,
  ⟨193, 112, 8, 7169235657102846044463373358438802592960436708141817172131⟩,
  ⟨229, 107, 7, 217646967962644130275686309547656366283356765115195144715500839510612⟩,
  ⟨229, 122, 7, 33129181346612392501439527354570209969262793133500370702772063602962⟩]

def l27_10 : List (Nat × Nat) := []

theorem a27_10 : (g27_10).all (G33.approved 27 10 11) = true := by decide +kernel

theorem s27_10_0 : G33.spanB (G33.checked g27_10 l27_10) 0 128 = true := by decide +kernel

theorem s27_10_128 : G33.spanB (G33.checked g27_10 l27_10) 128 128 = true := by decide +kernel

theorem s27_10_256 : G33.spanB (G33.checked g27_10 l27_10) 256 128 = true := by decide +kernel

theorem s27_10_384 : G33.spanB (G33.checked g27_10 l27_10) 384 128 = true := by decide +kernel

theorem s27_10_512 : G33.spanB (G33.checked g27_10 l27_10) 512 128 = true := by decide +kernel

theorem s27_10_640 : G33.spanB (G33.checked g27_10 l27_10) 640 128 = true := by decide +kernel

theorem s27_10_768 : G33.spanB (G33.checked g27_10 l27_10) 768 128 = true := by decide +kernel

theorem s27_10_896 : G33.spanB (G33.checked g27_10 l27_10) 896 128 = true := by decide +kernel

theorem s27_10_1024 : G33.spanB (G33.checked g27_10 l27_10) 1024 128 = true := by decide +kernel

theorem s27_10_1152 : G33.spanB (G33.checked g27_10 l27_10) 1152 128 = true := by decide +kernel

theorem s27_10_1280 : G33.spanB (G33.checked g27_10 l27_10) 1280 128 = true := by decide +kernel

theorem s27_10_1408 : G33.spanB (G33.checked g27_10 l27_10) 1408 128 = true := by decide +kernel

theorem s27_10_1536 : G33.spanB (G33.checked g27_10 l27_10) 1536 128 = true := by decide +kernel

theorem e27_10 : ∀ j, j < 1664 → G33.checked g27_10 l27_10 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s27_10_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s27_10_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s27_10_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s27_10_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s27_10_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s27_10_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s27_10_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s27_10_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s27_10_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s27_10_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s27_10_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s27_10_1408 (by omega) (by omega)
  exact G33.readSpan s27_10_1536 (by omega) (by omega)

theorem shut27_10 : G33.Shut 11 (27, 10) :=
  G33.finish (G33.packCert g27_10 a27_10 e27_10) (by
    intro t ht
    simp [l27_10] at ht)

def g27_11 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 16743794376⟩,
  ⟨37, 31, 10, 17822688022⟩,
  ⟨61, 11, 9, 1492383756749522590⟩,
  ⟨61, 50, 9, 1337717523566825613⟩,
  ⟨73, 27, 9, 4769709749097488486942⟩,
  ⟨73, 46, 9, 8047464833799917815169⟩,
  ⟨97, 22, 9, 32211455536192159187886633⟩,
  ⟨97, 75, 9, 20631850488791403607442564644⟩,
  ⟨109, 33, 8, 506501370916866443328265730147665⟩,
  ⟨109, 76, 8, 250539849349475083259616227119616⟩,
  ⟨157, 28, 8, 11428544632575941582303417037531671619786917362⟩,
  ⟨157, 129, 8, 108861851398643915791708850944298119122343189820⟩,
  ⟨181, 19, 8, 445617388482345993162100218745657487781657439812291440⟩,
  ⟨181, 162, 8, 2390081548926884939676421991822030962138771132126613985⟩,
  ⟨193, 81, 8, 2499047138420535103958519616552729109809136961446730796280⟩,
  ⟨193, 112, 8, 6811176506374782928637776781975183337634960630330212155426⟩,
  ⟨229, 107, 7, 118179134981539557608903691904734107556425048625474145611139488304686⟩]

def l27_11 : List (Nat × Nat) := []

theorem a27_11 : (g27_11).all (G33.approved 27 11 11) = true := by decide +kernel

theorem s27_11_0 : G33.spanB (G33.checked g27_11 l27_11) 0 128 = true := by decide +kernel

theorem s27_11_128 : G33.spanB (G33.checked g27_11 l27_11) 128 128 = true := by decide +kernel

theorem s27_11_256 : G33.spanB (G33.checked g27_11 l27_11) 256 128 = true := by decide +kernel

theorem s27_11_384 : G33.spanB (G33.checked g27_11 l27_11) 384 128 = true := by decide +kernel

theorem s27_11_512 : G33.spanB (G33.checked g27_11 l27_11) 512 128 = true := by decide +kernel

theorem s27_11_640 : G33.spanB (G33.checked g27_11 l27_11) 640 128 = true := by decide +kernel

theorem s27_11_768 : G33.spanB (G33.checked g27_11 l27_11) 768 128 = true := by decide +kernel

theorem s27_11_896 : G33.spanB (G33.checked g27_11 l27_11) 896 128 = true := by decide +kernel

theorem s27_11_1024 : G33.spanB (G33.checked g27_11 l27_11) 1024 128 = true := by decide +kernel

theorem s27_11_1152 : G33.spanB (G33.checked g27_11 l27_11) 1152 128 = true := by decide +kernel

theorem s27_11_1280 : G33.spanB (G33.checked g27_11 l27_11) 1280 128 = true := by decide +kernel

theorem s27_11_1408 : G33.spanB (G33.checked g27_11 l27_11) 1408 128 = true := by decide +kernel

theorem s27_11_1536 : G33.spanB (G33.checked g27_11 l27_11) 1536 128 = true := by decide +kernel

theorem e27_11 : ∀ j, j < 1664 → G33.checked g27_11 l27_11 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s27_11_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s27_11_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s27_11_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s27_11_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s27_11_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s27_11_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s27_11_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s27_11_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s27_11_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s27_11_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s27_11_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s27_11_1408 (by omega) (by omega)
  exact G33.readSpan s27_11_1536 (by omega) (by omega)

theorem shut27_11 : G33.Shut 11 (27, 11) :=
  G33.finish (G33.packCert g27_11 a27_11 e27_11) (by
    intro t ht
    simp [l27_11] at ht)

def g27_12 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 46006609920⟩,
  ⟨37, 31, 10, 10742514593⟩,
  ⟨61, 11, 9, 541141263267657367⟩,
  ⟨61, 50, 9, 108475105466098852⟩,
  ⟨73, 27, 9, 2836197050213879858262⟩,
  ⟨73, 46, 9, 8414237359592412046628⟩,
  ⟨97, 22, 9, 79886915695334382210901610755⟩,
  ⟨97, 75, 9, 95143076018432509207541579824⟩,
  ⟨109, 33, 8, 451284697686327999375553054408742⟩,
  ⟨109, 76, 8, 103005873014161969412406165913864⟩,
  ⟨157, 28, 8, 140574293957344065062580285532957594383249622793⟩,
  ⟨157, 129, 8, 171312584775723229658651963909861141244772618288⟩,
  ⟨181, 19, 8, 882597925665756157401270043335688130208053063649959649⟩,
  ⟨181, 162, 8, 1425306250491632052727574493533623825419496433215646168⟩,
  ⟨193, 81, 8, 7261733682842092321758120642296596182007519362013271720314⟩,
  ⟨193, 112, 8, 3433288755310700582451327878940558926126939936247639187977⟩,
  ⟨229, 107, 7, 500625231650591763971682474600850708138492313443919506964492536561680⟩,
  ⟨229, 122, 7, 26966739421092030974568226760974708664795440832199238057502527457308⟩]

def l27_12 : List (Nat × Nat) := []

theorem a27_12 : (g27_12).all (G33.approved 27 12 11) = true := by decide +kernel

theorem s27_12_0 : G33.spanB (G33.checked g27_12 l27_12) 0 128 = true := by decide +kernel

theorem s27_12_128 : G33.spanB (G33.checked g27_12 l27_12) 128 128 = true := by decide +kernel

theorem s27_12_256 : G33.spanB (G33.checked g27_12 l27_12) 256 128 = true := by decide +kernel

theorem s27_12_384 : G33.spanB (G33.checked g27_12 l27_12) 384 128 = true := by decide +kernel

theorem s27_12_512 : G33.spanB (G33.checked g27_12 l27_12) 512 128 = true := by decide +kernel

theorem s27_12_640 : G33.spanB (G33.checked g27_12 l27_12) 640 128 = true := by decide +kernel

theorem s27_12_768 : G33.spanB (G33.checked g27_12 l27_12) 768 128 = true := by decide +kernel

theorem s27_12_896 : G33.spanB (G33.checked g27_12 l27_12) 896 128 = true := by decide +kernel

theorem s27_12_1024 : G33.spanB (G33.checked g27_12 l27_12) 1024 128 = true := by decide +kernel

theorem s27_12_1152 : G33.spanB (G33.checked g27_12 l27_12) 1152 128 = true := by decide +kernel

theorem s27_12_1280 : G33.spanB (G33.checked g27_12 l27_12) 1280 128 = true := by decide +kernel

theorem s27_12_1408 : G33.spanB (G33.checked g27_12 l27_12) 1408 128 = true := by decide +kernel

theorem s27_12_1536 : G33.spanB (G33.checked g27_12 l27_12) 1536 128 = true := by decide +kernel

theorem e27_12 : ∀ j, j < 1664 → G33.checked g27_12 l27_12 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s27_12_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s27_12_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s27_12_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s27_12_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s27_12_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s27_12_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s27_12_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s27_12_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s27_12_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s27_12_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s27_12_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s27_12_1408 (by omega) (by omega)
  exact G33.readSpan s27_12_1536 (by omega) (by omega)

theorem shut27_12 : G33.Shut 11 (27, 12) :=
  G33.finish (G33.packCert g27_12 a27_12 e27_12) (by
    intro t ht
    simp [l27_12] at ht)

def g27_13 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 64961474661⟩,
  ⟨37, 31, 10, 1393975625⟩,
  ⟨61, 11, 9, 217268926794037552⟩,
  ⟨61, 50, 9, 72058043671751936⟩,
  ⟨73, 27, 9, 1125416351094983473172⟩,
  ⟨73, 46, 9, 8875507814470579791106⟩,
  ⟨97, 22, 9, 25099004005659299691764211713⟩,
  ⟨97, 75, 9, 56964747322276977756544207374⟩,
  ⟨109, 33, 8, 96351141808699941631406766622232⟩,
  ⟨109, 76, 8, 292595148110175388870228618290193⟩,
  ⟨157, 28, 8, 54336119923456775618721436165909693437307404390⟩,
  ⟨157, 129, 8, 68745673869117350613478856764863451465144897037⟩,
  ⟨181, 19, 8, 106492322909228365795699316441324784288033326055954436⟩,
  ⟨181, 162, 8, 317615300816154058805110950499013319367190954015748106⟩,
  ⟨193, 81, 8, 6832647878849133666969383099724143535726181598607845426978⟩,
  ⟨193, 112, 8, 3534618845606636358367404294962689549844913594803430703456⟩,
  ⟨229, 107, 7, 378541022293695533818107345734087377090989894949973354548631238443027⟩]

def l27_13 : List (Nat × Nat) := []

theorem a27_13 : (g27_13).all (G33.approved 27 13 11) = true := by decide +kernel

theorem s27_13_0 : G33.spanB (G33.checked g27_13 l27_13) 0 128 = true := by decide +kernel

theorem s27_13_128 : G33.spanB (G33.checked g27_13 l27_13) 128 128 = true := by decide +kernel

theorem s27_13_256 : G33.spanB (G33.checked g27_13 l27_13) 256 128 = true := by decide +kernel

theorem s27_13_384 : G33.spanB (G33.checked g27_13 l27_13) 384 128 = true := by decide +kernel

theorem s27_13_512 : G33.spanB (G33.checked g27_13 l27_13) 512 128 = true := by decide +kernel

theorem s27_13_640 : G33.spanB (G33.checked g27_13 l27_13) 640 128 = true := by decide +kernel

theorem s27_13_768 : G33.spanB (G33.checked g27_13 l27_13) 768 128 = true := by decide +kernel

theorem s27_13_896 : G33.spanB (G33.checked g27_13 l27_13) 896 128 = true := by decide +kernel

theorem s27_13_1024 : G33.spanB (G33.checked g27_13 l27_13) 1024 128 = true := by decide +kernel

theorem s27_13_1152 : G33.spanB (G33.checked g27_13 l27_13) 1152 128 = true := by decide +kernel

theorem s27_13_1280 : G33.spanB (G33.checked g27_13 l27_13) 1280 128 = true := by decide +kernel

theorem s27_13_1408 : G33.spanB (G33.checked g27_13 l27_13) 1408 128 = true := by decide +kernel

theorem s27_13_1536 : G33.spanB (G33.checked g27_13 l27_13) 1536 128 = true := by decide +kernel

theorem e27_13 : ∀ j, j < 1664 → G33.checked g27_13 l27_13 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s27_13_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s27_13_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s27_13_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s27_13_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s27_13_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s27_13_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s27_13_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s27_13_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s27_13_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s27_13_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s27_13_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s27_13_1408 (by omega) (by omega)
  exact G33.readSpan s27_13_1536 (by omega) (by omega)

theorem shut27_13 : G33.Shut 11 (27, 13) :=
  G33.finish (G33.packCert g27_13 a27_13 e27_13) (by
    intro t ht
    simp [l27_13] at ht)

end QEG

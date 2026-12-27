import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 24+2i, 24+3i, 24+4i, 24+5i, 24+6i, 24+7i, 24+8i, 24+9i, 24+10i, 24+11i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g24_2 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 104258352273⟩,
  ⟨37, 31, 10, 86711124⟩,
  ⟨61, 11, 9, 1764877223814909272⟩,
  ⟨61, 50, 9, 324260702448782214⟩,
  ⟨73, 27, 9, 2704211633350644011086⟩,
  ⟨73, 46, 9, 1411248103568632422181⟩,
  ⟨97, 22, 9, 2561500789462583126999014944⟩,
  ⟨97, 75, 9, 15233665989302943319289233425⟩,
  ⟨109, 33, 8, 182543594197622043440820194031671⟩,
  ⟨109, 76, 8, 103005873014161969412406165913864⟩,
  ⟨157, 28, 8, 145592253497575138398861965976457089051588577380⟩,
  ⟨157, 129, 8, 124261890590452669514548366519491846494010485937⟩,
  ⟨181, 19, 8, 246246025593207103913848564552318578873979138553772842⟩,
  ⟨181, 162, 8, 12092844741756913115213456356567457679268430352534754⟩,
  ⟨193, 81, 8, 3475084949414115652335410206129886181291813247018971825548⟩,
  ⟨193, 112, 8, 9576055875681097048257147374311644569012831610943047843976⟩,
  ⟨229, 107, 7, 114655480093357356727714033339183368916396034310552043373305504761480⟩,
  ⟨229, 122, 7, 7372787630547178313752339078515036875683567534526781092832270134836⟩]

def l24_2 : List (Nat × Nat) := []

theorem a24_2 : (g24_2).all (G33.approved 24 2 11) = true := by decide +kernel

theorem s24_2_0 : G33.spanB (G33.checked g24_2 l24_2) 0 128 = true := by decide +kernel

theorem s24_2_128 : G33.spanB (G33.checked g24_2 l24_2) 128 128 = true := by decide +kernel

theorem s24_2_256 : G33.spanB (G33.checked g24_2 l24_2) 256 128 = true := by decide +kernel

theorem s24_2_384 : G33.spanB (G33.checked g24_2 l24_2) 384 128 = true := by decide +kernel

theorem s24_2_512 : G33.spanB (G33.checked g24_2 l24_2) 512 128 = true := by decide +kernel

theorem s24_2_640 : G33.spanB (G33.checked g24_2 l24_2) 640 128 = true := by decide +kernel

theorem s24_2_768 : G33.spanB (G33.checked g24_2 l24_2) 768 128 = true := by decide +kernel

theorem s24_2_896 : G33.spanB (G33.checked g24_2 l24_2) 896 128 = true := by decide +kernel

theorem s24_2_1024 : G33.spanB (G33.checked g24_2 l24_2) 1024 128 = true := by decide +kernel

theorem s24_2_1152 : G33.spanB (G33.checked g24_2 l24_2) 1152 128 = true := by decide +kernel

theorem s24_2_1280 : G33.spanB (G33.checked g24_2 l24_2) 1280 128 = true := by decide +kernel

theorem s24_2_1408 : G33.spanB (G33.checked g24_2 l24_2) 1408 128 = true := by decide +kernel

theorem s24_2_1536 : G33.spanB (G33.checked g24_2 l24_2) 1536 128 = true := by decide +kernel

theorem e24_2 : ∀ j, j < 1664 → G33.checked g24_2 l24_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s24_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s24_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s24_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s24_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s24_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s24_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s24_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s24_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s24_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s24_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s24_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s24_2_1408 (by omega) (by omega)
  exact G33.readSpan s24_2_1536 (by omega) (by omega)

theorem shut24_2 : G33.Shut 11 (24, 2) :=
  G33.finish (G33.packCert g24_2 a24_2 e24_2) (by
    intro t ht
    simp [l24_2] at ht)

def g24_3 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 29356015634⟩,
  ⟨37, 31, 10, 40863007037⟩,
  ⟨61, 11, 9, 703134456154546388⟩,
  ⟨61, 50, 9, 1788329137264658925⟩,
  ⟨73, 27, 9, 4769709749097488486942⟩,
  ⟨73, 46, 9, 11309735114307971424⟩,
  ⟨97, 22, 9, 115219480978931831999397234234⟩,
  ⟨97, 75, 9, 2359979832649184347942887687⟩,
  ⟨109, 33, 8, 447813113775751045174121944125826⟩,
  ⟨109, 76, 8, 292595148110175388870228618290193⟩,
  ⟨157, 28, 8, 24101838073648755631836070427167038994877939271⟩,
  ⟨157, 129, 8, 47546601979283158576221620361872195378455954166⟩,
  ⟨181, 19, 8, 1797401528421415455153887561665167144537155215168659720⟩,
  ⟨181, 162, 8, 682916611129769319596486826499229154234765346908709082⟩,
  ⟨193, 81, 8, 708041387222308547692658965463381467818734540668987872755⟩,
  ⟨193, 112, 8, 1976650625004324670140817307355431229896016879044295428140⟩,
  ⟨229, 107, 7, 329286853792736927590046841991018614726536646744763900306962524962886⟩,
  ⟨229, 122, 7, 487610990848484050473335851950144569248103542940328443340213543983163⟩,
  ⟨241, 64, 7, 3437074832275152014878657472056359886756120826642832523473999257478858537⟩]

def l24_3 : List (Nat × Nat) := []

theorem a24_3 : (g24_3).all (G33.approved 24 3 11) = true := by decide +kernel

theorem s24_3_0 : G33.spanB (G33.checked g24_3 l24_3) 0 128 = true := by decide +kernel

theorem s24_3_128 : G33.spanB (G33.checked g24_3 l24_3) 128 128 = true := by decide +kernel

theorem s24_3_256 : G33.spanB (G33.checked g24_3 l24_3) 256 128 = true := by decide +kernel

theorem s24_3_384 : G33.spanB (G33.checked g24_3 l24_3) 384 128 = true := by decide +kernel

theorem s24_3_512 : G33.spanB (G33.checked g24_3 l24_3) 512 128 = true := by decide +kernel

theorem s24_3_640 : G33.spanB (G33.checked g24_3 l24_3) 640 128 = true := by decide +kernel

theorem s24_3_768 : G33.spanB (G33.checked g24_3 l24_3) 768 128 = true := by decide +kernel

theorem s24_3_896 : G33.spanB (G33.checked g24_3 l24_3) 896 128 = true := by decide +kernel

theorem s24_3_1024 : G33.spanB (G33.checked g24_3 l24_3) 1024 128 = true := by decide +kernel

theorem s24_3_1152 : G33.spanB (G33.checked g24_3 l24_3) 1152 128 = true := by decide +kernel

theorem s24_3_1280 : G33.spanB (G33.checked g24_3 l24_3) 1280 128 = true := by decide +kernel

theorem s24_3_1408 : G33.spanB (G33.checked g24_3 l24_3) 1408 128 = true := by decide +kernel

theorem s24_3_1536 : G33.spanB (G33.checked g24_3 l24_3) 1536 128 = true := by decide +kernel

theorem e24_3 : ∀ j, j < 1664 → G33.checked g24_3 l24_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s24_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s24_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s24_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s24_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s24_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s24_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s24_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s24_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s24_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s24_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s24_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s24_3_1408 (by omega) (by omega)
  exact G33.readSpan s24_3_1536 (by omega) (by omega)

theorem shut24_3 : G33.Shut 11 (24, 3) :=
  G33.finish (G33.packCert g24_3 a24_3 e24_3) (by
    intro t ht
    simp [l24_3] at ht)

def g24_4 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 18260110379⟩,
  ⟨37, 31, 10, 71613566275⟩,
  ⟨61, 11, 9, 38299706551699844⟩,
  ⟨61, 50, 9, 193080340280382629⟩,
  ⟨73, 27, 9, 2836197050213879858262⟩,
  ⟨73, 46, 9, 1296701423000696435908⟩,
  ⟨97, 22, 9, 107866702104070013240786084138⟩,
  ⟨97, 75, 9, 61976545553843485344011956227⟩,
  ⟨109, 33, 8, 71052305476728445900742673697280⟩,
  ⟨109, 76, 8, 496981439532638650077817075168259⟩,
  ⟨157, 28, 8, 113657264293258176742296143962929966058993844240⟩,
  ⟨157, 129, 8, 418149559493080136083926237945378691818199680⟩,
  ⟨181, 19, 8, 395657909170431588809173223572044970816381333820147922⟩,
  ⟨181, 162, 8, 2895015815181179545172378364644196132035365170318341208⟩,
  ⟨193, 81, 8, 7998167007859370687102229280316804432344239692303847948420⟩,
  ⟨193, 112, 8, 537194342145209735184636368959082173073885575612029010436⟩,
  ⟨229, 107, 7, 605128143206739973698281226436356990920251989690310708120620544950834⟩,
  ⟨229, 122, 7, 330285676404087387182155880443797679104546522121844685260713320120595⟩,
  ⟨241, 64, 7, 57074549902985402486716479494545758791635513005984457233912571875296164⟩]

def l24_4 : List (Nat × Nat) := []

theorem a24_4 : (g24_4).all (G33.approved 24 4 11) = true := by decide +kernel

theorem s24_4_0 : G33.spanB (G33.checked g24_4 l24_4) 0 128 = true := by decide +kernel

theorem s24_4_128 : G33.spanB (G33.checked g24_4 l24_4) 128 128 = true := by decide +kernel

theorem s24_4_256 : G33.spanB (G33.checked g24_4 l24_4) 256 128 = true := by decide +kernel

theorem s24_4_384 : G33.spanB (G33.checked g24_4 l24_4) 384 128 = true := by decide +kernel

theorem s24_4_512 : G33.spanB (G33.checked g24_4 l24_4) 512 128 = true := by decide +kernel

theorem s24_4_640 : G33.spanB (G33.checked g24_4 l24_4) 640 128 = true := by decide +kernel

theorem s24_4_768 : G33.spanB (G33.checked g24_4 l24_4) 768 128 = true := by decide +kernel

theorem s24_4_896 : G33.spanB (G33.checked g24_4 l24_4) 896 128 = true := by decide +kernel

theorem s24_4_1024 : G33.spanB (G33.checked g24_4 l24_4) 1024 128 = true := by decide +kernel

theorem s24_4_1152 : G33.spanB (G33.checked g24_4 l24_4) 1152 128 = true := by decide +kernel

theorem s24_4_1280 : G33.spanB (G33.checked g24_4 l24_4) 1280 128 = true := by decide +kernel

theorem s24_4_1408 : G33.spanB (G33.checked g24_4 l24_4) 1408 128 = true := by decide +kernel

theorem s24_4_1536 : G33.spanB (G33.checked g24_4 l24_4) 1536 128 = true := by decide +kernel

theorem e24_4 : ∀ j, j < 1664 → G33.checked g24_4 l24_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s24_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s24_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s24_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s24_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s24_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s24_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s24_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s24_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s24_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s24_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s24_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s24_4_1408 (by omega) (by omega)
  exact G33.readSpan s24_4_1536 (by omega) (by omega)

theorem shut24_4 : G33.Shut 11 (24, 4) :=
  G33.finish (G33.packCert g24_4 a24_4 e24_4) (by
    intro t ht
    simp [l24_4] at ht)

def g24_5 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 36777329870⟩,
  ⟨37, 31, 10, 64961474661⟩,
  ⟨61, 11, 9, 1662539082713792282⟩,
  ⟨61, 50, 9, 432490754021135874⟩,
  ⟨73, 27, 9, 1125416351094983473172⟩,
  ⟨73, 46, 9, 6826606703815942367232⟩,
  ⟨97, 22, 9, 2482094992818802343865876802⟩,
  ⟨97, 75, 9, 154123879919147898556244495052⟩,
  ⟨109, 33, 8, 276413441998823216785268488537662⟩,
  ⟨109, 76, 8, 310666085778756597465528624240059⟩,
  ⟨157, 28, 8, 11685957994303785874230848384937286891078356001⟩,
  ⟨157, 129, 8, 6035187755523084791321832058165895662304514521⟩,
  ⟨181, 19, 8, 2032213830686732935622787376674034001235587488203215440⟩,
  ⟨181, 162, 8, 1248613468729825846373099453609319224995710911156733969⟩,
  ⟨193, 81, 8, 10201490400222569821740169574459876773477898033398795114257⟩,
  ⟨193, 112, 8, 3268087421155552635273902008966981111267324150845737844354⟩,
  ⟨229, 107, 7, 707922595629754247599733646345655640896294017118907120037393280901197⟩,
  ⟨229, 122, 7, 768674525799114098201145516499668780004604807118479930710790581094027⟩,
  ⟨241, 64, 7, 224515999203302522031955327074954575052168249950155873825096404149764971⟩]

def l24_5 : List (Nat × Nat) := []

theorem a24_5 : (g24_5).all (G33.approved 24 5 11) = true := by decide +kernel

theorem s24_5_0 : G33.spanB (G33.checked g24_5 l24_5) 0 128 = true := by decide +kernel

theorem s24_5_128 : G33.spanB (G33.checked g24_5 l24_5) 128 128 = true := by decide +kernel

theorem s24_5_256 : G33.spanB (G33.checked g24_5 l24_5) 256 128 = true := by decide +kernel

theorem s24_5_384 : G33.spanB (G33.checked g24_5 l24_5) 384 128 = true := by decide +kernel

theorem s24_5_512 : G33.spanB (G33.checked g24_5 l24_5) 512 128 = true := by decide +kernel

theorem s24_5_640 : G33.spanB (G33.checked g24_5 l24_5) 640 128 = true := by decide +kernel

theorem s24_5_768 : G33.spanB (G33.checked g24_5 l24_5) 768 128 = true := by decide +kernel

theorem s24_5_896 : G33.spanB (G33.checked g24_5 l24_5) 896 128 = true := by decide +kernel

theorem s24_5_1024 : G33.spanB (G33.checked g24_5 l24_5) 1024 128 = true := by decide +kernel

theorem s24_5_1152 : G33.spanB (G33.checked g24_5 l24_5) 1152 128 = true := by decide +kernel

theorem s24_5_1280 : G33.spanB (G33.checked g24_5 l24_5) 1280 128 = true := by decide +kernel

theorem s24_5_1408 : G33.spanB (G33.checked g24_5 l24_5) 1408 128 = true := by decide +kernel

theorem s24_5_1536 : G33.spanB (G33.checked g24_5 l24_5) 1536 128 = true := by decide +kernel

theorem e24_5 : ∀ j, j < 1664 → G33.checked g24_5 l24_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s24_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s24_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s24_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s24_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s24_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s24_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s24_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s24_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s24_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s24_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s24_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s24_5_1408 (by omega) (by omega)
  exact G33.readSpan s24_5_1536 (by omega) (by omega)

theorem shut24_5 : G33.Shut 11 (24, 5) :=
  G33.finish (G33.packCert g24_5 a24_5 e24_5) (by
    intro t ht
    simp [l24_5] at ht)

def g24_6 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 1393975625⟩,
  ⟨37, 31, 10, 46006609920⟩,
  ⟨61, 11, 9, 1935033886583836892⟩,
  ⟨61, 50, 9, 373253923845827346⟩,
  ⟨73, 27, 9, 526495861070182812448⟩,
  ⟨73, 46, 9, 5405527654548002844419⟩,
  ⟨97, 22, 9, 61987166462953948351398789252⟩,
  ⟨97, 75, 9, 63525885665597530656773505342⟩,
  ⟨109, 33, 8, 204211217647823240795691923567627⟩,
  ⟨109, 76, 8, 8659239162015379701595123092510⟩,
  ⟨157, 28, 8, 34361209341847682697703571090245265348172481838⟩,
  ⟨157, 129, 8, 7144806690456148772326990073539263760498848264⟩,
  ⟨181, 19, 8, 817881584254918839478076315015198320519072300111432454⟩,
  ⟨181, 162, 8, 957814211727318185185189221841780061153414264943861804⟩,
  ⟨193, 81, 8, 4145623481490651212814992264825206784847441811595785392191⟩,
  ⟨193, 112, 8, 4708465565306330144720990574748698375522480980429436432413⟩,
  ⟨229, 107, 7, 661478139363519580455892603853664373135332214568791510840561054528513⟩,
  ⟨229, 122, 7, 449955897708028545197946526179766626000536177872874131374747040918912⟩,
  ⟨241, 64, 7, 2518467947976286254478657437198848534047273087117918868117077851712875658⟩,
  ⟨241, 177, 7, 2954091820053490856585053432848236173024222333354541786860877755540761098⟩,
  ⟨277, 60, 7, 193901909646252632833143206826164988134474212690749328071991823805677414999461995524⟩]

def l24_6 : List (Nat × Nat) := []

theorem a24_6 : (g24_6).all (G33.approved 24 6 11) = true := by decide +kernel

theorem s24_6_0 : G33.spanB (G33.checked g24_6 l24_6) 0 128 = true := by decide +kernel

theorem s24_6_128 : G33.spanB (G33.checked g24_6 l24_6) 128 128 = true := by decide +kernel

theorem s24_6_256 : G33.spanB (G33.checked g24_6 l24_6) 256 128 = true := by decide +kernel

theorem s24_6_384 : G33.spanB (G33.checked g24_6 l24_6) 384 128 = true := by decide +kernel

theorem s24_6_512 : G33.spanB (G33.checked g24_6 l24_6) 512 128 = true := by decide +kernel

theorem s24_6_640 : G33.spanB (G33.checked g24_6 l24_6) 640 128 = true := by decide +kernel

theorem s24_6_768 : G33.spanB (G33.checked g24_6 l24_6) 768 128 = true := by decide +kernel

theorem s24_6_896 : G33.spanB (G33.checked g24_6 l24_6) 896 128 = true := by decide +kernel

theorem s24_6_1024 : G33.spanB (G33.checked g24_6 l24_6) 1024 128 = true := by decide +kernel

theorem s24_6_1152 : G33.spanB (G33.checked g24_6 l24_6) 1152 128 = true := by decide +kernel

theorem s24_6_1280 : G33.spanB (G33.checked g24_6 l24_6) 1280 128 = true := by decide +kernel

theorem s24_6_1408 : G33.spanB (G33.checked g24_6 l24_6) 1408 128 = true := by decide +kernel

theorem s24_6_1536 : G33.spanB (G33.checked g24_6 l24_6) 1536 128 = true := by decide +kernel

theorem e24_6 : ∀ j, j < 1664 → G33.checked g24_6 l24_6 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s24_6_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s24_6_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s24_6_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s24_6_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s24_6_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s24_6_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s24_6_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s24_6_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s24_6_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s24_6_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s24_6_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s24_6_1408 (by omega) (by omega)
  exact G33.readSpan s24_6_1536 (by omega) (by omega)

theorem shut24_6 : G33.Shut 11 (24, 6) :=
  G33.finish (G33.packCert g24_6 a24_6 e24_6) (by
    intro t ht
    simp [l24_6] at ht)

def g24_7 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 10742514593⟩,
  ⟨37, 31, 10, 16743794376⟩,
  ⟨61, 11, 9, 921013671251281606⟩,
  ⟨61, 50, 9, 892847448017338947⟩,
  ⟨73, 27, 9, 5018602448409779529758⟩,
  ⟨73, 46, 9, 2827013329070809191136⟩,
  ⟨97, 22, 9, 28359098631189663360118506112⟩,
  ⟨97, 75, 9, 79291575337552059552771213389⟩,
  ⟨109, 33, 8, 81867544214124593263320411220676⟩,
  ⟨109, 76, 8, 355542975715965405222310497751744⟩,
  ⟨157, 28, 8, 1439584970372340697326680165250308280678257546⟩,
  ⟨157, 129, 8, 23137050940460325282018507298678830075119675592⟩,
  ⟨181, 19, 8, 1948977116969256282463160348723271297142050534746888240⟩,
  ⟨181, 162, 8, 1031188104424605914750171306643681575751911148504526094⟩,
  ⟨193, 81, 8, 219734475749293117151774021906523430239138036861538341008⟩,
  ⟨193, 112, 8, 4386591195813432583129894793085434089243968672980326679568⟩,
  ⟨229, 107, 7, 233296345443554189543127084351977083425603678356932899235896228152261⟩]

def l24_7 : List (Nat × Nat) := []

theorem a24_7 : (g24_7).all (G33.approved 24 7 11) = true := by decide +kernel

theorem s24_7_0 : G33.spanB (G33.checked g24_7 l24_7) 0 128 = true := by decide +kernel

theorem s24_7_128 : G33.spanB (G33.checked g24_7 l24_7) 128 128 = true := by decide +kernel

theorem s24_7_256 : G33.spanB (G33.checked g24_7 l24_7) 256 128 = true := by decide +kernel

theorem s24_7_384 : G33.spanB (G33.checked g24_7 l24_7) 384 128 = true := by decide +kernel

theorem s24_7_512 : G33.spanB (G33.checked g24_7 l24_7) 512 128 = true := by decide +kernel

theorem s24_7_640 : G33.spanB (G33.checked g24_7 l24_7) 640 128 = true := by decide +kernel

theorem s24_7_768 : G33.spanB (G33.checked g24_7 l24_7) 768 128 = true := by decide +kernel

theorem s24_7_896 : G33.spanB (G33.checked g24_7 l24_7) 896 128 = true := by decide +kernel

theorem s24_7_1024 : G33.spanB (G33.checked g24_7 l24_7) 1024 128 = true := by decide +kernel

theorem s24_7_1152 : G33.spanB (G33.checked g24_7 l24_7) 1152 128 = true := by decide +kernel

theorem s24_7_1280 : G33.spanB (G33.checked g24_7 l24_7) 1280 128 = true := by decide +kernel

theorem s24_7_1408 : G33.spanB (G33.checked g24_7 l24_7) 1408 128 = true := by decide +kernel

theorem s24_7_1536 : G33.spanB (G33.checked g24_7 l24_7) 1536 128 = true := by decide +kernel

theorem e24_7 : ∀ j, j < 1664 → G33.checked g24_7 l24_7 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s24_7_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s24_7_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s24_7_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s24_7_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s24_7_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s24_7_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s24_7_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s24_7_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s24_7_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s24_7_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s24_7_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s24_7_1408 (by omega) (by omega)
  exact G33.readSpan s24_7_1536 (by omega) (by omega)

theorem shut24_7 : G33.Shut 11 (24, 7) :=
  G33.finish (G33.packCert g24_7 a24_7 e24_7) (by
    intro t ht
    simp [l24_7] at ht)

def g24_8 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 17822688022⟩,
  ⟨37, 31, 10, 52078859674⟩,
  ⟨61, 11, 9, 38299293966401668⟩,
  ⟨61, 50, 9, 82190738863137793⟩,
  ⟨73, 27, 9, 1560408641527979714227⟩,
  ⟨73, 46, 9, 1256724517122068481097⟩,
  ⟨97, 22, 9, 22903857121004596615316605584⟩,
  ⟨97, 75, 9, 119483039480790704982183647105⟩,
  ⟨109, 33, 8, 270488834809631834163268087287172⟩,
  ⟨109, 76, 8, 147124087283907972610722881629394⟩,
  ⟨157, 28, 8, 2857656105944822636613012456492066598721195426⟩,
  ⟨157, 129, 8, 12889899778167960375314899983007821988957798920⟩,
  ⟨181, 19, 8, 22507126359227935803102549485467240227159561698676801⟩,
  ⟨181, 162, 8, 287343105163550515818892071806274020466577516697772200⟩,
  ⟨193, 81, 8, 6444645209893645278234295038383054372316310397404535873600⟩,
  ⟨193, 112, 8, 11801772900886955882023848948425137396746428377867830493218⟩]

def l24_8 : List (Nat × Nat) := []

theorem a24_8 : (g24_8).all (G33.approved 24 8 11) = true := by decide +kernel

theorem s24_8_0 : G33.spanB (G33.checked g24_8 l24_8) 0 128 = true := by decide +kernel

theorem s24_8_128 : G33.spanB (G33.checked g24_8 l24_8) 128 128 = true := by decide +kernel

theorem s24_8_256 : G33.spanB (G33.checked g24_8 l24_8) 256 128 = true := by decide +kernel

theorem s24_8_384 : G33.spanB (G33.checked g24_8 l24_8) 384 128 = true := by decide +kernel

theorem s24_8_512 : G33.spanB (G33.checked g24_8 l24_8) 512 128 = true := by decide +kernel

theorem s24_8_640 : G33.spanB (G33.checked g24_8 l24_8) 640 128 = true := by decide +kernel

theorem s24_8_768 : G33.spanB (G33.checked g24_8 l24_8) 768 128 = true := by decide +kernel

theorem s24_8_896 : G33.spanB (G33.checked g24_8 l24_8) 896 128 = true := by decide +kernel

theorem s24_8_1024 : G33.spanB (G33.checked g24_8 l24_8) 1024 128 = true := by decide +kernel

theorem s24_8_1152 : G33.spanB (G33.checked g24_8 l24_8) 1152 128 = true := by decide +kernel

theorem s24_8_1280 : G33.spanB (G33.checked g24_8 l24_8) 1280 128 = true := by decide +kernel

theorem s24_8_1408 : G33.spanB (G33.checked g24_8 l24_8) 1408 128 = true := by decide +kernel

theorem s24_8_1536 : G33.spanB (G33.checked g24_8 l24_8) 1536 128 = true := by decide +kernel

theorem e24_8 : ∀ j, j < 1664 → G33.checked g24_8 l24_8 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s24_8_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s24_8_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s24_8_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s24_8_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s24_8_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s24_8_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s24_8_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s24_8_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s24_8_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s24_8_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s24_8_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s24_8_1408 (by omega) (by omega)
  exact G33.readSpan s24_8_1536 (by omega) (by omega)

theorem shut24_8 : G33.Shut 11 (24, 8) :=
  G33.finish (G33.packCert g24_8 a24_8 e24_8) (by
    intro t ht
    simp [l24_8] at ht)

def g24_9 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 6648789004⟩,
  ⟨37, 31, 10, 13043770690⟩,
  ⟨61, 11, 9, 882714377284879939⟩,
  ⟨61, 50, 9, 229108037791757344⟩,
  ⟨73, 27, 9, 643240874749110788352⟩,
  ⟨73, 46, 9, 6041388139249378920331⟩,
  ⟨97, 22, 9, 99170617689733078878650162567⟩,
  ⟨97, 75, 9, 9904172331765665814202315313⟩,
  ⟨109, 33, 8, 397979161447889630890724368319836⟩,
  ⟨109, 76, 8, 21391924433254921290867094802593⟩,
  ⟨157, 28, 8, 114363099789032209097706909210143519880860738646⟩,
  ⟨157, 129, 8, 14831407133415125868589184956769871822154898048⟩,
  ⟨181, 19, 8, 1704887018450613668933624926059640057052125476261363968⟩,
  ⟨181, 162, 8, 145919483778019400857418615950246479238925972935656324⟩,
  ⟨193, 81, 8, 6280645635734246272703049821441382404311180190876548881068⟩,
  ⟨193, 112, 8, 5253999476249732731112787942378375291058394512908539429587⟩,
  ⟨229, 107, 7, 74353023714759568603213589072578471577101181516324538508174722290008⟩,
  ⟨229, 122, 7, 135780701627544485477695091879538976739305656409734179351390666728962⟩]

def l24_9 : List (Nat × Nat) := []

theorem a24_9 : (g24_9).all (G33.approved 24 9 11) = true := by decide +kernel

theorem s24_9_0 : G33.spanB (G33.checked g24_9 l24_9) 0 128 = true := by decide +kernel

theorem s24_9_128 : G33.spanB (G33.checked g24_9 l24_9) 128 128 = true := by decide +kernel

theorem s24_9_256 : G33.spanB (G33.checked g24_9 l24_9) 256 128 = true := by decide +kernel

theorem s24_9_384 : G33.spanB (G33.checked g24_9 l24_9) 384 128 = true := by decide +kernel

theorem s24_9_512 : G33.spanB (G33.checked g24_9 l24_9) 512 128 = true := by decide +kernel

theorem s24_9_640 : G33.spanB (G33.checked g24_9 l24_9) 640 128 = true := by decide +kernel

theorem s24_9_768 : G33.spanB (G33.checked g24_9 l24_9) 768 128 = true := by decide +kernel

theorem s24_9_896 : G33.spanB (G33.checked g24_9 l24_9) 896 128 = true := by decide +kernel

theorem s24_9_1024 : G33.spanB (G33.checked g24_9 l24_9) 1024 128 = true := by decide +kernel

theorem s24_9_1152 : G33.spanB (G33.checked g24_9 l24_9) 1152 128 = true := by decide +kernel

theorem s24_9_1280 : G33.spanB (G33.checked g24_9 l24_9) 1280 128 = true := by decide +kernel

theorem s24_9_1408 : G33.spanB (G33.checked g24_9 l24_9) 1408 128 = true := by decide +kernel

theorem s24_9_1536 : G33.spanB (G33.checked g24_9 l24_9) 1536 128 = true := by decide +kernel

theorem e24_9 : ∀ j, j < 1664 → G33.checked g24_9 l24_9 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s24_9_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s24_9_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s24_9_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s24_9_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s24_9_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s24_9_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s24_9_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s24_9_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s24_9_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s24_9_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s24_9_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s24_9_1408 (by omega) (by omega)
  exact G33.readSpan s24_9_1536 (by omega) (by omega)

theorem shut24_9 : G33.Shut 11 (24, 9) :=
  G33.finish (G33.packCert g24_9 a24_9 e24_9) (by
    intro t ht
    simp [l24_9] at ht)

def g24_10 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 99053997589⟩,
  ⟨37, 31, 10, 9848526983⟩,
  ⟨61, 11, 9, 950596522229808⟩,
  ⟨61, 50, 9, 563468302961936⟩,
  ⟨73, 27, 9, 376007390538536519682⟩,
  ⟨73, 46, 9, 1337727298461317206153⟩,
  ⟨97, 22, 9, 45187490644878707223118759939⟩,
  ⟨97, 75, 9, 261142373214653776867551298⟩,
  ⟨109, 33, 8, 490633186908719840535977849264373⟩,
  ⟨109, 76, 8, 409055011240080379586510135369760⟩,
  ⟨157, 28, 8, 48978600160710572202871745935884836333014025288⟩,
  ⟨157, 129, 8, 21766796057116226870033928946267383021224100441⟩,
  ⟨181, 19, 8, 2179494439003723204194438719217159982981925425928249656⟩,
  ⟨181, 162, 8, 2115926995065249098295765641697218757269489653850387000⟩,
  ⟨193, 81, 8, 1374702530254548827674180347155331018587541706143649244864⟩,
  ⟨193, 112, 8, 4807869625545983342390723997555647839594174782314836394547⟩]

def l24_10 : List (Nat × Nat) := []

theorem a24_10 : (g24_10).all (G33.approved 24 10 11) = true := by decide +kernel

theorem s24_10_0 : G33.spanB (G33.checked g24_10 l24_10) 0 128 = true := by decide +kernel

theorem s24_10_128 : G33.spanB (G33.checked g24_10 l24_10) 128 128 = true := by decide +kernel

theorem s24_10_256 : G33.spanB (G33.checked g24_10 l24_10) 256 128 = true := by decide +kernel

theorem s24_10_384 : G33.spanB (G33.checked g24_10 l24_10) 384 128 = true := by decide +kernel

theorem s24_10_512 : G33.spanB (G33.checked g24_10 l24_10) 512 128 = true := by decide +kernel

theorem s24_10_640 : G33.spanB (G33.checked g24_10 l24_10) 640 128 = true := by decide +kernel

theorem s24_10_768 : G33.spanB (G33.checked g24_10 l24_10) 768 128 = true := by decide +kernel

theorem s24_10_896 : G33.spanB (G33.checked g24_10 l24_10) 896 128 = true := by decide +kernel

theorem s24_10_1024 : G33.spanB (G33.checked g24_10 l24_10) 1024 128 = true := by decide +kernel

theorem s24_10_1152 : G33.spanB (G33.checked g24_10 l24_10) 1152 128 = true := by decide +kernel

theorem s24_10_1280 : G33.spanB (G33.checked g24_10 l24_10) 1280 128 = true := by decide +kernel

theorem s24_10_1408 : G33.spanB (G33.checked g24_10 l24_10) 1408 128 = true := by decide +kernel

theorem s24_10_1536 : G33.spanB (G33.checked g24_10 l24_10) 1536 128 = true := by decide +kernel

theorem e24_10 : ∀ j, j < 1664 → G33.checked g24_10 l24_10 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s24_10_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s24_10_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s24_10_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s24_10_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s24_10_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s24_10_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s24_10_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s24_10_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s24_10_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s24_10_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s24_10_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s24_10_1408 (by omega) (by omega)
  exact G33.readSpan s24_10_1536 (by omega) (by omega)

theorem shut24_10 : G33.Shut 11 (24, 10) :=
  G33.finish (G33.packCert g24_10 a24_10 e24_10) (by
    intro t ht
    simp [l24_10] at ht)

def g24_11 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 40139601664⟩,
  ⟨37, 31, 10, 77319957208⟩,
  ⟨61, 11, 9, 955159924716972899⟩,
  ⟨61, 50, 9, 156662828856512512⟩,
  ⟨73, 27, 9, 3551635395061923993860⟩,
  ⟨73, 46, 9, 537558683001046698596⟩,
  ⟨97, 22, 9, 22418490548846215025273080376⟩,
  ⟨97, 75, 9, 74079555823254701506482709184⟩,
  ⟨109, 33, 8, 123499867617806487766967459545154⟩,
  ⟨109, 76, 8, 49557337521901917381752095116168⟩,
  ⟨157, 28, 8, 140058439947936422738521178468008900379749561344⟩,
  ⟨157, 129, 8, 18592810757260305444886592994398907786356660040⟩,
  ⟨181, 19, 8, 627014211324032491538333712853604298280739326024443678⟩,
  ⟨181, 162, 8, 385186558245375114224795697241008497363952789169948818⟩,
  ⟨193, 81, 8, 2209858760807146672541178691947083562315935896834978566145⟩,
  ⟨193, 112, 8, 11003707437482022211095715454161347508715364961474752070664⟩,
  ⟨229, 107, 7, 13593937798785677321910163405084985311529567542039408715429306503462⟩,
  ⟨229, 122, 7, 269616541851320114908734438940016737189024769043825502303693878915853⟩]

def l24_11 : List (Nat × Nat) := []

theorem a24_11 : (g24_11).all (G33.approved 24 11 11) = true := by decide +kernel

theorem s24_11_0 : G33.spanB (G33.checked g24_11 l24_11) 0 128 = true := by decide +kernel

theorem s24_11_128 : G33.spanB (G33.checked g24_11 l24_11) 128 128 = true := by decide +kernel

theorem s24_11_256 : G33.spanB (G33.checked g24_11 l24_11) 256 128 = true := by decide +kernel

theorem s24_11_384 : G33.spanB (G33.checked g24_11 l24_11) 384 128 = true := by decide +kernel

theorem s24_11_512 : G33.spanB (G33.checked g24_11 l24_11) 512 128 = true := by decide +kernel

theorem s24_11_640 : G33.spanB (G33.checked g24_11 l24_11) 640 128 = true := by decide +kernel

theorem s24_11_768 : G33.spanB (G33.checked g24_11 l24_11) 768 128 = true := by decide +kernel

theorem s24_11_896 : G33.spanB (G33.checked g24_11 l24_11) 896 128 = true := by decide +kernel

theorem s24_11_1024 : G33.spanB (G33.checked g24_11 l24_11) 1024 128 = true := by decide +kernel

theorem s24_11_1152 : G33.spanB (G33.checked g24_11 l24_11) 1152 128 = true := by decide +kernel

theorem s24_11_1280 : G33.spanB (G33.checked g24_11 l24_11) 1280 128 = true := by decide +kernel

theorem s24_11_1408 : G33.spanB (G33.checked g24_11 l24_11) 1408 128 = true := by decide +kernel

theorem s24_11_1536 : G33.spanB (G33.checked g24_11 l24_11) 1536 128 = true := by decide +kernel

theorem e24_11 : ∀ j, j < 1664 → G33.checked g24_11 l24_11 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s24_11_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s24_11_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s24_11_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s24_11_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s24_11_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s24_11_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s24_11_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s24_11_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s24_11_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s24_11_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s24_11_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s24_11_1408 (by omega) (by omega)
  exact G33.readSpan s24_11_1536 (by omega) (by omega)

theorem shut24_11 : G33.Shut 11 (24, 11) :=
  G33.finish (G33.packCert g24_11 a24_11 e24_11) (by
    intro t ht
    simp [l24_11] at ht)

end QEG

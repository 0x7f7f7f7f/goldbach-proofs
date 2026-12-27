import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 33+14i, 33+15i, 33+16i, 33+17i, 34+0i, 34+1i, 34+2i, 34+3i, 34+4i, 34+5i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g33_14 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 40863007037⟩,
  ⟨37, 31, 10, 1393975625⟩,
  ⟨61, 11, 9, 775161744931950820⟩,
  ⟨61, 50, 9, 882714377284879939⟩,
  ⟨73, 27, 9, 1337727298461317206153⟩,
  ⟨73, 46, 9, 3579957647053561934384⟩,
  ⟨97, 22, 9, 45187490644878707223118759939⟩,
  ⟨97, 75, 9, 1559541798184799316178179944⟩,
  ⟨109, 33, 8, 187874816465361356768785197302114⟩,
  ⟨109, 76, 8, 21234563475427803035440133499762⟩,
  ⟨157, 28, 8, 10834248528147444827066023000016749891110966493⟩,
  ⟨157, 129, 8, 2751968654190298058956723124620264363826532409⟩,
  ⟨181, 19, 8, 4499086151711960991283161666622328419803562803200⟩,
  ⟨181, 162, 8, 2895015815181179545172378364644196132035365170318341208⟩,
  ⟨193, 81, 8, 9709988527614225947550211776647866922985171082538433856833⟩,
  ⟨193, 112, 8, 8804546169922016683987454925988457904446071700232991844400⟩,
  ⟨229, 107, 7, 11924099482323796649412832962031656218167631465014787030182060393504⟩,
  ⟨229, 122, 7, 35889106836388635711018563966705903900062203699857550230118727458896⟩,
  ⟨241, 64, 7, 58725675280886533169081068969964197118214764385067579568865903190474772⟩,
  ⟨241, 177, 7, 1352862166544866925585950874449447307713452884626554524069426122791983419⟩,
  ⟨277, 60, 7, 6020085459143385957327917107117465275870714720461608147884757511547454822849709251⟩,
  ⟨277, 217, 7, 198258882631858721594228248575161848919516206147759564509575254597813549233488531546⟩,
  ⟨313, 25, 7, 41028204445781308563305904371369113223380158424203108578510132430631782631298809818414865088⟩,
  ⟨313, 288, 7, 9533385712568226181457220878625090562083109231095109941143634710252077113447587278419689254160⟩,
  ⟨337, 148, 7, 71243866487818414491975922103321023300259015371005528246543774813783895818864304595650478544263745812⟩]

def l33_14 : List (Nat × Nat) := []

theorem a33_14 : (g33_14).all (G33.approved 33 14 11) = true := by decide +kernel

theorem s33_14_0 : G33.spanB (G33.checked g33_14 l33_14) 0 128 = true := by decide +kernel

theorem s33_14_128 : G33.spanB (G33.checked g33_14 l33_14) 128 128 = true := by decide +kernel

theorem s33_14_256 : G33.spanB (G33.checked g33_14 l33_14) 256 128 = true := by decide +kernel

theorem s33_14_384 : G33.spanB (G33.checked g33_14 l33_14) 384 128 = true := by decide +kernel

theorem s33_14_512 : G33.spanB (G33.checked g33_14 l33_14) 512 128 = true := by decide +kernel

theorem s33_14_640 : G33.spanB (G33.checked g33_14 l33_14) 640 128 = true := by decide +kernel

theorem s33_14_768 : G33.spanB (G33.checked g33_14 l33_14) 768 128 = true := by decide +kernel

theorem s33_14_896 : G33.spanB (G33.checked g33_14 l33_14) 896 128 = true := by decide +kernel

theorem s33_14_1024 : G33.spanB (G33.checked g33_14 l33_14) 1024 128 = true := by decide +kernel

theorem s33_14_1152 : G33.spanB (G33.checked g33_14 l33_14) 1152 128 = true := by decide +kernel

theorem s33_14_1280 : G33.spanB (G33.checked g33_14 l33_14) 1280 128 = true := by decide +kernel

theorem s33_14_1408 : G33.spanB (G33.checked g33_14 l33_14) 1408 128 = true := by decide +kernel

theorem s33_14_1536 : G33.spanB (G33.checked g33_14 l33_14) 1536 128 = true := by decide +kernel

theorem e33_14 : ∀ j, j < 1664 → G33.checked g33_14 l33_14 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s33_14_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s33_14_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s33_14_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s33_14_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s33_14_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s33_14_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s33_14_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s33_14_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s33_14_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s33_14_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s33_14_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s33_14_1408 (by omega) (by omega)
  exact G33.readSpan s33_14_1536 (by omega) (by omega)

theorem shut33_14 : G33.Shut 11 (33, 14) :=
  G33.finish (G33.packCert g33_14 a33_14 e33_14) (by
    intro t ht
    simp [l33_14] at ht)

def g33_15 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 86711124⟩,
  ⟨37, 31, 10, 36777329870⟩,
  ⟨61, 11, 9, 480923568349519750⟩,
  ⟨61, 50, 9, 38299293966401668⟩,
  ⟨73, 27, 9, 6041388139249378920331⟩,
  ⟨73, 46, 9, 5017531991240971229513⟩,
  ⟨97, 22, 9, 22418490548846215025273080376⟩,
  ⟨97, 75, 9, 11535575195864282903063429448⟩,
  ⟨109, 33, 8, 492571086474707018172565221574881⟩,
  ⟨109, 76, 8, 498361488248156074004048370613252⟩,
  ⟨157, 28, 8, 253109451623979422855683630893211514248070214⟩,
  ⟨157, 129, 8, 104708401716193878040304185780138787284675205866⟩,
  ⟨181, 19, 8, 1264381440180550711638915245860957497648655743233382992⟩,
  ⟨181, 162, 8, 1248613468729825846373099453609319224995710911156733969⟩,
  ⟨193, 81, 8, 59052954849275801756840971563748900797098919514243400474⟩,
  ⟨193, 112, 8, 9503005234841652925206396039005429293475045920480661450825⟩,
  ⟨229, 107, 7, 438218589104691494037500466884086533273391240267673712778909283587092⟩]

def l33_15 : List (Nat × Nat) := []

theorem a33_15 : (g33_15).all (G33.approved 33 15 11) = true := by decide +kernel

theorem s33_15_0 : G33.spanB (G33.checked g33_15 l33_15) 0 128 = true := by decide +kernel

theorem s33_15_128 : G33.spanB (G33.checked g33_15 l33_15) 128 128 = true := by decide +kernel

theorem s33_15_256 : G33.spanB (G33.checked g33_15 l33_15) 256 128 = true := by decide +kernel

theorem s33_15_384 : G33.spanB (G33.checked g33_15 l33_15) 384 128 = true := by decide +kernel

theorem s33_15_512 : G33.spanB (G33.checked g33_15 l33_15) 512 128 = true := by decide +kernel

theorem s33_15_640 : G33.spanB (G33.checked g33_15 l33_15) 640 128 = true := by decide +kernel

theorem s33_15_768 : G33.spanB (G33.checked g33_15 l33_15) 768 128 = true := by decide +kernel

theorem s33_15_896 : G33.spanB (G33.checked g33_15 l33_15) 896 128 = true := by decide +kernel

theorem s33_15_1024 : G33.spanB (G33.checked g33_15 l33_15) 1024 128 = true := by decide +kernel

theorem s33_15_1152 : G33.spanB (G33.checked g33_15 l33_15) 1152 128 = true := by decide +kernel

theorem s33_15_1280 : G33.spanB (G33.checked g33_15 l33_15) 1280 128 = true := by decide +kernel

theorem s33_15_1408 : G33.spanB (G33.checked g33_15 l33_15) 1408 128 = true := by decide +kernel

theorem s33_15_1536 : G33.spanB (G33.checked g33_15 l33_15) 1536 128 = true := by decide +kernel

theorem e33_15 : ∀ j, j < 1664 → G33.checked g33_15 l33_15 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s33_15_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s33_15_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s33_15_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s33_15_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s33_15_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s33_15_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s33_15_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s33_15_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s33_15_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s33_15_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s33_15_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s33_15_1408 (by omega) (by omega)
  exact G33.readSpan s33_15_1536 (by omega) (by omega)

theorem shut33_15 : G33.Shut 11 (33, 15) :=
  G33.finish (G33.packCert g33_15 a33_15 e33_15) (by
    intro t ht
    simp [l33_15] at ht)

def g33_16 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 20804803056⟩,
  ⟨37, 31, 10, 18260110379⟩,
  ⟨61, 11, 9, 1492383756749522590⟩,
  ⟨61, 50, 9, 921013671251281606⟩,
  ⟨73, 27, 9, 1256724517122068481097⟩,
  ⟨73, 46, 9, 4983071160895038410896⟩,
  ⟨97, 22, 9, 1245755740652270699663333040⟩,
  ⟨97, 75, 9, 120985367535822317944806848523⟩,
  ⟨109, 33, 8, 111802857565338404018058686931137⟩,
  ⟨109, 76, 8, 357485093366153538551667189002404⟩,
  ⟨157, 28, 8, 25872378932048817704008294020171332603486964292⟩,
  ⟨157, 129, 8, 51382327640960987214045143356923483062908758537⟩,
  ⟨181, 19, 8, 2511322563139503457401283041431687444063460456475291757⟩,
  ⟨181, 162, 8, 957814211727318185185189221841780061153414264943861804⟩,
  ⟨193, 81, 8, 8082002886470803547121043621421860540645525651833672712224⟩,
  ⟨193, 112, 8, 3336046388590345915398137971758386185881250336862378734609⟩,
  ⟨229, 107, 7, 128535713971733737645857780730585145917659509189864086148292921311328⟩,
  ⟨229, 122, 7, 96847946694670317710575256739340160267867982257023054997726943877504⟩,
  ⟨241, 64, 7, 65654317603691453234857905224870225454919489643245970885613788515632713⟩]

def l33_16 : List (Nat × Nat) := []

theorem a33_16 : (g33_16).all (G33.approved 33 16 11) = true := by decide +kernel

theorem s33_16_0 : G33.spanB (G33.checked g33_16 l33_16) 0 128 = true := by decide +kernel

theorem s33_16_128 : G33.spanB (G33.checked g33_16 l33_16) 128 128 = true := by decide +kernel

theorem s33_16_256 : G33.spanB (G33.checked g33_16 l33_16) 256 128 = true := by decide +kernel

theorem s33_16_384 : G33.spanB (G33.checked g33_16 l33_16) 384 128 = true := by decide +kernel

theorem s33_16_512 : G33.spanB (G33.checked g33_16 l33_16) 512 128 = true := by decide +kernel

theorem s33_16_640 : G33.spanB (G33.checked g33_16 l33_16) 640 128 = true := by decide +kernel

theorem s33_16_768 : G33.spanB (G33.checked g33_16 l33_16) 768 128 = true := by decide +kernel

theorem s33_16_896 : G33.spanB (G33.checked g33_16 l33_16) 896 128 = true := by decide +kernel

theorem s33_16_1024 : G33.spanB (G33.checked g33_16 l33_16) 1024 128 = true := by decide +kernel

theorem s33_16_1152 : G33.spanB (G33.checked g33_16 l33_16) 1152 128 = true := by decide +kernel

theorem s33_16_1280 : G33.spanB (G33.checked g33_16 l33_16) 1280 128 = true := by decide +kernel

theorem s33_16_1408 : G33.spanB (G33.checked g33_16 l33_16) 1408 128 = true := by decide +kernel

theorem s33_16_1536 : G33.spanB (G33.checked g33_16 l33_16) 1536 128 = true := by decide +kernel

theorem e33_16 : ∀ j, j < 1664 → G33.checked g33_16 l33_16 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s33_16_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s33_16_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s33_16_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s33_16_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s33_16_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s33_16_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s33_16_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s33_16_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s33_16_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s33_16_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s33_16_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s33_16_1408 (by omega) (by omega)
  exact G33.readSpan s33_16_1536 (by omega) (by omega)

theorem shut33_16 : G33.Shut 11 (33, 16) :=
  G33.finish (G33.packCert g33_16 a33_16 e33_16) (by
    intro t ht
    simp [l33_16] at ht)

def g33_17 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 96276644108⟩,
  ⟨37, 31, 10, 29356015634⟩,
  ⟨61, 11, 9, 541141263267657367⟩,
  ⟨61, 50, 9, 1935033886583836892⟩,
  ⟨73, 27, 9, 2827013329070809191136⟩,
  ⟨73, 46, 9, 609089407597419709724⟩,
  ⟨97, 22, 9, 7583064110334916469439283667⟩,
  ⟨97, 75, 9, 79315319644837829467618476325⟩,
  ⟨109, 33, 8, 334680199941382779427446386383384⟩,
  ⟨109, 76, 8, 35835295885945669938381756179591⟩,
  ⟨157, 28, 8, 151491938626855916565114084202950293256810202122⟩,
  ⟨157, 129, 8, 171405937571804520844006007399288474281696502339⟩,
  ⟨181, 19, 8, 604430800202401544610578411248333578307009499301112351⟩,
  ⟨181, 162, 8, 1031188104424605914750171306643681575751911148504526094⟩,
  ⟨193, 81, 8, 11189748600263523873091570292330454651697919943566253494280⟩,
  ⟨193, 112, 8, 4867304916300217775996877432342718656806087771386265630404⟩,
  ⟨229, 107, 7, 647293804205830171850567755340599949339308964717812838967619217344512⟩,
  ⟨229, 122, 7, 335815603323982104558761137845682172754978119632202523406589984102020⟩,
  ⟨241, 64, 7, 89851920957818123901052624787331377982185781109363660739781611190250070⟩,
  ⟨241, 177, 7, 94960205548154730994262051502820058071189853896161710658511765493062793⟩]

def l33_17 : List (Nat × Nat) := []

theorem a33_17 : (g33_17).all (G33.approved 33 17 11) = true := by decide +kernel

theorem s33_17_0 : G33.spanB (G33.checked g33_17 l33_17) 0 128 = true := by decide +kernel

theorem s33_17_128 : G33.spanB (G33.checked g33_17 l33_17) 128 128 = true := by decide +kernel

theorem s33_17_256 : G33.spanB (G33.checked g33_17 l33_17) 256 128 = true := by decide +kernel

theorem s33_17_384 : G33.spanB (G33.checked g33_17 l33_17) 384 128 = true := by decide +kernel

theorem s33_17_512 : G33.spanB (G33.checked g33_17 l33_17) 512 128 = true := by decide +kernel

theorem s33_17_640 : G33.spanB (G33.checked g33_17 l33_17) 640 128 = true := by decide +kernel

theorem s33_17_768 : G33.spanB (G33.checked g33_17 l33_17) 768 128 = true := by decide +kernel

theorem s33_17_896 : G33.spanB (G33.checked g33_17 l33_17) 896 128 = true := by decide +kernel

theorem s33_17_1024 : G33.spanB (G33.checked g33_17 l33_17) 1024 128 = true := by decide +kernel

theorem s33_17_1152 : G33.spanB (G33.checked g33_17 l33_17) 1152 128 = true := by decide +kernel

theorem s33_17_1280 : G33.spanB (G33.checked g33_17 l33_17) 1280 128 = true := by decide +kernel

theorem s33_17_1408 : G33.spanB (G33.checked g33_17 l33_17) 1408 128 = true := by decide +kernel

theorem s33_17_1536 : G33.spanB (G33.checked g33_17 l33_17) 1536 128 = true := by decide +kernel

theorem e33_17 : ∀ j, j < 1664 → G33.checked g33_17 l33_17 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s33_17_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s33_17_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s33_17_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s33_17_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s33_17_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s33_17_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s33_17_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s33_17_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s33_17_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s33_17_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s33_17_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s33_17_1408 (by omega) (by omega)
  exact G33.readSpan s33_17_1536 (by omega) (by omega)

theorem shut33_17 : G33.Shut 11 (33, 17) :=
  G33.finish (G33.packCert g33_17 a33_17 e33_17) (by
    intro t ht
    simp [l33_17] at ht)

def g34_0 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 73358778790⟩,
  ⟨37, 31, 10, 73358778790⟩,
  ⟨61, 11, 9, 288618383766719267⟩,
  ⟨61, 50, 9, 288618383766719267⟩,
  ⟨73, 27, 9, 667438373662504325570⟩,
  ⟨73, 46, 9, 667438373662504325570⟩,
  ⟨97, 22, 9, 27859888209735410785096304649⟩,
  ⟨97, 75, 9, 27859888209735410785096304649⟩,
  ⟨109, 33, 8, 292595148110175388870228618290193⟩,
  ⟨109, 76, 8, 292595148110175388870228618290193⟩,
  ⟨157, 28, 8, 26552001849158782845212990322110844904469252232⟩,
  ⟨157, 129, 8, 26552001849158782845212990322110844904469252232⟩,
  ⟨181, 19, 8, 145919483778019400857418615950246479238925972935656324⟩,
  ⟨181, 162, 8, 145919483778019400857418615950246479238925972935656324⟩,
  ⟨193, 81, 8, 7261733682842092321758120642296596182007519362013271720314⟩,
  ⟨193, 112, 8, 7261733682842092321758120642296596182007519362013271720314⟩,
  ⟨229, 107, 7, 31284744271897134952788693012340739601571025189942641288443600355403⟩,
  ⟨229, 122, 7, 31284744271897134952788693012340739601571025189942641288443600355403⟩]

def l34_0 : List (Nat × Nat) := []

theorem a34_0 : (g34_0).all (G33.approved 34 0 11) = true := by decide +kernel

theorem s34_0_0 : G33.spanB (G33.checked g34_0 l34_0) 0 128 = true := by decide +kernel

theorem s34_0_128 : G33.spanB (G33.checked g34_0 l34_0) 128 128 = true := by decide +kernel

theorem s34_0_256 : G33.spanB (G33.checked g34_0 l34_0) 256 128 = true := by decide +kernel

theorem s34_0_384 : G33.spanB (G33.checked g34_0 l34_0) 384 128 = true := by decide +kernel

theorem s34_0_512 : G33.spanB (G33.checked g34_0 l34_0) 512 128 = true := by decide +kernel

theorem s34_0_640 : G33.spanB (G33.checked g34_0 l34_0) 640 128 = true := by decide +kernel

theorem s34_0_768 : G33.spanB (G33.checked g34_0 l34_0) 768 128 = true := by decide +kernel

theorem s34_0_896 : G33.spanB (G33.checked g34_0 l34_0) 896 128 = true := by decide +kernel

theorem s34_0_1024 : G33.spanB (G33.checked g34_0 l34_0) 1024 128 = true := by decide +kernel

theorem s34_0_1152 : G33.spanB (G33.checked g34_0 l34_0) 1152 128 = true := by decide +kernel

theorem s34_0_1280 : G33.spanB (G33.checked g34_0 l34_0) 1280 128 = true := by decide +kernel

theorem s34_0_1408 : G33.spanB (G33.checked g34_0 l34_0) 1408 128 = true := by decide +kernel

theorem s34_0_1536 : G33.spanB (G33.checked g34_0 l34_0) 1536 128 = true := by decide +kernel

theorem e34_0 : ∀ j, j < 1664 → G33.checked g34_0 l34_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s34_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s34_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s34_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s34_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s34_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s34_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s34_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s34_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s34_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s34_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s34_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s34_0_1408 (by omega) (by omega)
  exact G33.readSpan s34_0_1536 (by omega) (by omega)

theorem shut34_0 : G33.Shut 11 (34, 0) :=
  G33.finish (G33.packCert g34_0 a34_0 e34_0) (by
    intro t ht
    simp [l34_0] at ht)

def g34_1 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 109003164194⟩,
  ⟨37, 31, 10, 92646592514⟩,
  ⟨61, 11, 9, 1373745221078200328⟩,
  ⟨61, 50, 9, 955159924716972899⟩,
  ⟨73, 27, 9, 4178775910927485927952⟩,
  ⟨73, 46, 9, 1372442859284095565859⟩,
  ⟨97, 22, 9, 23095471614564292570321533980⟩,
  ⟨97, 75, 9, 141787807687589006809764135553⟩,
  ⟨109, 33, 8, 103005873014161969412406165913864⟩,
  ⟨109, 76, 8, 496981439532638650077817075168259⟩,
  ⟨157, 28, 8, 931431159247462068624610321092498711672893632⟩,
  ⟨157, 129, 8, 86353536751783019907322077148383065491361517616⟩,
  ⟨181, 19, 8, 287343105163550515818892071806274020466577516697772200⟩,
  ⟨181, 162, 8, 2115926995065249098295765641697218757269489653850387000⟩,
  ⟨193, 81, 8, 6832647878849133666969383099724143535726181598607845426978⟩,
  ⟨193, 112, 8, 2499047138420535103958519616552729109809136961446730796280⟩,
  ⟨229, 107, 7, 1900786009329024676837785161249083544471451960201213553150319926629⟩]

def l34_1 : List (Nat × Nat) := []

theorem a34_1 : (g34_1).all (G33.approved 34 1 11) = true := by decide +kernel

theorem s34_1_0 : G33.spanB (G33.checked g34_1 l34_1) 0 128 = true := by decide +kernel

theorem s34_1_128 : G33.spanB (G33.checked g34_1 l34_1) 128 128 = true := by decide +kernel

theorem s34_1_256 : G33.spanB (G33.checked g34_1 l34_1) 256 128 = true := by decide +kernel

theorem s34_1_384 : G33.spanB (G33.checked g34_1 l34_1) 384 128 = true := by decide +kernel

theorem s34_1_512 : G33.spanB (G33.checked g34_1 l34_1) 512 128 = true := by decide +kernel

theorem s34_1_640 : G33.spanB (G33.checked g34_1 l34_1) 640 128 = true := by decide +kernel

theorem s34_1_768 : G33.spanB (G33.checked g34_1 l34_1) 768 128 = true := by decide +kernel

theorem s34_1_896 : G33.spanB (G33.checked g34_1 l34_1) 896 128 = true := by decide +kernel

theorem s34_1_1024 : G33.spanB (G33.checked g34_1 l34_1) 1024 128 = true := by decide +kernel

theorem s34_1_1152 : G33.spanB (G33.checked g34_1 l34_1) 1152 128 = true := by decide +kernel

theorem s34_1_1280 : G33.spanB (G33.checked g34_1 l34_1) 1280 128 = true := by decide +kernel

theorem s34_1_1408 : G33.spanB (G33.checked g34_1 l34_1) 1408 128 = true := by decide +kernel

theorem s34_1_1536 : G33.spanB (G33.checked g34_1 l34_1) 1536 128 = true := by decide +kernel

theorem e34_1 : ∀ j, j < 1664 → G33.checked g34_1 l34_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s34_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s34_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s34_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s34_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s34_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s34_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s34_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s34_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s34_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s34_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s34_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s34_1_1408 (by omega) (by omega)
  exact G33.readSpan s34_1_1536 (by omega) (by omega)

theorem shut34_1 : G33.Shut 11 (34, 1) :=
  G33.finish (G33.packCert g34_1 a34_1 e34_1) (by
    intro t ht
    simp [l34_1] at ht)

def g34_2 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 68766995050⟩,
  ⟨37, 31, 10, 9742504996⟩,
  ⟨61, 11, 9, 1752474268973154392⟩,
  ⟨61, 50, 9, 950596522229808⟩,
  ⟨73, 27, 9, 1435640605801000896612⟩,
  ⟨73, 46, 9, 907479021627943821580⟩,
  ⟨97, 22, 9, 93477966942722785361774511201⟩,
  ⟨97, 75, 9, 39840244833388869272299676160⟩,
  ⟨109, 33, 8, 250539849349475083259616227119616⟩,
  ⟨109, 76, 8, 310666085778756597465528624240059⟩,
  ⟨157, 28, 8, 137158370432113892182059965268290756688712509513⟩,
  ⟨157, 129, 8, 108662843486399713077484472414128347424741377668⟩,
  ⟨181, 19, 8, 1031188104424605914750171306643681575751911148504526094⟩,
  ⟨181, 162, 8, 385186558245375114224795697241008497363952789169948818⟩,
  ⟨193, 81, 8, 1925937394173726483720256809021443214458253014349284901025⟩]

def l34_2 : List (Nat × Nat) := []

theorem a34_2 : (g34_2).all (G33.approved 34 2 11) = true := by decide +kernel

theorem s34_2_0 : G33.spanB (G33.checked g34_2 l34_2) 0 128 = true := by decide +kernel

theorem s34_2_128 : G33.spanB (G33.checked g34_2 l34_2) 128 128 = true := by decide +kernel

theorem s34_2_256 : G33.spanB (G33.checked g34_2 l34_2) 256 128 = true := by decide +kernel

theorem s34_2_384 : G33.spanB (G33.checked g34_2 l34_2) 384 128 = true := by decide +kernel

theorem s34_2_512 : G33.spanB (G33.checked g34_2 l34_2) 512 128 = true := by decide +kernel

theorem s34_2_640 : G33.spanB (G33.checked g34_2 l34_2) 640 128 = true := by decide +kernel

theorem s34_2_768 : G33.spanB (G33.checked g34_2 l34_2) 768 128 = true := by decide +kernel

theorem s34_2_896 : G33.spanB (G33.checked g34_2 l34_2) 896 128 = true := by decide +kernel

theorem s34_2_1024 : G33.spanB (G33.checked g34_2 l34_2) 1024 128 = true := by decide +kernel

theorem s34_2_1152 : G33.spanB (G33.checked g34_2 l34_2) 1152 128 = true := by decide +kernel

theorem s34_2_1280 : G33.spanB (G33.checked g34_2 l34_2) 1280 128 = true := by decide +kernel

theorem s34_2_1408 : G33.spanB (G33.checked g34_2 l34_2) 1408 128 = true := by decide +kernel

theorem s34_2_1536 : G33.spanB (G33.checked g34_2 l34_2) 1536 128 = true := by decide +kernel

theorem e34_2 : ∀ j, j < 1664 → G33.checked g34_2 l34_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s34_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s34_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s34_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s34_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s34_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s34_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s34_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s34_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s34_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s34_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s34_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s34_2_1408 (by omega) (by omega)
  exact G33.readSpan s34_2_1536 (by omega) (by omega)

theorem shut34_2 : G33.Shut 11 (34, 2) :=
  G33.finish (G33.packCert g34_2 a34_2 e34_2) (by
    intro t ht
    simp [l34_2] at ht)

def g34_3 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 38836324496⟩,
  ⟨37, 31, 10, 40139601664⟩,
  ⟨61, 11, 9, 72058043671751936⟩,
  ⟨61, 50, 9, 882714377284879939⟩,
  ⟨73, 27, 9, 4870491368889959854168⟩,
  ⟨73, 46, 9, 7683623140011668966528⟩,
  ⟨97, 22, 9, 16596799681247298847411634304⟩,
  ⟨97, 75, 9, 139041359011524716689617854580⟩,
  ⟨109, 33, 8, 83051777655338168035330327123236⟩,
  ⟨109, 76, 8, 8659239162015379701595123092510⟩,
  ⟨157, 28, 8, 50378809963565630851629452921562456146900428145⟩,
  ⟨157, 129, 8, 24985381199872894198717935913135973498011910958⟩,
  ⟨181, 19, 8, 957814211727318185185189221841780061153414264943861804⟩,
  ⟨181, 162, 8, 2299601510564849980866044387065095914383901652105921026⟩,
  ⟨193, 81, 8, 1889712616071394938121755784916347566676028445424447652644⟩,
  ⟨193, 112, 8, 9430978449688017110234309945086572005476715328904700670546⟩,
  ⟨229, 107, 7, 168927634908834341071323425342505266262094254577017918235436613635078⟩,
  ⟨229, 122, 7, 334483356968929448339400377459253290152801055253814016642127601033540⟩]

def l34_3 : List (Nat × Nat) := []

theorem a34_3 : (g34_3).all (G33.approved 34 3 11) = true := by decide +kernel

theorem s34_3_0 : G33.spanB (G33.checked g34_3 l34_3) 0 128 = true := by decide +kernel

theorem s34_3_128 : G33.spanB (G33.checked g34_3 l34_3) 128 128 = true := by decide +kernel

theorem s34_3_256 : G33.spanB (G33.checked g34_3 l34_3) 256 128 = true := by decide +kernel

theorem s34_3_384 : G33.spanB (G33.checked g34_3 l34_3) 384 128 = true := by decide +kernel

theorem s34_3_512 : G33.spanB (G33.checked g34_3 l34_3) 512 128 = true := by decide +kernel

theorem s34_3_640 : G33.spanB (G33.checked g34_3 l34_3) 640 128 = true := by decide +kernel

theorem s34_3_768 : G33.spanB (G33.checked g34_3 l34_3) 768 128 = true := by decide +kernel

theorem s34_3_896 : G33.spanB (G33.checked g34_3 l34_3) 896 128 = true := by decide +kernel

theorem s34_3_1024 : G33.spanB (G33.checked g34_3 l34_3) 1024 128 = true := by decide +kernel

theorem s34_3_1152 : G33.spanB (G33.checked g34_3 l34_3) 1152 128 = true := by decide +kernel

theorem s34_3_1280 : G33.spanB (G33.checked g34_3 l34_3) 1280 128 = true := by decide +kernel

theorem s34_3_1408 : G33.spanB (G33.checked g34_3 l34_3) 1408 128 = true := by decide +kernel

theorem s34_3_1536 : G33.spanB (G33.checked g34_3 l34_3) 1536 128 = true := by decide +kernel

theorem e34_3 : ∀ j, j < 1664 → G33.checked g34_3 l34_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s34_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s34_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s34_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s34_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s34_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s34_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s34_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s34_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s34_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s34_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s34_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s34_3_1408 (by omega) (by omega)
  exact G33.readSpan s34_3_1536 (by omega) (by omega)

theorem shut34_3 : G33.Shut 11 (34, 3) :=
  G33.finish (G33.packCert g34_3 a34_3 e34_3) (by
    intro t ht
    simp [l34_3] at ht)

def g34_4 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 996165284⟩,
  ⟨37, 31, 10, 99053997589⟩,
  ⟨61, 11, 9, 108475105466098852⟩,
  ⟨61, 50, 9, 38299293966401668⟩,
  ⟨73, 27, 9, 1721965954347017982722⟩,
  ⟨73, 46, 9, 5368146953049295984401⟩,
  ⟨97, 22, 9, 35049380573128481008218290248⟩,
  ⟨97, 75, 9, 14856575004485752871897586482⟩,
  ⟨109, 33, 8, 289392024436859661586592447023136⟩,
  ⟨109, 76, 8, 355542975715965405222310497751744⟩,
  ⟨157, 28, 8, 5780515678649011860430789085476189247039213840⟩,
  ⟨157, 129, 8, 95046494888477193679096393956387917927874877193⟩,
  ⟨181, 19, 8, 1248613468729825846373099453609319224995710911156733969⟩,
  ⟨181, 162, 8, 188842700046689311123038176198453683974014080605656389⟩,
  ⟨193, 81, 8, 296386081035412344909184935864035571621544139273053495842⟩,
  ⟨193, 112, 8, 3230704570291488601768335761619211888451203048303881093964⟩,
  ⟨229, 107, 7, 35807026099279107653658742723273617929945888987068604011846985319987⟩,
  ⟨229, 122, 7, 652561142664258942525936397870573070269125505822641369826371712368851⟩,
  ⟨241, 64, 7, 667585991501517652399785521984893721663730917908298575146155591435584010⟩]

def l34_4 : List (Nat × Nat) := []

theorem a34_4 : (g34_4).all (G33.approved 34 4 11) = true := by decide +kernel

theorem s34_4_0 : G33.spanB (G33.checked g34_4 l34_4) 0 128 = true := by decide +kernel

theorem s34_4_128 : G33.spanB (G33.checked g34_4 l34_4) 128 128 = true := by decide +kernel

theorem s34_4_256 : G33.spanB (G33.checked g34_4 l34_4) 256 128 = true := by decide +kernel

theorem s34_4_384 : G33.spanB (G33.checked g34_4 l34_4) 384 128 = true := by decide +kernel

theorem s34_4_512 : G33.spanB (G33.checked g34_4 l34_4) 512 128 = true := by decide +kernel

theorem s34_4_640 : G33.spanB (G33.checked g34_4 l34_4) 640 128 = true := by decide +kernel

theorem s34_4_768 : G33.spanB (G33.checked g34_4 l34_4) 768 128 = true := by decide +kernel

theorem s34_4_896 : G33.spanB (G33.checked g34_4 l34_4) 896 128 = true := by decide +kernel

theorem s34_4_1024 : G33.spanB (G33.checked g34_4 l34_4) 1024 128 = true := by decide +kernel

theorem s34_4_1152 : G33.spanB (G33.checked g34_4 l34_4) 1152 128 = true := by decide +kernel

theorem s34_4_1280 : G33.spanB (G33.checked g34_4 l34_4) 1280 128 = true := by decide +kernel

theorem s34_4_1408 : G33.spanB (G33.checked g34_4 l34_4) 1408 128 = true := by decide +kernel

theorem s34_4_1536 : G33.spanB (G33.checked g34_4 l34_4) 1536 128 = true := by decide +kernel

theorem e34_4 : ∀ j, j < 1664 → G33.checked g34_4 l34_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s34_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s34_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s34_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s34_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s34_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s34_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s34_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s34_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s34_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s34_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s34_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s34_4_1408 (by omega) (by omega)
  exact G33.readSpan s34_4_1536 (by omega) (by omega)

theorem shut34_4 : G33.Shut 11 (34, 4) :=
  G33.finish (G33.packCert g34_4 a34_4 e34_4) (by
    intro t ht
    simp [l34_4] at ht)

def g34_5 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 43420090939⟩,
  ⟨37, 31, 10, 6648789004⟩,
  ⟨61, 11, 9, 1337717523566825613⟩,
  ⟨61, 50, 9, 921013671251281606⟩,
  ⟨73, 27, 9, 1939225320601191276686⟩,
  ⟨73, 46, 9, 3394617775697303962242⟩,
  ⟨97, 22, 9, 79315319644837829467618476325⟩,
  ⟨97, 75, 9, 45058142330897661074510271752⟩,
  ⟨109, 33, 8, 182543594197622043440820194031671⟩,
  ⟨109, 76, 8, 147124087283907972610722881629394⟩,
  ⟨157, 28, 8, 115609167266492756478052353559248697174685704330⟩,
  ⟨157, 129, 8, 60594959039757944029283750801999348676381721154⟩,
  ⟨181, 19, 8, 2895015815181179545172378364644196132035365170318341208⟩,
  ⟨181, 162, 8, 2305060107113667266099062386305788129014613343850516608⟩,
  ⟨193, 81, 8, 2835572833062584309435180868051715023206695026813871403146⟩,
  ⟨193, 112, 8, 1582014490120227497338225325732374581429654938680126149496⟩,
  ⟨229, 107, 7, 28381906963683236323168223688131311647715011965832448204486658497296⟩,
  ⟨229, 122, 7, 80900429787474056268128495229475382072407414678405987560150311300745⟩]

def l34_5 : List (Nat × Nat) := []

theorem a34_5 : (g34_5).all (G33.approved 34 5 11) = true := by decide +kernel

theorem s34_5_0 : G33.spanB (G33.checked g34_5 l34_5) 0 128 = true := by decide +kernel

theorem s34_5_128 : G33.spanB (G33.checked g34_5 l34_5) 128 128 = true := by decide +kernel

theorem s34_5_256 : G33.spanB (G33.checked g34_5 l34_5) 256 128 = true := by decide +kernel

theorem s34_5_384 : G33.spanB (G33.checked g34_5 l34_5) 384 128 = true := by decide +kernel

theorem s34_5_512 : G33.spanB (G33.checked g34_5 l34_5) 512 128 = true := by decide +kernel

theorem s34_5_640 : G33.spanB (G33.checked g34_5 l34_5) 640 128 = true := by decide +kernel

theorem s34_5_768 : G33.spanB (G33.checked g34_5 l34_5) 768 128 = true := by decide +kernel

theorem s34_5_896 : G33.spanB (G33.checked g34_5 l34_5) 896 128 = true := by decide +kernel

theorem s34_5_1024 : G33.spanB (G33.checked g34_5 l34_5) 1024 128 = true := by decide +kernel

theorem s34_5_1152 : G33.spanB (G33.checked g34_5 l34_5) 1152 128 = true := by decide +kernel

theorem s34_5_1280 : G33.spanB (G33.checked g34_5 l34_5) 1280 128 = true := by decide +kernel

theorem s34_5_1408 : G33.spanB (G33.checked g34_5 l34_5) 1408 128 = true := by decide +kernel

theorem s34_5_1536 : G33.spanB (G33.checked g34_5 l34_5) 1536 128 = true := by decide +kernel

theorem e34_5 : ∀ j, j < 1664 → G33.checked g34_5 l34_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s34_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s34_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s34_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s34_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s34_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s34_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s34_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s34_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s34_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s34_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s34_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s34_5_1408 (by omega) (by omega)
  exact G33.readSpan s34_5_1536 (by omega) (by omega)

theorem shut34_5 : G33.Shut 11 (34, 5) :=
  G33.finish (G33.packCert g34_5 a34_5 e34_5) (by
    intro t ht
    simp [l34_5] at ht)

end QEG

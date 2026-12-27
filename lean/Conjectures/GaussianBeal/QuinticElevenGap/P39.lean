import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 27+14i, 27+15i, 27+16i, 27+17i, 27+18i, 27+19i, 27+20i, 27+21i, 27+22i, 27+23i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g27_14 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 71613566275⟩,
  ⟨37, 31, 10, 36777329870⟩,
  ⟨61, 11, 9, 1762044358076399688⟩,
  ⟨61, 50, 9, 1752474268973154392⟩,
  ⟨73, 27, 9, 526495861070182812448⟩,
  ⟨73, 46, 9, 7831382018530307214948⟩,
  ⟨97, 22, 9, 105393097838348297599987620200⟩,
  ⟨97, 75, 9, 333780288764204729065763844⟩,
  ⟨109, 33, 8, 355160432422227890847272169507146⟩,
  ⟨109, 76, 8, 496981439532638650077817075168259⟩,
  ⟨157, 28, 8, 161828368952207117777248865154734591293585371138⟩,
  ⟨157, 129, 8, 94569191828787693802235651248317410727076638292⟩,
  ⟨181, 19, 8, 15180803062035735668481170667796272001950285958663394⟩,
  ⟨181, 162, 8, 1181222343964627519038317696283618805249520893348810800⟩,
  ⟨193, 81, 8, 1925937394173726483720256809021443214458253014349284901025⟩,
  ⟨193, 112, 8, 3191467609915316690725336060831179122674188331918928257696⟩]

def l27_14 : List (Nat × Nat) := []

theorem a27_14 : (g27_14).all (G33.approved 27 14 11) = true := by decide +kernel

theorem s27_14_0 : G33.spanB (G33.checked g27_14 l27_14) 0 128 = true := by decide +kernel

theorem s27_14_128 : G33.spanB (G33.checked g27_14 l27_14) 128 128 = true := by decide +kernel

theorem s27_14_256 : G33.spanB (G33.checked g27_14 l27_14) 256 128 = true := by decide +kernel

theorem s27_14_384 : G33.spanB (G33.checked g27_14 l27_14) 384 128 = true := by decide +kernel

theorem s27_14_512 : G33.spanB (G33.checked g27_14 l27_14) 512 128 = true := by decide +kernel

theorem s27_14_640 : G33.spanB (G33.checked g27_14 l27_14) 640 128 = true := by decide +kernel

theorem s27_14_768 : G33.spanB (G33.checked g27_14 l27_14) 768 128 = true := by decide +kernel

theorem s27_14_896 : G33.spanB (G33.checked g27_14 l27_14) 896 128 = true := by decide +kernel

theorem s27_14_1024 : G33.spanB (G33.checked g27_14 l27_14) 1024 128 = true := by decide +kernel

theorem s27_14_1152 : G33.spanB (G33.checked g27_14 l27_14) 1152 128 = true := by decide +kernel

theorem s27_14_1280 : G33.spanB (G33.checked g27_14 l27_14) 1280 128 = true := by decide +kernel

theorem s27_14_1408 : G33.spanB (G33.checked g27_14 l27_14) 1408 128 = true := by decide +kernel

theorem s27_14_1536 : G33.spanB (G33.checked g27_14 l27_14) 1536 128 = true := by decide +kernel

theorem e27_14 : ∀ j, j < 1664 → G33.checked g27_14 l27_14 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s27_14_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s27_14_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s27_14_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s27_14_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s27_14_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s27_14_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s27_14_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s27_14_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s27_14_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s27_14_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s27_14_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s27_14_1408 (by omega) (by omega)
  exact G33.readSpan s27_14_1536 (by omega) (by omega)

theorem shut27_14 : G33.Shut 11 (27, 14) :=
  G33.finish (G33.packCert g27_14 a27_14 e27_14) (by
    intro t ht
    simp [l27_14] at ht)

def g27_15 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 40863007037⟩,
  ⟨37, 31, 10, 18260110379⟩,
  ⟨61, 11, 9, 1000934938590421703⟩,
  ⟨61, 50, 9, 1373745221078200328⟩,
  ⟨73, 27, 9, 5018602448409779529758⟩,
  ⟨73, 46, 9, 2960003311336788919024⟩,
  ⟨97, 22, 9, 119229484815911279796104505620⟩,
  ⟨97, 75, 9, 1551065606736047658585067855⟩,
  ⟨109, 33, 8, 36603541804409774878313322961547⟩,
  ⟨109, 76, 8, 310666085778756597465528624240059⟩,
  ⟨157, 28, 8, 105508707492464279575094680499621129011051749446⟩,
  ⟨157, 129, 8, 24147184450962385260656806221453871456652106051⟩,
  ⟨181, 19, 8, 1569163646467588354322701462828113542158809339175436896⟩,
  ⟨181, 162, 8, 1356310057699442766838507228322282509197662717093749854⟩,
  ⟨193, 81, 8, 1889712616071394938121755784916347566676028445424447652644⟩,
  ⟨193, 112, 8, 2480349367389681202485897854472609757436309102024687501456⟩,
  ⟨229, 107, 7, 10571605322312091032602418555300013989856626955423023646988934590632⟩,
  ⟨229, 122, 7, 109722965197672814494876105248131978612574393268530581895848994686144⟩]

def l27_15 : List (Nat × Nat) := []

theorem a27_15 : (g27_15).all (G33.approved 27 15 11) = true := by decide +kernel

theorem s27_15_0 : G33.spanB (G33.checked g27_15 l27_15) 0 128 = true := by decide +kernel

theorem s27_15_128 : G33.spanB (G33.checked g27_15 l27_15) 128 128 = true := by decide +kernel

theorem s27_15_256 : G33.spanB (G33.checked g27_15 l27_15) 256 128 = true := by decide +kernel

theorem s27_15_384 : G33.spanB (G33.checked g27_15 l27_15) 384 128 = true := by decide +kernel

theorem s27_15_512 : G33.spanB (G33.checked g27_15 l27_15) 512 128 = true := by decide +kernel

theorem s27_15_640 : G33.spanB (G33.checked g27_15 l27_15) 640 128 = true := by decide +kernel

theorem s27_15_768 : G33.spanB (G33.checked g27_15 l27_15) 768 128 = true := by decide +kernel

theorem s27_15_896 : G33.spanB (G33.checked g27_15 l27_15) 896 128 = true := by decide +kernel

theorem s27_15_1024 : G33.spanB (G33.checked g27_15 l27_15) 1024 128 = true := by decide +kernel

theorem s27_15_1152 : G33.spanB (G33.checked g27_15 l27_15) 1152 128 = true := by decide +kernel

theorem s27_15_1280 : G33.spanB (G33.checked g27_15 l27_15) 1280 128 = true := by decide +kernel

theorem s27_15_1408 : G33.spanB (G33.checked g27_15 l27_15) 1408 128 = true := by decide +kernel

theorem s27_15_1536 : G33.spanB (G33.checked g27_15 l27_15) 1536 128 = true := by decide +kernel

theorem e27_15 : ∀ j, j < 1664 → G33.checked g27_15 l27_15 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s27_15_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s27_15_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s27_15_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s27_15_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s27_15_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s27_15_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s27_15_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s27_15_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s27_15_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s27_15_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s27_15_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s27_15_1408 (by omega) (by omega)
  exact G33.readSpan s27_15_1536 (by omega) (by omega)

theorem shut27_15 : G33.Shut 11 (27, 15) :=
  G33.finish (G33.packCert g27_15 a27_15 e27_15) (by
    intro t ht
    simp [l27_15] at ht)

def g27_16 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 86711124⟩,
  ⟨37, 31, 10, 29356015634⟩,
  ⟨61, 11, 9, 669374406688763217⟩,
  ⟨61, 50, 9, 288618383766719267⟩,
  ⟨73, 27, 9, 1560408641527979714227⟩,
  ⟨73, 46, 9, 355268182360602264800⟩,
  ⟨97, 22, 9, 87197789986168170004896559796⟩,
  ⟨97, 75, 9, 19885357562818159289841123689⟩,
  ⟨109, 33, 8, 16610839447268358468131596624674⟩,
  ⟨109, 76, 8, 8659239162015379701595123092510⟩,
  ⟨157, 28, 8, 715585660375764471200303730591360885969651361⟩,
  ⟨157, 129, 8, 166632719817047675010651417659030275135517065608⟩,
  ⟨181, 19, 8, 223041226405414997767700491542988542748794115550408719⟩,
  ⟨181, 162, 8, 815087113900808669885368699561313249892028171818978084⟩,
  ⟨193, 81, 8, 296386081035412344909184935864035571621544139273053495842⟩,
  ⟨193, 112, 8, 567407912678942012096987674719314212002048256311026516666⟩,
  ⟨229, 107, 7, 331004973792696986262124951196634486463541406175172497916023150818441⟩,
  ⟨229, 122, 7, 138232360730410665609683956874844445528923764024675779217200529547974⟩]

def l27_16 : List (Nat × Nat) := []

theorem a27_16 : (g27_16).all (G33.approved 27 16 11) = true := by decide +kernel

theorem s27_16_0 : G33.spanB (G33.checked g27_16 l27_16) 0 128 = true := by decide +kernel

theorem s27_16_128 : G33.spanB (G33.checked g27_16 l27_16) 128 128 = true := by decide +kernel

theorem s27_16_256 : G33.spanB (G33.checked g27_16 l27_16) 256 128 = true := by decide +kernel

theorem s27_16_384 : G33.spanB (G33.checked g27_16 l27_16) 384 128 = true := by decide +kernel

theorem s27_16_512 : G33.spanB (G33.checked g27_16 l27_16) 512 128 = true := by decide +kernel

theorem s27_16_640 : G33.spanB (G33.checked g27_16 l27_16) 640 128 = true := by decide +kernel

theorem s27_16_768 : G33.spanB (G33.checked g27_16 l27_16) 768 128 = true := by decide +kernel

theorem s27_16_896 : G33.spanB (G33.checked g27_16 l27_16) 896 128 = true := by decide +kernel

theorem s27_16_1024 : G33.spanB (G33.checked g27_16 l27_16) 1024 128 = true := by decide +kernel

theorem s27_16_1152 : G33.spanB (G33.checked g27_16 l27_16) 1152 128 = true := by decide +kernel

theorem s27_16_1280 : G33.spanB (G33.checked g27_16 l27_16) 1280 128 = true := by decide +kernel

theorem s27_16_1408 : G33.spanB (G33.checked g27_16 l27_16) 1408 128 = true := by decide +kernel

theorem s27_16_1536 : G33.spanB (G33.checked g27_16 l27_16) 1536 128 = true := by decide +kernel

theorem e27_16 : ∀ j, j < 1664 → G33.checked g27_16 l27_16 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s27_16_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s27_16_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s27_16_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s27_16_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s27_16_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s27_16_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s27_16_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s27_16_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s27_16_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s27_16_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s27_16_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s27_16_1408 (by omega) (by omega)
  exact G33.readSpan s27_16_1536 (by omega) (by omega)

theorem shut27_16 : G33.Shut 11 (27, 16) :=
  G33.finish (G33.packCert g27_16 a27_16 e27_16) (by
    intro t ht
    simp [l27_16] at ht)

def g27_17 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 20804803056⟩,
  ⟨37, 31, 10, 104258352273⟩,
  ⟨61, 11, 9, 1160259719500677144⟩,
  ⟨61, 50, 9, 955159924716972899⟩,
  ⟨73, 27, 9, 643240874749110788352⟩,
  ⟨73, 46, 9, 8860788656999711883298⟩,
  ⟨97, 22, 9, 40571903547513000413546053908⟩,
  ⟨97, 75, 9, 69614881227398585202097788232⟩,
  ⟨109, 33, 8, 30518026716214544694303372058561⟩,
  ⟨109, 76, 8, 355542975715965405222310497751744⟩,
  ⟨157, 28, 8, 18844130049329796208924371711686891894447933675⟩,
  ⟨157, 129, 8, 47655349778928166326416861975526378351767733298⟩,
  ⟨181, 19, 8, 851649317164035586777671328980552788710755550396713314⟩,
  ⟨181, 162, 8, 1584902295362757877618483939999803131719461637202543876⟩,
  ⟨193, 81, 8, 2835572833062584309435180868051715023206695026813871403146⟩,
  ⟨193, 112, 8, 3960312188184808484958376995345268527532291179759804664067⟩,
  ⟨229, 107, 7, 466331159539067533399650385444155388852941954176055151704733950937936⟩,
  ⟨229, 122, 7, 540098006485261875639504550226797174250194650012455260683049589813536⟩,
  ⟨241, 64, 7, 1110184917864231112208730414919909683471203502906257446836192463111352472⟩]

def l27_17 : List (Nat × Nat) := []

theorem a27_17 : (g27_17).all (G33.approved 27 17 11) = true := by decide +kernel

theorem s27_17_0 : G33.spanB (G33.checked g27_17 l27_17) 0 128 = true := by decide +kernel

theorem s27_17_128 : G33.spanB (G33.checked g27_17 l27_17) 128 128 = true := by decide +kernel

theorem s27_17_256 : G33.spanB (G33.checked g27_17 l27_17) 256 128 = true := by decide +kernel

theorem s27_17_384 : G33.spanB (G33.checked g27_17 l27_17) 384 128 = true := by decide +kernel

theorem s27_17_512 : G33.spanB (G33.checked g27_17 l27_17) 512 128 = true := by decide +kernel

theorem s27_17_640 : G33.spanB (G33.checked g27_17 l27_17) 640 128 = true := by decide +kernel

theorem s27_17_768 : G33.spanB (G33.checked g27_17 l27_17) 768 128 = true := by decide +kernel

theorem s27_17_896 : G33.spanB (G33.checked g27_17 l27_17) 896 128 = true := by decide +kernel

theorem s27_17_1024 : G33.spanB (G33.checked g27_17 l27_17) 1024 128 = true := by decide +kernel

theorem s27_17_1152 : G33.spanB (G33.checked g27_17 l27_17) 1152 128 = true := by decide +kernel

theorem s27_17_1280 : G33.spanB (G33.checked g27_17 l27_17) 1280 128 = true := by decide +kernel

theorem s27_17_1408 : G33.spanB (G33.checked g27_17 l27_17) 1408 128 = true := by decide +kernel

theorem s27_17_1536 : G33.spanB (G33.checked g27_17 l27_17) 1536 128 = true := by decide +kernel

theorem e27_17 : ∀ j, j < 1664 → G33.checked g27_17 l27_17 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s27_17_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s27_17_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s27_17_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s27_17_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s27_17_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s27_17_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s27_17_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s27_17_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s27_17_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s27_17_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s27_17_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s27_17_1408 (by omega) (by omega)
  exact G33.readSpan s27_17_1536 (by omega) (by omega)

theorem shut27_17 : G33.Shut 11 (27, 17) :=
  G33.finish (G33.packCert g27_17 a27_17 e27_17) (by
    intro t ht
    simp [l27_17] at ht)

def g27_18 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 96276644108⟩,
  ⟨37, 31, 10, 71555327024⟩,
  ⟨61, 11, 9, 1312208762290969896⟩,
  ⟨61, 50, 9, 950596522229808⟩,
  ⟨73, 27, 9, 376007390538536519682⟩,
  ⟨73, 46, 9, 5710465953238689752233⟩,
  ⟨97, 22, 9, 12392103946405933399121402696⟩,
  ⟨97, 75, 9, 7583064110334916469439283667⟩,
  ⟨109, 33, 8, 373959421163346260502149380177999⟩,
  ⟨109, 76, 8, 147124087283907972610722881629394⟩,
  ⟨157, 28, 8, 158800645465641717055162248972309573468575369860⟩,
  ⟨157, 129, 8, 17182768327405006128995408948668048504837833020⟩,
  ⟨181, 19, 8, 1894866154930446922773647398620324873350816677954724143⟩,
  ⟨181, 162, 8, 1700126005797885147025764994007280941141257028996170016⟩,
  ⟨193, 81, 8, 1572496770836199929777184735059903921371170784895684929614⟩,
  ⟨193, 112, 8, 140254877008495243538408836411763580913535589627177449984⟩,
  ⟨229, 107, 7, 543911933401808219047349739994854862218056653614315351290186757081415⟩,
  ⟨229, 122, 7, 676623291843694711603231245667937879067212216970590418877253253398588⟩]

def l27_18 : List (Nat × Nat) := []

theorem a27_18 : (g27_18).all (G33.approved 27 18 11) = true := by decide +kernel

theorem s27_18_0 : G33.spanB (G33.checked g27_18 l27_18) 0 128 = true := by decide +kernel

theorem s27_18_128 : G33.spanB (G33.checked g27_18 l27_18) 128 128 = true := by decide +kernel

theorem s27_18_256 : G33.spanB (G33.checked g27_18 l27_18) 256 128 = true := by decide +kernel

theorem s27_18_384 : G33.spanB (G33.checked g27_18 l27_18) 384 128 = true := by decide +kernel

theorem s27_18_512 : G33.spanB (G33.checked g27_18 l27_18) 512 128 = true := by decide +kernel

theorem s27_18_640 : G33.spanB (G33.checked g27_18 l27_18) 640 128 = true := by decide +kernel

theorem s27_18_768 : G33.spanB (G33.checked g27_18 l27_18) 768 128 = true := by decide +kernel

theorem s27_18_896 : G33.spanB (G33.checked g27_18 l27_18) 896 128 = true := by decide +kernel

theorem s27_18_1024 : G33.spanB (G33.checked g27_18 l27_18) 1024 128 = true := by decide +kernel

theorem s27_18_1152 : G33.spanB (G33.checked g27_18 l27_18) 1152 128 = true := by decide +kernel

theorem s27_18_1280 : G33.spanB (G33.checked g27_18 l27_18) 1280 128 = true := by decide +kernel

theorem s27_18_1408 : G33.spanB (G33.checked g27_18 l27_18) 1408 128 = true := by decide +kernel

theorem s27_18_1536 : G33.spanB (G33.checked g27_18 l27_18) 1536 128 = true := by decide +kernel

theorem e27_18 : ∀ j, j < 1664 → G33.checked g27_18 l27_18 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s27_18_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s27_18_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s27_18_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s27_18_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s27_18_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s27_18_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s27_18_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s27_18_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s27_18_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s27_18_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s27_18_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s27_18_1408 (by omega) (by omega)
  exact G33.readSpan s27_18_1536 (by omega) (by omega)

theorem shut27_18 : G33.Shut 11 (27, 18) :=
  G33.finish (G33.packCert g27_18 a27_18 e27_18) (by
    intro t ht
    simp [l27_18] at ht)

def g27_19 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 71555327024⟩,
  ⟨37, 31, 10, 96276644108⟩,
  ⟨61, 11, 9, 1193457612507842957⟩,
  ⟨61, 50, 9, 882714377284879939⟩,
  ⟨73, 27, 9, 3551635395061923993860⟩,
  ⟨73, 46, 9, 38066720688013438224⟩,
  ⟨97, 22, 9, 79800046049467778137407386132⟩,
  ⟨97, 75, 9, 1245755740652270699663333040⟩,
  ⟨109, 33, 8, 529894126590076699003748065411351⟩,
  ⟨109, 76, 8, 21391924433254921290867094802593⟩,
  ⟨157, 28, 8, 1918005709018500718521825308562672352757862912⟩,
  ⟨157, 129, 8, 24367251526180673866158693201215587313670773064⟩,
  ⟨181, 19, 8, 1608079451710666112026880558041226705692837672785218311⟩,
  ⟨181, 162, 8, 110879936862629263717183030121928103345502406481183936⟩,
  ⟨193, 81, 8, 393157335111704125278494496944730969740655880252040472138⟩,
  ⟨193, 112, 8, 1134251090606268201717482735286153570940106722058940198470⟩,
  ⟨229, 107, 7, 608300834349915774677205455223220881204614774421714349111689238020891⟩,
  ⟨229, 122, 7, 377620680223477234266257756379194114592264835742499503789640489895194⟩,
  ⟨241, 64, 7, 887076821341124330242529613616890421819192076440640279330892047926984708⟩,
  ⟨241, 177, 7, 1014422830228765608380791245821595561641287130814840736328447771389850828⟩]

def l27_19 : List (Nat × Nat) := []

theorem a27_19 : (g27_19).all (G33.approved 27 19 11) = true := by decide +kernel

theorem s27_19_0 : G33.spanB (G33.checked g27_19 l27_19) 0 128 = true := by decide +kernel

theorem s27_19_128 : G33.spanB (G33.checked g27_19 l27_19) 128 128 = true := by decide +kernel

theorem s27_19_256 : G33.spanB (G33.checked g27_19 l27_19) 256 128 = true := by decide +kernel

theorem s27_19_384 : G33.spanB (G33.checked g27_19 l27_19) 384 128 = true := by decide +kernel

theorem s27_19_512 : G33.spanB (G33.checked g27_19 l27_19) 512 128 = true := by decide +kernel

theorem s27_19_640 : G33.spanB (G33.checked g27_19 l27_19) 640 128 = true := by decide +kernel

theorem s27_19_768 : G33.spanB (G33.checked g27_19 l27_19) 768 128 = true := by decide +kernel

theorem s27_19_896 : G33.spanB (G33.checked g27_19 l27_19) 896 128 = true := by decide +kernel

theorem s27_19_1024 : G33.spanB (G33.checked g27_19 l27_19) 1024 128 = true := by decide +kernel

theorem s27_19_1152 : G33.spanB (G33.checked g27_19 l27_19) 1152 128 = true := by decide +kernel

theorem s27_19_1280 : G33.spanB (G33.checked g27_19 l27_19) 1280 128 = true := by decide +kernel

theorem s27_19_1408 : G33.spanB (G33.checked g27_19 l27_19) 1408 128 = true := by decide +kernel

theorem s27_19_1536 : G33.spanB (G33.checked g27_19 l27_19) 1536 128 = true := by decide +kernel

theorem e27_19 : ∀ j, j < 1664 → G33.checked g27_19 l27_19 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s27_19_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s27_19_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s27_19_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s27_19_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s27_19_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s27_19_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s27_19_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s27_19_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s27_19_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s27_19_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s27_19_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s27_19_1408 (by omega) (by omega)
  exact G33.readSpan s27_19_1536 (by omega) (by omega)

theorem shut27_19 : G33.Shut 11 (27, 19) :=
  G33.finish (G33.packCert g27_19 a27_19 e27_19) (by
    intro t ht
    simp [l27_19] at ht)

def g27_20 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 104258352273⟩,
  ⟨37, 31, 10, 20804803056⟩,
  ⟨61, 11, 9, 2657387869636897⟩,
  ⟨61, 50, 9, 38299293966401668⟩,
  ⟨73, 27, 9, 153054368656534031105⟩,
  ⟨73, 46, 9, 4727213260444483524768⟩,
  ⟨97, 22, 9, 7740642303652554564063759637⟩,
  ⟨97, 75, 9, 22418490548846215025273080376⟩,
  ⟨109, 33, 8, 578049364083911042617880516756371⟩,
  ⟨109, 76, 8, 409055011240080379586510135369760⟩,
  ⟨157, 28, 8, 39305602431808642509169142266548412942443961377⟩,
  ⟨157, 129, 8, 4357890256886119813446073895616897110868813056⟩,
  ⟨181, 19, 8, 2183887601488727041071820033794612577819443071008516536⟩,
  ⟨181, 162, 8, 383529453437636107331999876918521381668900747275142192⟩,
  ⟨193, 81, 8, 8704798003823829136476112882801320271732530804591205570816⟩,
  ⟨193, 112, 8, 7271692053549842062725951341514963035555916926533989339912⟩,
  ⟨229, 107, 7, 691719783759900277471870370153176317363625580328037477726459944766213⟩]

def l27_20 : List (Nat × Nat) := []

theorem a27_20 : (g27_20).all (G33.approved 27 20 11) = true := by decide +kernel

theorem s27_20_0 : G33.spanB (G33.checked g27_20 l27_20) 0 128 = true := by decide +kernel

theorem s27_20_128 : G33.spanB (G33.checked g27_20 l27_20) 128 128 = true := by decide +kernel

theorem s27_20_256 : G33.spanB (G33.checked g27_20 l27_20) 256 128 = true := by decide +kernel

theorem s27_20_384 : G33.spanB (G33.checked g27_20 l27_20) 384 128 = true := by decide +kernel

theorem s27_20_512 : G33.spanB (G33.checked g27_20 l27_20) 512 128 = true := by decide +kernel

theorem s27_20_640 : G33.spanB (G33.checked g27_20 l27_20) 640 128 = true := by decide +kernel

theorem s27_20_768 : G33.spanB (G33.checked g27_20 l27_20) 768 128 = true := by decide +kernel

theorem s27_20_896 : G33.spanB (G33.checked g27_20 l27_20) 896 128 = true := by decide +kernel

theorem s27_20_1024 : G33.spanB (G33.checked g27_20 l27_20) 1024 128 = true := by decide +kernel

theorem s27_20_1152 : G33.spanB (G33.checked g27_20 l27_20) 1152 128 = true := by decide +kernel

theorem s27_20_1280 : G33.spanB (G33.checked g27_20 l27_20) 1280 128 = true := by decide +kernel

theorem s27_20_1408 : G33.spanB (G33.checked g27_20 l27_20) 1408 128 = true := by decide +kernel

theorem s27_20_1536 : G33.spanB (G33.checked g27_20 l27_20) 1536 128 = true := by decide +kernel

theorem e27_20 : ∀ j, j < 1664 → G33.checked g27_20 l27_20 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s27_20_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s27_20_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s27_20_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s27_20_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s27_20_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s27_20_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s27_20_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s27_20_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s27_20_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s27_20_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s27_20_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s27_20_1408 (by omega) (by omega)
  exact G33.readSpan s27_20_1536 (by omega) (by omega)

theorem shut27_20 : G33.Shut 11 (27, 20) :=
  G33.finish (G33.packCert g27_20 a27_20 e27_20) (by
    intro t ht
    simp [l27_20] at ht)

def g27_21 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 29356015634⟩,
  ⟨37, 31, 10, 86711124⟩,
  ⟨61, 11, 9, 75278037629529392⟩,
  ⟨61, 50, 9, 921013671251281606⟩,
  ⟨73, 27, 9, 7108071833674472001593⟩,
  ⟨73, 46, 9, 2405575522276334126092⟩,
  ⟨97, 22, 9, 16540569887190709953213047124⟩,
  ⟨97, 75, 9, 45187490644878707223118759939⟩,
  ⟨109, 33, 8, 20158884132999307469591362609249⟩,
  ⟨109, 76, 8, 49557337521901917381752095116168⟩,
  ⟨157, 28, 8, 23272583777922335097446305992266140955360460960⟩,
  ⟨157, 129, 8, 25807054013310163973753292444318228801401755655⟩,
  ⟨181, 19, 8, 982690876399121033385451629438339533814740245161517579⟩,
  ⟨181, 162, 8, 1550501241044121270893324381071000015156426768841185346⟩,
  ⟨193, 81, 8, 258520363209403925579712897537798769562432418891513856199⟩,
  ⟨193, 112, 8, 1681734267813186770218520544460664325822488282206545907790⟩,
  ⟨229, 107, 7, 94998317211938514321145607129288124593730455781702266288251519158709⟩]

def l27_21 : List (Nat × Nat) := []

theorem a27_21 : (g27_21).all (G33.approved 27 21 11) = true := by decide +kernel

theorem s27_21_0 : G33.spanB (G33.checked g27_21 l27_21) 0 128 = true := by decide +kernel

theorem s27_21_128 : G33.spanB (G33.checked g27_21 l27_21) 128 128 = true := by decide +kernel

theorem s27_21_256 : G33.spanB (G33.checked g27_21 l27_21) 256 128 = true := by decide +kernel

theorem s27_21_384 : G33.spanB (G33.checked g27_21 l27_21) 384 128 = true := by decide +kernel

theorem s27_21_512 : G33.spanB (G33.checked g27_21 l27_21) 512 128 = true := by decide +kernel

theorem s27_21_640 : G33.spanB (G33.checked g27_21 l27_21) 640 128 = true := by decide +kernel

theorem s27_21_768 : G33.spanB (G33.checked g27_21 l27_21) 768 128 = true := by decide +kernel

theorem s27_21_896 : G33.spanB (G33.checked g27_21 l27_21) 896 128 = true := by decide +kernel

theorem s27_21_1024 : G33.spanB (G33.checked g27_21 l27_21) 1024 128 = true := by decide +kernel

theorem s27_21_1152 : G33.spanB (G33.checked g27_21 l27_21) 1152 128 = true := by decide +kernel

theorem s27_21_1280 : G33.spanB (G33.checked g27_21 l27_21) 1280 128 = true := by decide +kernel

theorem s27_21_1408 : G33.spanB (G33.checked g27_21 l27_21) 1408 128 = true := by decide +kernel

theorem s27_21_1536 : G33.spanB (G33.checked g27_21 l27_21) 1536 128 = true := by decide +kernel

theorem e27_21 : ∀ j, j < 1664 → G33.checked g27_21 l27_21 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s27_21_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s27_21_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s27_21_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s27_21_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s27_21_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s27_21_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s27_21_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s27_21_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s27_21_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s27_21_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s27_21_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s27_21_1408 (by omega) (by omega)
  exact G33.readSpan s27_21_1536 (by omega) (by omega)

theorem shut27_21 : G33.Shut 11 (27, 21) :=
  G33.finish (G33.packCert g27_21 a27_21 e27_21) (by
    intro t ht
    simp [l27_21] at ht)

def g27_22 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 18260110379⟩,
  ⟨37, 31, 10, 40863007037⟩,
  ⟨61, 11, 9, 156662828856512512⟩,
  ⟨61, 50, 9, 1935033886583836892⟩,
  ⟨73, 27, 9, 4836514934569817429824⟩,
  ⟨73, 46, 9, 60571629494693054529⟩,
  ⟨97, 22, 9, 124032571703676795661244776500⟩,
  ⟨97, 75, 9, 99170617689733078878650162567⟩,
  ⟨109, 33, 8, 348736702265949089667020365324992⟩,
  ⟨109, 76, 8, 83072026981828461281936474768931⟩,
  ⟨157, 28, 8, 27230030319517976393334176325392836987331832840⟩,
  ⟨157, 129, 8, 20895802516615146698940338125480190613437690565⟩,
  ⟨181, 19, 8, 1563266729340935691395186893626964416383093639095621152⟩,
  ⟨181, 162, 8, 2682449610048085728150312426207310911075775347956416661⟩,
  ⟨193, 81, 8, 10715739478188679752343020229997419001481653413224565851145⟩,
  ⟨193, 112, 8, 5052331525824761502431710072222470276184719866200903129172⟩,
  ⟨229, 107, 7, 67537351071873675108216951579440985108189736619268668200671389207200⟩,
  ⟨229, 122, 7, 100783864943102446250606041955292497300151646119051387627672136068670⟩,
  ⟨241, 64, 7, 1410338974384134469898623572087476876193124361137378782501378274641907192⟩,
  ⟨241, 177, 7, 253518282061025591348180172887068414985241056854985501699524733134769170⟩,
  ⟨277, 60, 7, 628056518422334133818648775520475472796785398746219456202353936037796241003446377⟩]

def l27_22 : List (Nat × Nat) := []

theorem a27_22 : (g27_22).all (G33.approved 27 22 11) = true := by decide +kernel

theorem s27_22_0 : G33.spanB (G33.checked g27_22 l27_22) 0 128 = true := by decide +kernel

theorem s27_22_128 : G33.spanB (G33.checked g27_22 l27_22) 128 128 = true := by decide +kernel

theorem s27_22_256 : G33.spanB (G33.checked g27_22 l27_22) 256 128 = true := by decide +kernel

theorem s27_22_384 : G33.spanB (G33.checked g27_22 l27_22) 384 128 = true := by decide +kernel

theorem s27_22_512 : G33.spanB (G33.checked g27_22 l27_22) 512 128 = true := by decide +kernel

theorem s27_22_640 : G33.spanB (G33.checked g27_22 l27_22) 640 128 = true := by decide +kernel

theorem s27_22_768 : G33.spanB (G33.checked g27_22 l27_22) 768 128 = true := by decide +kernel

theorem s27_22_896 : G33.spanB (G33.checked g27_22 l27_22) 896 128 = true := by decide +kernel

theorem s27_22_1024 : G33.spanB (G33.checked g27_22 l27_22) 1024 128 = true := by decide +kernel

theorem s27_22_1152 : G33.spanB (G33.checked g27_22 l27_22) 1152 128 = true := by decide +kernel

theorem s27_22_1280 : G33.spanB (G33.checked g27_22 l27_22) 1280 128 = true := by decide +kernel

theorem s27_22_1408 : G33.spanB (G33.checked g27_22 l27_22) 1408 128 = true := by decide +kernel

theorem s27_22_1536 : G33.spanB (G33.checked g27_22 l27_22) 1536 128 = true := by decide +kernel

theorem e27_22 : ∀ j, j < 1664 → G33.checked g27_22 l27_22 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s27_22_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s27_22_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s27_22_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s27_22_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s27_22_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s27_22_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s27_22_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s27_22_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s27_22_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s27_22_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s27_22_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s27_22_1408 (by omega) (by omega)
  exact G33.readSpan s27_22_1536 (by omega) (by omega)

theorem shut27_22 : G33.Shut 11 (27, 22) :=
  G33.finish (G33.packCert g27_22 a27_22 e27_22) (by
    intro t ht
    simp [l27_22] at ht)

def g27_23 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 36777329870⟩,
  ⟨37, 31, 10, 71613566275⟩,
  ⟨61, 11, 9, 563468302961936⟩,
  ⟨61, 50, 9, 1662539082713792282⟩,
  ⟨73, 27, 9, 5522498513125297529319⟩,
  ⟨73, 46, 9, 2068636702444840593927⟩,
  ⟨97, 22, 9, 90759506429972815969912382660⟩,
  ⟨97, 75, 9, 22903857121004596615316605584⟩,
  ⟨109, 33, 8, 412522483768480279127951012797665⟩,
  ⟨109, 76, 8, 63125421453005259892399314375718⟩,
  ⟨157, 28, 8, 23204014623795759141099959413844691119387971728⟩,
  ⟨157, 129, 8, 12178625989780362815100609275566819750548549664⟩,
  ⟨181, 19, 8, 59956689066190398027682362798980437434721620227785024⟩,
  ⟨181, 162, 8, 60808129254669842343521512656496508911682882443510627⟩,
  ⟨193, 81, 8, 934783089796685111699066986098068663117160417669419140168⟩,
  ⟨193, 112, 8, 705905946316164083428787575371781402005755797163927945737⟩,
  ⟨229, 107, 7, 62347654216266629043363756076642908819792553792071677658599644333578⟩,
  ⟨229, 122, 7, 497157127820414616854137028833673992280080929174101825646648214193382⟩]

def l27_23 : List (Nat × Nat) := []

theorem a27_23 : (g27_23).all (G33.approved 27 23 11) = true := by decide +kernel

theorem s27_23_0 : G33.spanB (G33.checked g27_23 l27_23) 0 128 = true := by decide +kernel

theorem s27_23_128 : G33.spanB (G33.checked g27_23 l27_23) 128 128 = true := by decide +kernel

theorem s27_23_256 : G33.spanB (G33.checked g27_23 l27_23) 256 128 = true := by decide +kernel

theorem s27_23_384 : G33.spanB (G33.checked g27_23 l27_23) 384 128 = true := by decide +kernel

theorem s27_23_512 : G33.spanB (G33.checked g27_23 l27_23) 512 128 = true := by decide +kernel

theorem s27_23_640 : G33.spanB (G33.checked g27_23 l27_23) 640 128 = true := by decide +kernel

theorem s27_23_768 : G33.spanB (G33.checked g27_23 l27_23) 768 128 = true := by decide +kernel

theorem s27_23_896 : G33.spanB (G33.checked g27_23 l27_23) 896 128 = true := by decide +kernel

theorem s27_23_1024 : G33.spanB (G33.checked g27_23 l27_23) 1024 128 = true := by decide +kernel

theorem s27_23_1152 : G33.spanB (G33.checked g27_23 l27_23) 1152 128 = true := by decide +kernel

theorem s27_23_1280 : G33.spanB (G33.checked g27_23 l27_23) 1280 128 = true := by decide +kernel

theorem s27_23_1408 : G33.spanB (G33.checked g27_23 l27_23) 1408 128 = true := by decide +kernel

theorem s27_23_1536 : G33.spanB (G33.checked g27_23 l27_23) 1536 128 = true := by decide +kernel

theorem e27_23 : ∀ j, j < 1664 → G33.checked g27_23 l27_23 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s27_23_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s27_23_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s27_23_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s27_23_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s27_23_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s27_23_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s27_23_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s27_23_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s27_23_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s27_23_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s27_23_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s27_23_1408 (by omega) (by omega)
  exact G33.readSpan s27_23_1536 (by omega) (by omega)

theorem shut27_23 : G33.Shut 11 (27, 23) :=
  G33.finish (G33.packCert g27_23 a27_23 e27_23) (by
    intro t ht
    simp [l27_23] at ht)

end QEG

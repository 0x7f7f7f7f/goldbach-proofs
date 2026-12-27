import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 22+9i, 22+10i, 22+11i, 22+12i, 22+13i, 22+14i, 22+15i, 22+16i, 22+17i, 22+18i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g22_9 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 112495597832⟩,
  ⟨37, 31, 10, 29356015634⟩,
  ⟨61, 11, 9, 1195726597358092429⟩,
  ⟨61, 50, 9, 1373745221078200328⟩,
  ⟨73, 27, 9, 1337727298461317206153⟩,
  ⟨73, 46, 9, 4727213260444483524768⟩,
  ⟨97, 22, 9, 124032571703676795661244776500⟩,
  ⟨97, 75, 9, 50373750854901302928747594337⟩,
  ⟨109, 33, 8, 155099816367266060234367385600265⟩,
  ⟨109, 76, 8, 20653804141633892945455143798940⟩,
  ⟨157, 28, 8, 99296886301335325892503439994171339904884376228⟩,
  ⟨157, 129, 8, 104708401716193878040304185780138787284675205866⟩,
  ⟨181, 19, 8, 1689739288775007466487891138980118830098459078352210372⟩,
  ⟨181, 162, 8, 596807117014708474637159070276292373413537809942409816⟩,
  ⟨193, 81, 8, 5824336104806011077167694830659638461667687970996304765442⟩,
  ⟨193, 112, 8, 2699695442804913343851611058115267564247223513164231115400⟩]

def l22_9 : List (Nat × Nat) := []

theorem a22_9 : (g22_9).all (G33.approved 22 9 11) = true := by decide +kernel

theorem s22_9_0 : G33.spanB (G33.checked g22_9 l22_9) 0 128 = true := by decide +kernel

theorem s22_9_128 : G33.spanB (G33.checked g22_9 l22_9) 128 128 = true := by decide +kernel

theorem s22_9_256 : G33.spanB (G33.checked g22_9 l22_9) 256 128 = true := by decide +kernel

theorem s22_9_384 : G33.spanB (G33.checked g22_9 l22_9) 384 128 = true := by decide +kernel

theorem s22_9_512 : G33.spanB (G33.checked g22_9 l22_9) 512 128 = true := by decide +kernel

theorem s22_9_640 : G33.spanB (G33.checked g22_9 l22_9) 640 128 = true := by decide +kernel

theorem s22_9_768 : G33.spanB (G33.checked g22_9 l22_9) 768 128 = true := by decide +kernel

theorem s22_9_896 : G33.spanB (G33.checked g22_9 l22_9) 896 128 = true := by decide +kernel

theorem s22_9_1024 : G33.spanB (G33.checked g22_9 l22_9) 1024 128 = true := by decide +kernel

theorem s22_9_1152 : G33.spanB (G33.checked g22_9 l22_9) 1152 128 = true := by decide +kernel

theorem s22_9_1280 : G33.spanB (G33.checked g22_9 l22_9) 1280 128 = true := by decide +kernel

theorem s22_9_1408 : G33.spanB (G33.checked g22_9 l22_9) 1408 128 = true := by decide +kernel

theorem s22_9_1536 : G33.spanB (G33.checked g22_9 l22_9) 1536 128 = true := by decide +kernel

theorem e22_9 : ∀ j, j < 1664 → G33.checked g22_9 l22_9 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s22_9_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s22_9_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s22_9_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s22_9_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s22_9_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s22_9_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s22_9_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s22_9_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s22_9_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s22_9_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s22_9_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s22_9_1408 (by omega) (by omega)
  exact G33.readSpan s22_9_1536 (by omega) (by omega)

theorem shut22_9 : G33.Shut 11 (22, 9) :=
  G33.finish (G33.packCert g22_9 a22_9 e22_9) (by
    intro t ht
    simp [l22_9] at ht)

def g22_10 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 6189514833⟩,
  ⟨37, 31, 10, 104258352273⟩,
  ⟨61, 11, 9, 594483983952249920⟩,
  ⟨61, 50, 9, 288618383766719267⟩,
  ⟨73, 27, 9, 6041388139249378920331⟩,
  ⟨73, 46, 9, 2405575522276334126092⟩,
  ⟨97, 22, 9, 90759506429972815969912382660⟩,
  ⟨97, 75, 9, 52634241268127122303295240880⟩,
  ⟨109, 33, 8, 387911963258610264923788470651458⟩,
  ⟨109, 76, 8, 548204495640257580901981669031973⟩,
  ⟨157, 28, 8, 166534147867778590734620356844345576682043343648⟩,
  ⟨157, 129, 8, 51382327640960987214045143356923483062908758537⟩,
  ⟨181, 19, 8, 2683270617914571770011691911698453784635576326133189265⟩,
  ⟨181, 162, 8, 1060393631665594704672819399387761605031019610571387528⟩,
  ⟨193, 81, 8, 3630875021863926529079486768605214669053063742394415876171⟩,
  ⟨193, 112, 8, 9430978449688017110234309945086572005476715328904700670546⟩]

def l22_10 : List (Nat × Nat) := []

theorem a22_10 : (g22_10).all (G33.approved 22 10 11) = true := by decide +kernel

theorem s22_10_0 : G33.spanB (G33.checked g22_10 l22_10) 0 128 = true := by decide +kernel

theorem s22_10_128 : G33.spanB (G33.checked g22_10 l22_10) 128 128 = true := by decide +kernel

theorem s22_10_256 : G33.spanB (G33.checked g22_10 l22_10) 256 128 = true := by decide +kernel

theorem s22_10_384 : G33.spanB (G33.checked g22_10 l22_10) 384 128 = true := by decide +kernel

theorem s22_10_512 : G33.spanB (G33.checked g22_10 l22_10) 512 128 = true := by decide +kernel

theorem s22_10_640 : G33.spanB (G33.checked g22_10 l22_10) 640 128 = true := by decide +kernel

theorem s22_10_768 : G33.spanB (G33.checked g22_10 l22_10) 768 128 = true := by decide +kernel

theorem s22_10_896 : G33.spanB (G33.checked g22_10 l22_10) 896 128 = true := by decide +kernel

theorem s22_10_1024 : G33.spanB (G33.checked g22_10 l22_10) 1024 128 = true := by decide +kernel

theorem s22_10_1152 : G33.spanB (G33.checked g22_10 l22_10) 1152 128 = true := by decide +kernel

theorem s22_10_1280 : G33.spanB (G33.checked g22_10 l22_10) 1280 128 = true := by decide +kernel

theorem s22_10_1408 : G33.spanB (G33.checked g22_10 l22_10) 1408 128 = true := by decide +kernel

theorem s22_10_1536 : G33.spanB (G33.checked g22_10 l22_10) 1536 128 = true := by decide +kernel

theorem e22_10 : ∀ j, j < 1664 → G33.checked g22_10 l22_10 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s22_10_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s22_10_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s22_10_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s22_10_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s22_10_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s22_10_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s22_10_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s22_10_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s22_10_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s22_10_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s22_10_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s22_10_1408 (by omega) (by omega)
  exact G33.readSpan s22_10_1536 (by omega) (by omega)

theorem shut22_10 : G33.Shut 11 (22, 10) :=
  G33.finish (G33.packCert g22_10 a22_10 e22_10) (by
    intro t ht
    simp [l22_10] at ht)

def g22_11 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 19891106433⟩,
  ⟨37, 31, 10, 71555327024⟩,
  ⟨61, 11, 9, 1790210581310342348⟩,
  ⟨61, 50, 9, 955159924716972899⟩,
  ⟨73, 27, 9, 1256724517122068481097⟩,
  ⟨73, 46, 9, 60571629494693054529⟩,
  ⟨97, 22, 9, 13661774442040416696836605057⟩,
  ⟨97, 75, 9, 54481471383953123584844139558⟩,
  ⟨109, 33, 8, 40565666727246365061482986508436⟩,
  ⟨109, 76, 8, 332293011063157393407025756703258⟩,
  ⟨157, 28, 8, 62085677646881079212706577339780810323523809799⟩,
  ⟨157, 129, 8, 171405937571804520844006007399288474281696502339⟩,
  ⟨181, 19, 8, 149713120750778638662306166306292272724945635540734338⟩,
  ⟨181, 162, 8, 604430800202401544610578411248333578307009499301112351⟩,
  ⟨193, 81, 8, 9746779490142104295258355084694100984089053304021805834266⟩,
  ⟨193, 112, 8, 3230704570291488601768335761619211888451203048303881093964⟩,
  ⟨229, 107, 7, 330285676404087387182155880443797679104546522121844685260713320120595⟩,
  ⟨229, 122, 7, 503882629238683695230965448801986297583385547758172032411544182333448⟩]

def l22_11 : List (Nat × Nat) := []

theorem a22_11 : (g22_11).all (G33.approved 22 11 11) = true := by decide +kernel

theorem s22_11_0 : G33.spanB (G33.checked g22_11 l22_11) 0 128 = true := by decide +kernel

theorem s22_11_128 : G33.spanB (G33.checked g22_11 l22_11) 128 128 = true := by decide +kernel

theorem s22_11_256 : G33.spanB (G33.checked g22_11 l22_11) 256 128 = true := by decide +kernel

theorem s22_11_384 : G33.spanB (G33.checked g22_11 l22_11) 384 128 = true := by decide +kernel

theorem s22_11_512 : G33.spanB (G33.checked g22_11 l22_11) 512 128 = true := by decide +kernel

theorem s22_11_640 : G33.spanB (G33.checked g22_11 l22_11) 640 128 = true := by decide +kernel

theorem s22_11_768 : G33.spanB (G33.checked g22_11 l22_11) 768 128 = true := by decide +kernel

theorem s22_11_896 : G33.spanB (G33.checked g22_11 l22_11) 896 128 = true := by decide +kernel

theorem s22_11_1024 : G33.spanB (G33.checked g22_11 l22_11) 1024 128 = true := by decide +kernel

theorem s22_11_1152 : G33.spanB (G33.checked g22_11 l22_11) 1152 128 = true := by decide +kernel

theorem s22_11_1280 : G33.spanB (G33.checked g22_11 l22_11) 1280 128 = true := by decide +kernel

theorem s22_11_1408 : G33.spanB (G33.checked g22_11 l22_11) 1408 128 = true := by decide +kernel

theorem s22_11_1536 : G33.spanB (G33.checked g22_11 l22_11) 1536 128 = true := by decide +kernel

theorem e22_11 : ∀ j, j < 1664 → G33.checked g22_11 l22_11 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s22_11_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s22_11_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s22_11_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s22_11_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s22_11_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s22_11_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s22_11_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s22_11_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s22_11_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s22_11_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s22_11_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s22_11_1408 (by omega) (by omega)
  exact G33.readSpan s22_11_1536 (by omega) (by omega)

theorem shut22_11 : G33.Shut 11 (22, 11) :=
  G33.finish (G33.packCert g22_11 a22_11 e22_11) (by
    intro t ht
    simp [l22_11] at ht)

def g22_12 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 123621212740⟩,
  ⟨37, 31, 10, 96276644108⟩,
  ⟨61, 11, 9, 1063567616133453526⟩,
  ⟨61, 50, 9, 950596522229808⟩,
  ⟨73, 27, 9, 2827013329070809191136⟩,
  ⟨73, 46, 9, 2068636702444840593927⟩,
  ⟨97, 22, 9, 108479940831253760641556534928⟩,
  ⟨97, 75, 9, 43511998684271588259557345938⟩,
  ⟨109, 33, 8, 164993530962488505303767445948224⟩,
  ⟨109, 76, 8, 1592051782192587488153697042544⟩,
  ⟨157, 28, 8, 11646630217080461157990919617943658361929604244⟩,
  ⟨157, 129, 8, 150588593749234706698728043656433775603576029591⟩,
  ⟨181, 19, 8, 1704918087480684512088231073406245839062543577289737472⟩,
  ⟨181, 162, 8, 2511322563139503457401283041431687444063460456475291757⟩,
  ⟨193, 81, 8, 3940070286545516874588271057858201045778519806259726059573⟩,
  ⟨193, 112, 8, 1582014490120227497338225325732374581429654938680126149496⟩,
  ⟨229, 107, 7, 487610990848484050473335851950144569248103542940328443340213543983163⟩,
  ⟨229, 122, 7, 377860556662503836493177706857140453845019171646274428684230176407584⟩]

def l22_12 : List (Nat × Nat) := []

theorem a22_12 : (g22_12).all (G33.approved 22 12 11) = true := by decide +kernel

theorem s22_12_0 : G33.spanB (G33.checked g22_12 l22_12) 0 128 = true := by decide +kernel

theorem s22_12_128 : G33.spanB (G33.checked g22_12 l22_12) 128 128 = true := by decide +kernel

theorem s22_12_256 : G33.spanB (G33.checked g22_12 l22_12) 256 128 = true := by decide +kernel

theorem s22_12_384 : G33.spanB (G33.checked g22_12 l22_12) 384 128 = true := by decide +kernel

theorem s22_12_512 : G33.spanB (G33.checked g22_12 l22_12) 512 128 = true := by decide +kernel

theorem s22_12_640 : G33.spanB (G33.checked g22_12 l22_12) 640 128 = true := by decide +kernel

theorem s22_12_768 : G33.spanB (G33.checked g22_12 l22_12) 768 128 = true := by decide +kernel

theorem s22_12_896 : G33.spanB (G33.checked g22_12 l22_12) 896 128 = true := by decide +kernel

theorem s22_12_1024 : G33.spanB (G33.checked g22_12 l22_12) 1024 128 = true := by decide +kernel

theorem s22_12_1152 : G33.spanB (G33.checked g22_12 l22_12) 1152 128 = true := by decide +kernel

theorem s22_12_1280 : G33.spanB (G33.checked g22_12 l22_12) 1280 128 = true := by decide +kernel

theorem s22_12_1408 : G33.spanB (G33.checked g22_12 l22_12) 1408 128 = true := by decide +kernel

theorem s22_12_1536 : G33.spanB (G33.checked g22_12 l22_12) 1536 128 = true := by decide +kernel

theorem e22_12 : ∀ j, j < 1664 → G33.checked g22_12 l22_12 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s22_12_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s22_12_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s22_12_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s22_12_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s22_12_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s22_12_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s22_12_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s22_12_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s22_12_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s22_12_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s22_12_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s22_12_1408 (by omega) (by omega)
  exact G33.readSpan s22_12_1536 (by omega) (by omega)

theorem shut22_12 : G33.Shut 11 (22, 12) :=
  G33.finish (G33.packCert g22_12 a22_12 e22_12) (by
    intro t ht
    simp [l22_12] at ht)

def g22_13 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 90415661193⟩,
  ⟨37, 31, 10, 20804803056⟩,
  ⟨61, 11, 9, 1603271122103063098⟩,
  ⟨61, 50, 9, 882714377284879939⟩,
  ⟨73, 27, 9, 5405527654548002844419⟩,
  ⟨73, 46, 9, 215192750293779493250⟩,
  ⟨97, 22, 9, 41554334370764415599890547904⟩,
  ⟨97, 75, 9, 1407690537185491805625159889⟩,
  ⟨109, 33, 8, 1836796260603988185217880916624⟩,
  ⟨109, 76, 8, 630657412181985197278546755240300⟩,
  ⟨157, 28, 8, 74261572717700865581061119375073322030776751168⟩,
  ⟨157, 129, 8, 94582535533885958144116809533468999156961253407⟩,
  ⟨181, 19, 8, 768522976431734922755032553984910986803782823046106656⟩,
  ⟨181, 162, 8, 1264381440180550711638915245860957497648655743233382992⟩,
  ⟨193, 81, 8, 1576172103420878848821837724725813251081237255117873371136⟩,
  ⟨193, 112, 8, 11389621291224863913093583352823996747248811578244497214528⟩,
  ⟨229, 107, 7, 7372787630547178313752339078515036875683567534526781092832270134836⟩,
  ⟨229, 122, 7, 1283589971412933163837739706056981799276150361632803215430485942478⟩,
  ⟨241, 64, 7, 1701985651350130368770982682792501417400465769278144582262508113753303060⟩,
  ⟨241, 177, 7, 749883680445775840347735657816151820027245107512811839893213339657333537⟩]

def l22_13 : List (Nat × Nat) := []

theorem a22_13 : (g22_13).all (G33.approved 22 13 11) = true := by decide +kernel

theorem s22_13_0 : G33.spanB (G33.checked g22_13 l22_13) 0 128 = true := by decide +kernel

theorem s22_13_128 : G33.spanB (G33.checked g22_13 l22_13) 128 128 = true := by decide +kernel

theorem s22_13_256 : G33.spanB (G33.checked g22_13 l22_13) 256 128 = true := by decide +kernel

theorem s22_13_384 : G33.spanB (G33.checked g22_13 l22_13) 384 128 = true := by decide +kernel

theorem s22_13_512 : G33.spanB (G33.checked g22_13 l22_13) 512 128 = true := by decide +kernel

theorem s22_13_640 : G33.spanB (G33.checked g22_13 l22_13) 640 128 = true := by decide +kernel

theorem s22_13_768 : G33.spanB (G33.checked g22_13 l22_13) 768 128 = true := by decide +kernel

theorem s22_13_896 : G33.spanB (G33.checked g22_13 l22_13) 896 128 = true := by decide +kernel

theorem s22_13_1024 : G33.spanB (G33.checked g22_13 l22_13) 1024 128 = true := by decide +kernel

theorem s22_13_1152 : G33.spanB (G33.checked g22_13 l22_13) 1152 128 = true := by decide +kernel

theorem s22_13_1280 : G33.spanB (G33.checked g22_13 l22_13) 1280 128 = true := by decide +kernel

theorem s22_13_1408 : G33.spanB (G33.checked g22_13 l22_13) 1408 128 = true := by decide +kernel

theorem s22_13_1536 : G33.spanB (G33.checked g22_13 l22_13) 1536 128 = true := by decide +kernel

theorem e22_13 : ∀ j, j < 1664 → G33.checked g22_13 l22_13 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s22_13_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s22_13_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s22_13_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s22_13_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s22_13_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s22_13_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s22_13_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s22_13_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s22_13_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s22_13_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s22_13_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s22_13_1408 (by omega) (by omega)
  exact G33.readSpan s22_13_1536 (by omega) (by omega)

theorem shut22_13 : G33.Shut 11 (22, 13) :=
  G33.finish (G33.packCert g22_13 a22_13 e22_13) (by
    intro t ht
    simp [l22_13] at ht)

def g22_14 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 77319957208⟩,
  ⟨37, 31, 10, 86711124⟩,
  ⟨61, 11, 9, 604617091728933952⟩,
  ⟨61, 50, 9, 38299293966401668⟩,
  ⟨73, 27, 9, 6826606703815942367232⟩,
  ⟨73, 46, 9, 7638467513223500274515⟩,
  ⟨97, 22, 9, 80653543111842362554224910376⟩,
  ⟨97, 75, 9, 11663419868496300269275219434⟩,
  ⟨109, 33, 8, 174959542040213265832536644378660⟩,
  ⟨109, 76, 8, 406561044132988341075257007825429⟩,
  ⟨157, 28, 8, 148837118838990163529424955224296534006054258690⟩,
  ⟨157, 129, 8, 23305237660184675610889387409380218455604723749⟩,
  ⟨181, 19, 8, 178984607986240860841433400562558272608413539779468069⟩,
  ⟨181, 162, 8, 4499086151711960991283161666622328419803562803200⟩,
  ⟨193, 81, 8, 8294680119785103068956489649290137098925028446906723801350⟩,
  ⟨193, 112, 8, 3171029599364211455925636287838190543881065865899712512250⟩]

def l22_14 : List (Nat × Nat) := []

theorem a22_14 : (g22_14).all (G33.approved 22 14 11) = true := by decide +kernel

theorem s22_14_0 : G33.spanB (G33.checked g22_14 l22_14) 0 128 = true := by decide +kernel

theorem s22_14_128 : G33.spanB (G33.checked g22_14 l22_14) 128 128 = true := by decide +kernel

theorem s22_14_256 : G33.spanB (G33.checked g22_14 l22_14) 256 128 = true := by decide +kernel

theorem s22_14_384 : G33.spanB (G33.checked g22_14 l22_14) 384 128 = true := by decide +kernel

theorem s22_14_512 : G33.spanB (G33.checked g22_14 l22_14) 512 128 = true := by decide +kernel

theorem s22_14_640 : G33.spanB (G33.checked g22_14 l22_14) 640 128 = true := by decide +kernel

theorem s22_14_768 : G33.spanB (G33.checked g22_14 l22_14) 768 128 = true := by decide +kernel

theorem s22_14_896 : G33.spanB (G33.checked g22_14 l22_14) 896 128 = true := by decide +kernel

theorem s22_14_1024 : G33.spanB (G33.checked g22_14 l22_14) 1024 128 = true := by decide +kernel

theorem s22_14_1152 : G33.spanB (G33.checked g22_14 l22_14) 1152 128 = true := by decide +kernel

theorem s22_14_1280 : G33.spanB (G33.checked g22_14 l22_14) 1280 128 = true := by decide +kernel

theorem s22_14_1408 : G33.spanB (G33.checked g22_14 l22_14) 1408 128 = true := by decide +kernel

theorem s22_14_1536 : G33.spanB (G33.checked g22_14 l22_14) 1536 128 = true := by decide +kernel

theorem e22_14 : ∀ j, j < 1664 → G33.checked g22_14 l22_14 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s22_14_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s22_14_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s22_14_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s22_14_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s22_14_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s22_14_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s22_14_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s22_14_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s22_14_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s22_14_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s22_14_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s22_14_1408 (by omega) (by omega)
  exact G33.readSpan s22_14_1536 (by omega) (by omega)

theorem shut22_14 : G33.Shut 11 (22, 14) :=
  G33.finish (G33.packCert g22_14 a22_14 e22_14) (by
    intro t ht
    simp [l22_14] at ht)

def g22_15 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 9848526983⟩,
  ⟨37, 31, 10, 40863007037⟩,
  ⟨61, 11, 9, 775161744931950820⟩,
  ⟨61, 50, 9, 921013671251281606⟩,
  ⟨73, 27, 9, 1296701423000696435908⟩,
  ⟨73, 46, 9, 3793690925656793210940⟩,
  ⟨97, 22, 9, 52167569383636682353371124818⟩,
  ⟨97, 75, 9, 3880077524239547239233259908⟩,
  ⟨109, 33, 8, 324803369488570788625938003758084⟩,
  ⟨109, 76, 8, 179145523669573597535401557533704⟩,
  ⟨157, 28, 8, 117080722651824928168735947856846338473521750077⟩,
  ⟨157, 129, 8, 124661799055870817995557045583525344538945436306⟩,
  ⟨181, 19, 8, 354837681673794951600918664946613326939187006104156488⟩,
  ⟨181, 162, 8, 1006460603080448808958751861107683001144582321903575819⟩,
  ⟨193, 81, 8, 7312752382738812707783086532245837719235098453054689671328⟩,
  ⟨193, 112, 8, 6880306351445335633489567732097115571545829696893231436819⟩,
  ⟨229, 107, 7, 321419607824405681685022321680778242947504148496329545114603555853608⟩]

def l22_15 : List (Nat × Nat) := []

theorem a22_15 : (g22_15).all (G33.approved 22 15 11) = true := by decide +kernel

theorem s22_15_0 : G33.spanB (G33.checked g22_15 l22_15) 0 128 = true := by decide +kernel

theorem s22_15_128 : G33.spanB (G33.checked g22_15 l22_15) 128 128 = true := by decide +kernel

theorem s22_15_256 : G33.spanB (G33.checked g22_15 l22_15) 256 128 = true := by decide +kernel

theorem s22_15_384 : G33.spanB (G33.checked g22_15 l22_15) 384 128 = true := by decide +kernel

theorem s22_15_512 : G33.spanB (G33.checked g22_15 l22_15) 512 128 = true := by decide +kernel

theorem s22_15_640 : G33.spanB (G33.checked g22_15 l22_15) 640 128 = true := by decide +kernel

theorem s22_15_768 : G33.spanB (G33.checked g22_15 l22_15) 768 128 = true := by decide +kernel

theorem s22_15_896 : G33.spanB (G33.checked g22_15 l22_15) 896 128 = true := by decide +kernel

theorem s22_15_1024 : G33.spanB (G33.checked g22_15 l22_15) 1024 128 = true := by decide +kernel

theorem s22_15_1152 : G33.spanB (G33.checked g22_15 l22_15) 1152 128 = true := by decide +kernel

theorem s22_15_1280 : G33.spanB (G33.checked g22_15 l22_15) 1280 128 = true := by decide +kernel

theorem s22_15_1408 : G33.spanB (G33.checked g22_15 l22_15) 1408 128 = true := by decide +kernel

theorem s22_15_1536 : G33.spanB (G33.checked g22_15 l22_15) 1536 128 = true := by decide +kernel

theorem e22_15 : ∀ j, j < 1664 → G33.checked g22_15 l22_15 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s22_15_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s22_15_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s22_15_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s22_15_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s22_15_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s22_15_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s22_15_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s22_15_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s22_15_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s22_15_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s22_15_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s22_15_1408 (by omega) (by omega)
  exact G33.readSpan s22_15_1536 (by omega) (by omega)

theorem shut22_15 : G33.Shut 11 (22, 15) :=
  G33.finish (G33.packCert g22_15 a22_15 e22_15) (by
    intro t ht
    simp [l22_15] at ht)

def g22_16 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 13043770690⟩,
  ⟨37, 31, 10, 71613566275⟩,
  ⟨61, 11, 9, 480923568349519750⟩,
  ⟨61, 50, 9, 1935033886583836892⟩,
  ⟨73, 27, 9, 11309735114307971424⟩,
  ⟨73, 46, 9, 4814652127975501103220⟩,
  ⟨97, 22, 9, 41671175102827201287595016456⟩,
  ⟨97, 75, 9, 24784922938697845911251543170⟩,
  ⟨109, 33, 8, 53727217064463888612655575110916⟩,
  ⟨109, 76, 8, 170845938579744570213554092513964⟩,
  ⟨157, 28, 8, 102552868538451587513692841731604528369482335267⟩,
  ⟨157, 129, 8, 40026373914453883264181223530767422951972779905⟩,
  ⟨181, 19, 8, 892312705749142591806833340563600405193515026905043969⟩,
  ⟨181, 162, 8, 98132911268077969671666835421135156374143831973118466⟩,
  ⟨193, 81, 8, 883349053876602583646793227288405675150306135932491409969⟩,
  ⟨193, 112, 8, 1037627094374281382588857057801224379815805964908916969098⟩,
  ⟨229, 107, 7, 7459583637595488855558793386108152852975434018669442400042455439056⟩,
  ⟨229, 122, 7, 128535713971733737645857780730585145917659509189864086148292921311328⟩,
  ⟨241, 64, 7, 918080781245300209901453129069140442783556870688185390896922092023057274⟩]

def l22_16 : List (Nat × Nat) := []

theorem a22_16 : (g22_16).all (G33.approved 22 16 11) = true := by decide +kernel

theorem s22_16_0 : G33.spanB (G33.checked g22_16 l22_16) 0 128 = true := by decide +kernel

theorem s22_16_128 : G33.spanB (G33.checked g22_16 l22_16) 128 128 = true := by decide +kernel

theorem s22_16_256 : G33.spanB (G33.checked g22_16 l22_16) 256 128 = true := by decide +kernel

theorem s22_16_384 : G33.spanB (G33.checked g22_16 l22_16) 384 128 = true := by decide +kernel

theorem s22_16_512 : G33.spanB (G33.checked g22_16 l22_16) 512 128 = true := by decide +kernel

theorem s22_16_640 : G33.spanB (G33.checked g22_16 l22_16) 640 128 = true := by decide +kernel

theorem s22_16_768 : G33.spanB (G33.checked g22_16 l22_16) 768 128 = true := by decide +kernel

theorem s22_16_896 : G33.spanB (G33.checked g22_16 l22_16) 896 128 = true := by decide +kernel

theorem s22_16_1024 : G33.spanB (G33.checked g22_16 l22_16) 1024 128 = true := by decide +kernel

theorem s22_16_1152 : G33.spanB (G33.checked g22_16 l22_16) 1152 128 = true := by decide +kernel

theorem s22_16_1280 : G33.spanB (G33.checked g22_16 l22_16) 1280 128 = true := by decide +kernel

theorem s22_16_1408 : G33.spanB (G33.checked g22_16 l22_16) 1408 128 = true := by decide +kernel

theorem s22_16_1536 : G33.spanB (G33.checked g22_16 l22_16) 1536 128 = true := by decide +kernel

theorem e22_16 : ∀ j, j < 1664 → G33.checked g22_16 l22_16 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s22_16_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s22_16_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s22_16_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s22_16_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s22_16_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s22_16_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s22_16_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s22_16_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s22_16_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s22_16_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s22_16_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s22_16_1408 (by omega) (by omega)
  exact G33.readSpan s22_16_1536 (by omega) (by omega)

theorem shut22_16 : G33.Shut 11 (22, 16) :=
  G33.finish (G33.packCert g22_16 a22_16 e22_16) (by
    intro t ht
    simp [l22_16] at ht)

def g22_17 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 52078859674⟩,
  ⟨37, 31, 10, 64961474661⟩,
  ⟨61, 11, 9, 1492383756749522590⟩,
  ⟨61, 50, 9, 1662539082713792282⟩,
  ⟨73, 27, 9, 1411248103568632422181⟩,
  ⟨73, 46, 9, 657538356078578828051⟩,
  ⟨97, 22, 9, 32090653283933203044476453891⟩,
  ⟨97, 75, 9, 91803207086048836858889118804⟩,
  ⟨109, 33, 8, 11558696226195661618262321561913⟩,
  ⟨109, 76, 8, 297267572869758349733689570311794⟩,
  ⟨157, 28, 8, 6739851408741242331764316286319873353404395557⟩,
  ⟨157, 129, 8, 115609167266492756478052353559248697174685704330⟩,
  ⟨181, 19, 8, 1200744334068912174268369241493704485735438863477934480⟩,
  ⟨181, 162, 8, 24988756246849090777736397533163361998864852236485126⟩,
  ⟨193, 81, 8, 5957085549353350051637729943252402521389494722635526982416⟩,
  ⟨193, 112, 8, 6674145292680743567220549664748869080793366556001518840086⟩,
  ⟨229, 107, 7, 114655480093357356727714033339183368916396034310552043373305504761480⟩,
  ⟨229, 122, 7, 438218589104691494037500466884086533273391240267673712778909283587092⟩,
  ⟨241, 64, 7, 7550562432303332946154139202938520190911147804421007387603605532640624⟩]

def l22_17 : List (Nat × Nat) := []

theorem a22_17 : (g22_17).all (G33.approved 22 17 11) = true := by decide +kernel

theorem s22_17_0 : G33.spanB (G33.checked g22_17 l22_17) 0 128 = true := by decide +kernel

theorem s22_17_128 : G33.spanB (G33.checked g22_17 l22_17) 128 128 = true := by decide +kernel

theorem s22_17_256 : G33.spanB (G33.checked g22_17 l22_17) 256 128 = true := by decide +kernel

theorem s22_17_384 : G33.spanB (G33.checked g22_17 l22_17) 384 128 = true := by decide +kernel

theorem s22_17_512 : G33.spanB (G33.checked g22_17 l22_17) 512 128 = true := by decide +kernel

theorem s22_17_640 : G33.spanB (G33.checked g22_17 l22_17) 640 128 = true := by decide +kernel

theorem s22_17_768 : G33.spanB (G33.checked g22_17 l22_17) 768 128 = true := by decide +kernel

theorem s22_17_896 : G33.spanB (G33.checked g22_17 l22_17) 896 128 = true := by decide +kernel

theorem s22_17_1024 : G33.spanB (G33.checked g22_17 l22_17) 1024 128 = true := by decide +kernel

theorem s22_17_1152 : G33.spanB (G33.checked g22_17 l22_17) 1152 128 = true := by decide +kernel

theorem s22_17_1280 : G33.spanB (G33.checked g22_17 l22_17) 1280 128 = true := by decide +kernel

theorem s22_17_1408 : G33.spanB (G33.checked g22_17 l22_17) 1408 128 = true := by decide +kernel

theorem s22_17_1536 : G33.spanB (G33.checked g22_17 l22_17) 1536 128 = true := by decide +kernel

theorem e22_17 : ∀ j, j < 1664 → G33.checked g22_17 l22_17 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s22_17_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s22_17_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s22_17_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s22_17_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s22_17_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s22_17_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s22_17_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s22_17_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s22_17_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s22_17_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s22_17_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s22_17_1408 (by omega) (by omega)
  exact G33.readSpan s22_17_1536 (by omega) (by omega)

theorem shut22_17 : G33.Shut 11 (22, 17) :=
  G33.finish (G33.packCert g22_17 a22_17 e22_17) (by
    intro t ht
    simp [l22_17] at ht)

def g22_18 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 16743794376⟩,
  ⟨37, 31, 10, 46006609920⟩,
  ⟨61, 11, 9, 541141263267657367⟩,
  ⟨61, 50, 9, 38299706551699844⟩,
  ⟨73, 27, 9, 2658639180022775181469⟩,
  ⟨73, 46, 9, 87929357781159085078⟩,
  ⟨97, 22, 9, 19849721686398993864824550211⟩,
  ⟨97, 75, 9, 20440678486120149003908060548⟩,
  ⟨109, 33, 8, 144536968535114454138942629995073⟩,
  ⟨109, 76, 8, 238793683348706957236184988074759⟩,
  ⟨157, 28, 8, 45762680856417707029812792885754855800472642356⟩,
  ⟨157, 129, 8, 5780515678649011860430789085476189247039213840⟩,
  ⟨181, 19, 8, 230685371282242289093911900229268861721979977616991310⟩,
  ⟨181, 162, 8, 829983118426033496467124721666344907769751850217588705⟩,
  ⟨193, 81, 8, 654379147541578283835278772468322960160241981367716637753⟩,
  ⟨193, 112, 8, 1232180427019142599926752727194498273762498456306379444608⟩,
  ⟨229, 107, 7, 329286853792736927590046841991018614726536646744763900306962524962886⟩]

def l22_18 : List (Nat × Nat) := []

theorem a22_18 : (g22_18).all (G33.approved 22 18 11) = true := by decide +kernel

theorem s22_18_0 : G33.spanB (G33.checked g22_18 l22_18) 0 128 = true := by decide +kernel

theorem s22_18_128 : G33.spanB (G33.checked g22_18 l22_18) 128 128 = true := by decide +kernel

theorem s22_18_256 : G33.spanB (G33.checked g22_18 l22_18) 256 128 = true := by decide +kernel

theorem s22_18_384 : G33.spanB (G33.checked g22_18 l22_18) 384 128 = true := by decide +kernel

theorem s22_18_512 : G33.spanB (G33.checked g22_18 l22_18) 512 128 = true := by decide +kernel

theorem s22_18_640 : G33.spanB (G33.checked g22_18 l22_18) 640 128 = true := by decide +kernel

theorem s22_18_768 : G33.spanB (G33.checked g22_18 l22_18) 768 128 = true := by decide +kernel

theorem s22_18_896 : G33.spanB (G33.checked g22_18 l22_18) 896 128 = true := by decide +kernel

theorem s22_18_1024 : G33.spanB (G33.checked g22_18 l22_18) 1024 128 = true := by decide +kernel

theorem s22_18_1152 : G33.spanB (G33.checked g22_18 l22_18) 1152 128 = true := by decide +kernel

theorem s22_18_1280 : G33.spanB (G33.checked g22_18 l22_18) 1280 128 = true := by decide +kernel

theorem s22_18_1408 : G33.spanB (G33.checked g22_18 l22_18) 1408 128 = true := by decide +kernel

theorem s22_18_1536 : G33.spanB (G33.checked g22_18 l22_18) 1536 128 = true := by decide +kernel

theorem e22_18 : ∀ j, j < 1664 → G33.checked g22_18 l22_18 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s22_18_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s22_18_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s22_18_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s22_18_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s22_18_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s22_18_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s22_18_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s22_18_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s22_18_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s22_18_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s22_18_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s22_18_1408 (by omega) (by omega)
  exact G33.readSpan s22_18_1536 (by omega) (by omega)

theorem shut22_18 : G33.Shut 11 (22, 18) :=
  G33.finish (G33.packCert g22_18 a22_18 e22_18) (by
    intro t ht
    simp [l22_18] at ht)

end QEG

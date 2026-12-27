import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 28+8i, 28+9i, 28+10i, 28+11i, 28+12i, 28+13i, 28+14i, 28+15i, 28+16i, 28+17i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g28_8 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 112495597832⟩,
  ⟨37, 31, 10, 36777329870⟩,
  ⟨61, 11, 9, 12790083061022752⟩,
  ⟨61, 50, 9, 882714377284879939⟩,
  ⟨73, 27, 9, 38066720688013438224⟩,
  ⟨73, 46, 9, 1921965336199653982274⟩,
  ⟨97, 22, 9, 333780288764204729065763844⟩,
  ⟨97, 75, 9, 60780976050897307662650967095⟩,
  ⟨109, 33, 8, 93274004336369293244742506709192⟩,
  ⟨109, 76, 8, 164993530962488505303767445948224⟩,
  ⟨157, 28, 8, 4357890256886119813446073895616897110868813056⟩,
  ⟨157, 129, 8, 50378809963565630851629452921562456146900428145⟩,
  ⟨181, 19, 8, 2390081548926884939676421991822030962138771132126613985⟩,
  ⟨181, 162, 8, 384456957443903258405822388134468997973234874999180854⟩,
  ⟨193, 81, 8, 4977548757669761021236463873924611941748748582537432993540⟩,
  ⟨193, 112, 8, 787420065760734481059375863032784158131516323961670474056⟩,
  ⟨229, 107, 7, 1007491637152092479233686984895699265356038786862221683178321621029⟩,
  ⟨229, 122, 7, 260963889465579845390558034144386674683342387180033081682812996424193⟩]

def l28_8 : List (Nat × Nat) := []

theorem a28_8 : (g28_8).all (G33.approved 28 8 11) = true := by decide +kernel

theorem s28_8_0 : G33.spanB (G33.checked g28_8 l28_8) 0 128 = true := by decide +kernel

theorem s28_8_128 : G33.spanB (G33.checked g28_8 l28_8) 128 128 = true := by decide +kernel

theorem s28_8_256 : G33.spanB (G33.checked g28_8 l28_8) 256 128 = true := by decide +kernel

theorem s28_8_384 : G33.spanB (G33.checked g28_8 l28_8) 384 128 = true := by decide +kernel

theorem s28_8_512 : G33.spanB (G33.checked g28_8 l28_8) 512 128 = true := by decide +kernel

theorem s28_8_640 : G33.spanB (G33.checked g28_8 l28_8) 640 128 = true := by decide +kernel

theorem s28_8_768 : G33.spanB (G33.checked g28_8 l28_8) 768 128 = true := by decide +kernel

theorem s28_8_896 : G33.spanB (G33.checked g28_8 l28_8) 896 128 = true := by decide +kernel

theorem s28_8_1024 : G33.spanB (G33.checked g28_8 l28_8) 1024 128 = true := by decide +kernel

theorem s28_8_1152 : G33.spanB (G33.checked g28_8 l28_8) 1152 128 = true := by decide +kernel

theorem s28_8_1280 : G33.spanB (G33.checked g28_8 l28_8) 1280 128 = true := by decide +kernel

theorem s28_8_1408 : G33.spanB (G33.checked g28_8 l28_8) 1408 128 = true := by decide +kernel

theorem s28_8_1536 : G33.spanB (G33.checked g28_8 l28_8) 1536 128 = true := by decide +kernel

theorem e28_8 : ∀ j, j < 1664 → G33.checked g28_8 l28_8 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s28_8_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s28_8_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s28_8_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s28_8_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s28_8_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s28_8_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s28_8_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s28_8_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s28_8_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s28_8_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s28_8_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s28_8_1408 (by omega) (by omega)
  exact G33.readSpan s28_8_1536 (by omega) (by omega)

theorem shut28_8 : G33.Shut 11 (28, 8) :=
  G33.finish (G33.packCert g28_8 a28_8 e28_8) (by
    intro t ht
    simp [l28_8] at ht)

def g28_9 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 6189514833⟩,
  ⟨37, 31, 10, 18260110379⟩,
  ⟨61, 11, 9, 468520613507764870⟩,
  ⟨61, 50, 9, 38299293966401668⟩,
  ⟨73, 27, 9, 5710465953238689752233⟩,
  ⟨73, 46, 9, 4780626548345253554920⟩,
  ⟨97, 22, 9, 56964747322276977756544207374⟩,
  ⟨97, 75, 9, 4048090183411913345354361820⟩,
  ⟨109, 33, 8, 203040119791100419818609037750665⟩,
  ⟨109, 76, 8, 40565666727246365061482986508436⟩,
  ⟨157, 28, 8, 24367251526180673866158693201215587313670773064⟩,
  ⟨157, 129, 8, 137158370432113892182059965268290756688712509513⟩,
  ⟨181, 19, 8, 694799460551652340224913043496952186951817142030311480⟩,
  ⟨181, 162, 8, 1061875330676870294448436695884624042578778707894286988⟩,
  ⟨193, 81, 8, 3019234997952893257560997378512209472269065289282716075016⟩,
  ⟨193, 112, 8, 3894130149719934384988764480880185937872142551082232447761⟩,
  ⟨229, 107, 7, 1059811841241491484434486011727204101441413020625012227786316206184⟩,
  ⟨229, 122, 7, 28901707326676171625139627027838054641217925446603807332498768333828⟩,
  ⟨241, 64, 7, 2954091820053490856585053432848236173024222333354541786860877755540761098⟩,
  ⟨241, 177, 7, 376861752012137261020985811432051686916606317748869951297336434994842416⟩,
  ⟨277, 60, 7, 20456760698043511602192915224807371600682489204399154128574870924391191317609971714⟩]

def l28_9 : List (Nat × Nat) := []

theorem a28_9 : (g28_9).all (G33.approved 28 9 11) = true := by decide +kernel

theorem s28_9_0 : G33.spanB (G33.checked g28_9 l28_9) 0 128 = true := by decide +kernel

theorem s28_9_128 : G33.spanB (G33.checked g28_9 l28_9) 128 128 = true := by decide +kernel

theorem s28_9_256 : G33.spanB (G33.checked g28_9 l28_9) 256 128 = true := by decide +kernel

theorem s28_9_384 : G33.spanB (G33.checked g28_9 l28_9) 384 128 = true := by decide +kernel

theorem s28_9_512 : G33.spanB (G33.checked g28_9 l28_9) 512 128 = true := by decide +kernel

theorem s28_9_640 : G33.spanB (G33.checked g28_9 l28_9) 640 128 = true := by decide +kernel

theorem s28_9_768 : G33.spanB (G33.checked g28_9 l28_9) 768 128 = true := by decide +kernel

theorem s28_9_896 : G33.spanB (G33.checked g28_9 l28_9) 896 128 = true := by decide +kernel

theorem s28_9_1024 : G33.spanB (G33.checked g28_9 l28_9) 1024 128 = true := by decide +kernel

theorem s28_9_1152 : G33.spanB (G33.checked g28_9 l28_9) 1152 128 = true := by decide +kernel

theorem s28_9_1280 : G33.spanB (G33.checked g28_9 l28_9) 1280 128 = true := by decide +kernel

theorem s28_9_1408 : G33.spanB (G33.checked g28_9 l28_9) 1408 128 = true := by decide +kernel

theorem s28_9_1536 : G33.spanB (G33.checked g28_9 l28_9) 1536 128 = true := by decide +kernel

theorem e28_9 : ∀ j, j < 1664 → G33.checked g28_9 l28_9 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s28_9_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s28_9_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s28_9_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s28_9_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s28_9_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s28_9_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s28_9_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s28_9_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s28_9_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s28_9_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s28_9_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s28_9_1408 (by omega) (by omega)
  exact G33.readSpan s28_9_1536 (by omega) (by omega)

theorem shut28_9 : G33.Shut 11 (28, 9) :=
  G33.finish (G33.packCert g28_9 a28_9 e28_9) (by
    intro t ht
    simp [l28_9] at ht)

def g28_10 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 19891106433⟩,
  ⟨37, 31, 10, 29356015634⟩,
  ⟨61, 11, 9, 289180989854859826⟩,
  ⟨61, 50, 9, 921013671251281606⟩,
  ⟨73, 27, 9, 8860788656999711883298⟩,
  ⟨73, 46, 9, 8339802586311690293848⟩,
  ⟨97, 22, 9, 95143076018432509207541579824⟩,
  ⟨97, 75, 9, 81817274408584801207200017408⟩,
  ⟨109, 33, 8, 63125421453005259892399314375718⟩,
  ⟨109, 76, 8, 387911963258610264923788470651458⟩,
  ⟨157, 28, 8, 17182768327405006128995408948668048504837833020⟩,
  ⟨157, 129, 8, 931431159247462068624610321092498711672893632⟩,
  ⟨181, 19, 8, 428647848055086819141298695359707265553218988117465172⟩,
  ⟨181, 162, 8, 143704887524031969295313018832700063066410783286003109⟩,
  ⟨193, 81, 8, 214762172195263951072718368293061436734757097853062087726⟩,
  ⟨193, 112, 8, 3264988233593659811793653599903177587901908548783238682672⟩,
  ⟨229, 107, 7, 14336153608325984597537103450524413296481797427723987070121943529654⟩,
  ⟨229, 122, 7, 648307783464355114741448415638550939972918756465299439594877996894360⟩]

def l28_10 : List (Nat × Nat) := []

theorem a28_10 : (g28_10).all (G33.approved 28 10 11) = true := by decide +kernel

theorem s28_10_0 : G33.spanB (G33.checked g28_10 l28_10) 0 128 = true := by decide +kernel

theorem s28_10_128 : G33.spanB (G33.checked g28_10 l28_10) 128 128 = true := by decide +kernel

theorem s28_10_256 : G33.spanB (G33.checked g28_10 l28_10) 256 128 = true := by decide +kernel

theorem s28_10_384 : G33.spanB (G33.checked g28_10 l28_10) 384 128 = true := by decide +kernel

theorem s28_10_512 : G33.spanB (G33.checked g28_10 l28_10) 512 128 = true := by decide +kernel

theorem s28_10_640 : G33.spanB (G33.checked g28_10 l28_10) 640 128 = true := by decide +kernel

theorem s28_10_768 : G33.spanB (G33.checked g28_10 l28_10) 768 128 = true := by decide +kernel

theorem s28_10_896 : G33.spanB (G33.checked g28_10 l28_10) 896 128 = true := by decide +kernel

theorem s28_10_1024 : G33.spanB (G33.checked g28_10 l28_10) 1024 128 = true := by decide +kernel

theorem s28_10_1152 : G33.spanB (G33.checked g28_10 l28_10) 1152 128 = true := by decide +kernel

theorem s28_10_1280 : G33.spanB (G33.checked g28_10 l28_10) 1280 128 = true := by decide +kernel

theorem s28_10_1408 : G33.spanB (G33.checked g28_10 l28_10) 1408 128 = true := by decide +kernel

theorem s28_10_1536 : G33.spanB (G33.checked g28_10 l28_10) 1536 128 = true := by decide +kernel

theorem e28_10 : ∀ j, j < 1664 → G33.checked g28_10 l28_10 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s28_10_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s28_10_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s28_10_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s28_10_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s28_10_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s28_10_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s28_10_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s28_10_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s28_10_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s28_10_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s28_10_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s28_10_1408 (by omega) (by omega)
  exact G33.readSpan s28_10_1536 (by omega) (by omega)

theorem shut28_10 : G33.Shut 11 (28, 10) :=
  G33.finish (G33.packCert g28_10 a28_10 e28_10) (by
    intro t ht
    simp [l28_10] at ht)

def g28_11 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 123621212740⟩,
  ⟨37, 31, 10, 104258352273⟩,
  ⟨61, 11, 9, 1239618005210603529⟩,
  ⟨61, 50, 9, 1935033886583836892⟩,
  ⟨73, 27, 9, 355268182360602264800⟩,
  ⟨73, 46, 9, 1939225320601191276686⟩,
  ⟨97, 22, 9, 20631850488791403607442564644⟩,
  ⟨97, 75, 9, 15233665989302943319289233425⟩,
  ⟨109, 33, 8, 83072026981828461281936474768931⟩,
  ⟨109, 76, 8, 155099816367266060234367385600265⟩,
  ⟨157, 28, 8, 47655349778928166326416861975526378351767733298⟩,
  ⟨157, 129, 8, 26552001849158782845212990322110844904469252232⟩,
  ⟨181, 19, 8, 269430912559847375175267000478038098439732366306982313⟩,
  ⟨181, 162, 8, 1712091608798303891525049635445134136024765850412646883⟩,
  ⟨193, 81, 8, 9317784859275729231352399089305123684860254845392790956548⟩,
  ⟨193, 112, 8, 3931623597726959089833654126670713331494736167509509080230⟩,
  ⟨229, 107, 7, 273635954532355648089272093681459069884666147462217535174097334735985⟩]

def l28_11 : List (Nat × Nat) := []

theorem a28_11 : (g28_11).all (G33.approved 28 11 11) = true := by decide +kernel

theorem s28_11_0 : G33.spanB (G33.checked g28_11 l28_11) 0 128 = true := by decide +kernel

theorem s28_11_128 : G33.spanB (G33.checked g28_11 l28_11) 128 128 = true := by decide +kernel

theorem s28_11_256 : G33.spanB (G33.checked g28_11 l28_11) 256 128 = true := by decide +kernel

theorem s28_11_384 : G33.spanB (G33.checked g28_11 l28_11) 384 128 = true := by decide +kernel

theorem s28_11_512 : G33.spanB (G33.checked g28_11 l28_11) 512 128 = true := by decide +kernel

theorem s28_11_640 : G33.spanB (G33.checked g28_11 l28_11) 640 128 = true := by decide +kernel

theorem s28_11_768 : G33.spanB (G33.checked g28_11 l28_11) 768 128 = true := by decide +kernel

theorem s28_11_896 : G33.spanB (G33.checked g28_11 l28_11) 896 128 = true := by decide +kernel

theorem s28_11_1024 : G33.spanB (G33.checked g28_11 l28_11) 1024 128 = true := by decide +kernel

theorem s28_11_1152 : G33.spanB (G33.checked g28_11 l28_11) 1152 128 = true := by decide +kernel

theorem s28_11_1280 : G33.spanB (G33.checked g28_11 l28_11) 1280 128 = true := by decide +kernel

theorem s28_11_1408 : G33.spanB (G33.checked g28_11 l28_11) 1408 128 = true := by decide +kernel

theorem s28_11_1536 : G33.spanB (G33.checked g28_11 l28_11) 1536 128 = true := by decide +kernel

theorem e28_11 : ∀ j, j < 1664 → G33.checked g28_11 l28_11 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s28_11_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s28_11_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s28_11_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s28_11_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s28_11_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s28_11_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s28_11_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s28_11_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s28_11_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s28_11_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s28_11_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s28_11_1408 (by omega) (by omega)
  exact G33.readSpan s28_11_1536 (by omega) (by omega)

theorem shut28_11 : G33.Shut 11 (28, 11) :=
  G33.finish (G33.packCert g28_11 a28_11 e28_11) (by
    intro t ht
    simp [l28_11] at ht)

def g28_12 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 90415661193⟩,
  ⟨37, 31, 10, 71555327024⟩,
  ⟨61, 11, 9, 1276035479590248621⟩,
  ⟨61, 50, 9, 1662539082713792282⟩,
  ⟨73, 27, 9, 2960003311336788919024⟩,
  ⟨73, 46, 9, 1721965954347017982722⟩,
  ⟨97, 22, 9, 75573892214834200191837556003⟩,
  ⟨97, 75, 9, 2359979832649184347942887687⟩,
  ⟨109, 33, 8, 49557337521901917381752095116168⟩,
  ⟨109, 76, 8, 81290585001997024088047758150985⟩,
  ⟨157, 28, 8, 166632719817047675010651417659030275135517065608⟩,
  ⟨157, 129, 8, 86353536751783019907322077148383065491361517616⟩,
  ⟨181, 19, 8, 1944543462224120279229943634319303714696395027375882384⟩,
  ⟨181, 162, 8, 901034879407239590086979665993215722649419920197681249⟩,
  ⟨193, 81, 8, 7077172787770423005847598405861501507827649626137527477347⟩,
  ⟨193, 112, 8, 6303938407732546630472748420024394841893163928525901416156⟩,
  ⟨229, 107, 7, 547842017242601622325865660540999152068922918111747105829007284144234⟩,
  ⟨229, 122, 7, 59610555609756551457200371760917665067790961360725042580382378126368⟩,
  ⟨241, 64, 7, 1999834925701640171424789830671202611772633804690631023065127234736293507⟩,
  ⟨241, 177, 7, 444353026129294396872803341225798615086638558339564757534313299257320939⟩,
  ⟨277, 60, 7, 100459509623420957271814671891667491435536747227916608587281202294628151836538831202⟩]

def l28_12 : List (Nat × Nat) := []

theorem a28_12 : (g28_12).all (G33.approved 28 12 11) = true := by decide +kernel

theorem s28_12_0 : G33.spanB (G33.checked g28_12 l28_12) 0 128 = true := by decide +kernel

theorem s28_12_128 : G33.spanB (G33.checked g28_12 l28_12) 128 128 = true := by decide +kernel

theorem s28_12_256 : G33.spanB (G33.checked g28_12 l28_12) 256 128 = true := by decide +kernel

theorem s28_12_384 : G33.spanB (G33.checked g28_12 l28_12) 384 128 = true := by decide +kernel

theorem s28_12_512 : G33.spanB (G33.checked g28_12 l28_12) 512 128 = true := by decide +kernel

theorem s28_12_640 : G33.spanB (G33.checked g28_12 l28_12) 640 128 = true := by decide +kernel

theorem s28_12_768 : G33.spanB (G33.checked g28_12 l28_12) 768 128 = true := by decide +kernel

theorem s28_12_896 : G33.spanB (G33.checked g28_12 l28_12) 896 128 = true := by decide +kernel

theorem s28_12_1024 : G33.spanB (G33.checked g28_12 l28_12) 1024 128 = true := by decide +kernel

theorem s28_12_1152 : G33.spanB (G33.checked g28_12 l28_12) 1152 128 = true := by decide +kernel

theorem s28_12_1280 : G33.spanB (G33.checked g28_12 l28_12) 1280 128 = true := by decide +kernel

theorem s28_12_1408 : G33.spanB (G33.checked g28_12 l28_12) 1408 128 = true := by decide +kernel

theorem s28_12_1536 : G33.spanB (G33.checked g28_12 l28_12) 1536 128 = true := by decide +kernel

theorem e28_12 : ∀ j, j < 1664 → G33.checked g28_12 l28_12 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s28_12_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s28_12_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s28_12_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s28_12_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s28_12_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s28_12_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s28_12_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s28_12_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s28_12_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s28_12_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s28_12_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s28_12_1408 (by omega) (by omega)
  exact G33.readSpan s28_12_1536 (by omega) (by omega)

theorem shut28_12 : G33.Shut 11 (28, 12) :=
  G33.finish (G33.packCert g28_12 a28_12 e28_12) (by
    intro t ht
    simp [l28_12] at ht)

def g28_13 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 77319957208⟩,
  ⟨37, 31, 10, 96276644108⟩,
  ⟨61, 11, 9, 216317917686509568⟩,
  ⟨61, 50, 9, 38299706551699844⟩,
  ⟨73, 27, 9, 7831382018530307214948⟩,
  ⟨73, 46, 9, 4870491368889959854168⟩,
  ⟨97, 22, 9, 31014698012442837261041685666⟩,
  ⟨97, 75, 9, 61976545553843485344011956227⟩,
  ⟨109, 33, 8, 409055011240080379586510135369760⟩,
  ⟨109, 76, 8, 96351449870478498583225934587464⟩,
  ⟨157, 28, 8, 24147184450962385260656806221453871456652106051⟩,
  ⟨157, 129, 8, 108662843486399713077484472414128347424741377668⟩,
  ⟨181, 19, 8, 54235642428971553298404485607279390686091494160358656⟩,
  ⟨181, 162, 8, 1181968988600877976559224135538290773363286860607593012⟩,
  ⟨193, 81, 8, 7987591059514284575424437908179196090123173530081025468752⟩,
  ⟨193, 112, 8, 8049229855567584621566459975318840743902224382968324989093⟩]

def l28_13 : List (Nat × Nat) := []

theorem a28_13 : (g28_13).all (G33.approved 28 13 11) = true := by decide +kernel

theorem s28_13_0 : G33.spanB (G33.checked g28_13 l28_13) 0 128 = true := by decide +kernel

theorem s28_13_128 : G33.spanB (G33.checked g28_13 l28_13) 128 128 = true := by decide +kernel

theorem s28_13_256 : G33.spanB (G33.checked g28_13 l28_13) 256 128 = true := by decide +kernel

theorem s28_13_384 : G33.spanB (G33.checked g28_13 l28_13) 384 128 = true := by decide +kernel

theorem s28_13_512 : G33.spanB (G33.checked g28_13 l28_13) 512 128 = true := by decide +kernel

theorem s28_13_640 : G33.spanB (G33.checked g28_13 l28_13) 640 128 = true := by decide +kernel

theorem s28_13_768 : G33.spanB (G33.checked g28_13 l28_13) 768 128 = true := by decide +kernel

theorem s28_13_896 : G33.spanB (G33.checked g28_13 l28_13) 896 128 = true := by decide +kernel

theorem s28_13_1024 : G33.spanB (G33.checked g28_13 l28_13) 1024 128 = true := by decide +kernel

theorem s28_13_1152 : G33.spanB (G33.checked g28_13 l28_13) 1152 128 = true := by decide +kernel

theorem s28_13_1280 : G33.spanB (G33.checked g28_13 l28_13) 1280 128 = true := by decide +kernel

theorem s28_13_1408 : G33.spanB (G33.checked g28_13 l28_13) 1408 128 = true := by decide +kernel

theorem s28_13_1536 : G33.spanB (G33.checked g28_13 l28_13) 1536 128 = true := by decide +kernel

theorem e28_13 : ∀ j, j < 1664 → G33.checked g28_13 l28_13 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s28_13_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s28_13_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s28_13_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s28_13_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s28_13_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s28_13_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s28_13_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s28_13_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s28_13_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s28_13_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s28_13_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s28_13_1408 (by omega) (by omega)
  exact G33.readSpan s28_13_1536 (by omega) (by omega)

theorem shut28_13 : G33.Shut 11 (28, 13) :=
  G33.finish (G33.packCert g28_13 a28_13 e28_13) (by
    intro t ht
    simp [l28_13] at ht)

def g28_14 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 9848526983⟩,
  ⟨37, 31, 10, 20804803056⟩,
  ⟨61, 11, 9, 1195726597358092429⟩,
  ⟨61, 50, 9, 703134456154546388⟩,
  ⟨73, 27, 9, 8875507814470579791106⟩,
  ⟨73, 46, 9, 1435640605801000896612⟩,
  ⟨97, 22, 9, 124807103836035010787583079379⟩,
  ⟨97, 75, 9, 154123879919147898556244495052⟩,
  ⟨109, 33, 8, 21391924433254921290867094802593⟩,
  ⟨109, 76, 8, 88990250625258916038749604761621⟩,
  ⟨157, 28, 8, 94569191828787693802235651248317410727076638292⟩,
  ⟨157, 129, 8, 24985381199872894198717935913135973498011910958⟩,
  ⟨181, 19, 8, 2161605545153936234349178269309810540449399303205614911⟩,
  ⟨181, 162, 8, 2596627427917926126191489938616430316064709771383697416⟩,
  ⟨193, 81, 8, 10258011838641101270876565592996926824643557295053442002978⟩,
  ⟨193, 112, 8, 8632681410538878233086087946632491372984657378172722087622⟩,
  ⟨229, 107, 7, 17205476697099854417294886084265030377448574087196699254099662237986⟩,
  ⟨229, 122, 7, 1353019763134239742305516653357648214053503194598342960793070669068⟩]

def l28_14 : List (Nat × Nat) := []

theorem a28_14 : (g28_14).all (G33.approved 28 14 11) = true := by decide +kernel

theorem s28_14_0 : G33.spanB (G33.checked g28_14 l28_14) 0 128 = true := by decide +kernel

theorem s28_14_128 : G33.spanB (G33.checked g28_14 l28_14) 128 128 = true := by decide +kernel

theorem s28_14_256 : G33.spanB (G33.checked g28_14 l28_14) 256 128 = true := by decide +kernel

theorem s28_14_384 : G33.spanB (G33.checked g28_14 l28_14) 384 128 = true := by decide +kernel

theorem s28_14_512 : G33.spanB (G33.checked g28_14 l28_14) 512 128 = true := by decide +kernel

theorem s28_14_640 : G33.spanB (G33.checked g28_14 l28_14) 640 128 = true := by decide +kernel

theorem s28_14_768 : G33.spanB (G33.checked g28_14 l28_14) 768 128 = true := by decide +kernel

theorem s28_14_896 : G33.spanB (G33.checked g28_14 l28_14) 896 128 = true := by decide +kernel

theorem s28_14_1024 : G33.spanB (G33.checked g28_14 l28_14) 1024 128 = true := by decide +kernel

theorem s28_14_1152 : G33.spanB (G33.checked g28_14 l28_14) 1152 128 = true := by decide +kernel

theorem s28_14_1280 : G33.spanB (G33.checked g28_14 l28_14) 1280 128 = true := by decide +kernel

theorem s28_14_1408 : G33.spanB (G33.checked g28_14 l28_14) 1408 128 = true := by decide +kernel

theorem s28_14_1536 : G33.spanB (G33.checked g28_14 l28_14) 1536 128 = true := by decide +kernel

theorem e28_14 : ∀ j, j < 1664 → G33.checked g28_14 l28_14 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s28_14_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s28_14_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s28_14_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s28_14_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s28_14_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s28_14_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s28_14_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s28_14_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s28_14_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s28_14_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s28_14_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s28_14_1408 (by omega) (by omega)
  exact G33.readSpan s28_14_1536 (by omega) (by omega)

theorem shut28_14 : G33.Shut 11 (28, 14) :=
  G33.finish (G33.packCert g28_14 a28_14 e28_14) (by
    intro t ht
    simp [l28_14] at ht)

def g28_15 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 13043770690⟩,
  ⟨37, 31, 10, 86711124⟩,
  ⟨61, 11, 9, 594483983952249920⟩,
  ⟨61, 50, 9, 1764877223814909272⟩,
  ⟨73, 27, 9, 8414237359592412046628⟩,
  ⟨73, 46, 9, 4178775910927485927952⟩,
  ⟨97, 22, 9, 82703222778294630267965083657⟩,
  ⟨97, 75, 9, 63525885665597530656773505342⟩,
  ⟨109, 33, 8, 147124087283907972610722881629394⟩,
  ⟨109, 76, 8, 507863664736394783188921520016944⟩,
  ⟨157, 28, 8, 68745673869117350613478856764863451465144897037⟩,
  ⟨157, 129, 8, 95046494888477193679096393956387917927874877193⟩,
  ⟨181, 19, 8, 1940717558308754276076055025450811572816259999962056369⟩,
  ⟨181, 162, 8, 767752950287523663504341754798947719317612423532513412⟩,
  ⟨193, 81, 8, 151393844935268358995283470807033075396559343646140533040⟩,
  ⟨193, 112, 8, 4321972798947543746466043137445943169284789573485821703189⟩,
  ⟨229, 107, 7, 3373272978952940332743572702110424233175703124039106509870687322185⟩]

def l28_15 : List (Nat × Nat) := []

theorem a28_15 : (g28_15).all (G33.approved 28 15 11) = true := by decide +kernel

theorem s28_15_0 : G33.spanB (G33.checked g28_15 l28_15) 0 128 = true := by decide +kernel

theorem s28_15_128 : G33.spanB (G33.checked g28_15 l28_15) 128 128 = true := by decide +kernel

theorem s28_15_256 : G33.spanB (G33.checked g28_15 l28_15) 256 128 = true := by decide +kernel

theorem s28_15_384 : G33.spanB (G33.checked g28_15 l28_15) 384 128 = true := by decide +kernel

theorem s28_15_512 : G33.spanB (G33.checked g28_15 l28_15) 512 128 = true := by decide +kernel

theorem s28_15_640 : G33.spanB (G33.checked g28_15 l28_15) 640 128 = true := by decide +kernel

theorem s28_15_768 : G33.spanB (G33.checked g28_15 l28_15) 768 128 = true := by decide +kernel

theorem s28_15_896 : G33.spanB (G33.checked g28_15 l28_15) 896 128 = true := by decide +kernel

theorem s28_15_1024 : G33.spanB (G33.checked g28_15 l28_15) 1024 128 = true := by decide +kernel

theorem s28_15_1152 : G33.spanB (G33.checked g28_15 l28_15) 1152 128 = true := by decide +kernel

theorem s28_15_1280 : G33.spanB (G33.checked g28_15 l28_15) 1280 128 = true := by decide +kernel

theorem s28_15_1408 : G33.spanB (G33.checked g28_15 l28_15) 1408 128 = true := by decide +kernel

theorem s28_15_1536 : G33.spanB (G33.checked g28_15 l28_15) 1536 128 = true := by decide +kernel

theorem e28_15 : ∀ j, j < 1664 → G33.checked g28_15 l28_15 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s28_15_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s28_15_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s28_15_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s28_15_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s28_15_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s28_15_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s28_15_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s28_15_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s28_15_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s28_15_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s28_15_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s28_15_1408 (by omega) (by omega)
  exact G33.readSpan s28_15_1536 (by omega) (by omega)

theorem shut28_15 : G33.Shut 11 (28, 15) :=
  G33.finish (G33.packCert g28_15 a28_15 e28_15) (by
    intro t ht
    simp [l28_15] at ht)

def g28_16 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 52078859674⟩,
  ⟨37, 31, 10, 40863007037⟩,
  ⟨61, 11, 9, 1790210581310342348⟩,
  ⟨61, 50, 9, 2186671777297472330⟩,
  ⟨73, 27, 9, 8047464833799917815169⟩,
  ⟨73, 46, 9, 667438373662504325570⟩,
  ⟨97, 22, 9, 79385334689752081963403720601⟩,
  ⟨97, 75, 9, 79291575337552059552771213389⟩,
  ⟨109, 33, 8, 355542975715965405222310497751744⟩,
  ⟨109, 76, 8, 346708517641909149893976400610825⟩,
  ⟨157, 28, 8, 171312584775723229658651963909861141244772618288⟩,
  ⟨157, 129, 8, 60594959039757944029283750801999348676381721154⟩,
  ⟨181, 19, 8, 1647031066376601586481561332022558236661581743269943909⟩,
  ⟨181, 162, 8, 506970078174406243482909144799931333489398697341207061⟩,
  ⟨193, 81, 8, 3250450894832917822237885447861523466068382073291394270469⟩,
  ⟨193, 112, 8, 9962757134960067718114412333052320216940012003506800648⟩,
  ⟨229, 107, 7, 215689450809487007173148761984842101849970898017887396892627304528418⟩]

def l28_16 : List (Nat × Nat) := []

theorem a28_16 : (g28_16).all (G33.approved 28 16 11) = true := by decide +kernel

theorem s28_16_0 : G33.spanB (G33.checked g28_16 l28_16) 0 128 = true := by decide +kernel

theorem s28_16_128 : G33.spanB (G33.checked g28_16 l28_16) 128 128 = true := by decide +kernel

theorem s28_16_256 : G33.spanB (G33.checked g28_16 l28_16) 256 128 = true := by decide +kernel

theorem s28_16_384 : G33.spanB (G33.checked g28_16 l28_16) 384 128 = true := by decide +kernel

theorem s28_16_512 : G33.spanB (G33.checked g28_16 l28_16) 512 128 = true := by decide +kernel

theorem s28_16_640 : G33.spanB (G33.checked g28_16 l28_16) 640 128 = true := by decide +kernel

theorem s28_16_768 : G33.spanB (G33.checked g28_16 l28_16) 768 128 = true := by decide +kernel

theorem s28_16_896 : G33.spanB (G33.checked g28_16 l28_16) 896 128 = true := by decide +kernel

theorem s28_16_1024 : G33.spanB (G33.checked g28_16 l28_16) 1024 128 = true := by decide +kernel

theorem s28_16_1152 : G33.spanB (G33.checked g28_16 l28_16) 1152 128 = true := by decide +kernel

theorem s28_16_1280 : G33.spanB (G33.checked g28_16 l28_16) 1280 128 = true := by decide +kernel

theorem s28_16_1408 : G33.spanB (G33.checked g28_16 l28_16) 1408 128 = true := by decide +kernel

theorem s28_16_1536 : G33.spanB (G33.checked g28_16 l28_16) 1536 128 = true := by decide +kernel

theorem e28_16 : ∀ j, j < 1664 → G33.checked g28_16 l28_16 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s28_16_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s28_16_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s28_16_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s28_16_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s28_16_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s28_16_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s28_16_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s28_16_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s28_16_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s28_16_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s28_16_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s28_16_1408 (by omega) (by omega)
  exact G33.readSpan s28_16_1536 (by omega) (by omega)

theorem shut28_16 : G33.Shut 11 (28, 16) :=
  G33.finish (G33.packCert g28_16 a28_16 e28_16) (by
    intro t ht
    simp [l28_16] at ht)

def g28_17 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 16743794376⟩,
  ⟨37, 31, 10, 71613566275⟩,
  ⟨61, 11, 9, 1063567616133453526⟩,
  ⟨61, 50, 9, 1899391567901773945⟩,
  ⟨73, 27, 9, 1192342709014253619257⟩,
  ⟨73, 46, 9, 1372442859284095565859⟩,
  ⟨97, 22, 9, 20440678486120149003908060548⟩,
  ⟨97, 75, 9, 119483039480790704982183647105⟩,
  ⟨109, 33, 8, 8659239162015379701595123092510⟩,
  ⟨109, 76, 8, 90325443959182476842817722278800⟩,
  ⟨157, 28, 8, 108861851398643915791708850944298119122343189820⟩,
  ⟨157, 129, 8, 69138146639136521150107590202821269607917376525⟩,
  ⟨181, 19, 8, 342310225503285388941857261554363593192032877315226376⟩,
  ⟨181, 162, 8, 792656869650801159014918406788535405735651126255093379⟩,
  ⟨193, 81, 8, 4174231846960473948453543516639639825914012515814518905446⟩,
  ⟨193, 112, 8, 9474251144575297587598664326130297487277766940696680614186⟩,
  ⟨229, 107, 7, 664165448846947337718026343516279272451482112021113025245018474750641⟩,
  ⟨229, 122, 7, 8904752790195176109998872044704979758291757530020384027633186280972⟩]

def l28_17 : List (Nat × Nat) := []

theorem a28_17 : (g28_17).all (G33.approved 28 17 11) = true := by decide +kernel

theorem s28_17_0 : G33.spanB (G33.checked g28_17 l28_17) 0 128 = true := by decide +kernel

theorem s28_17_128 : G33.spanB (G33.checked g28_17 l28_17) 128 128 = true := by decide +kernel

theorem s28_17_256 : G33.spanB (G33.checked g28_17 l28_17) 256 128 = true := by decide +kernel

theorem s28_17_384 : G33.spanB (G33.checked g28_17 l28_17) 384 128 = true := by decide +kernel

theorem s28_17_512 : G33.spanB (G33.checked g28_17 l28_17) 512 128 = true := by decide +kernel

theorem s28_17_640 : G33.spanB (G33.checked g28_17 l28_17) 640 128 = true := by decide +kernel

theorem s28_17_768 : G33.spanB (G33.checked g28_17 l28_17) 768 128 = true := by decide +kernel

theorem s28_17_896 : G33.spanB (G33.checked g28_17 l28_17) 896 128 = true := by decide +kernel

theorem s28_17_1024 : G33.spanB (G33.checked g28_17 l28_17) 1024 128 = true := by decide +kernel

theorem s28_17_1152 : G33.spanB (G33.checked g28_17 l28_17) 1152 128 = true := by decide +kernel

theorem s28_17_1280 : G33.spanB (G33.checked g28_17 l28_17) 1280 128 = true := by decide +kernel

theorem s28_17_1408 : G33.spanB (G33.checked g28_17 l28_17) 1408 128 = true := by decide +kernel

theorem s28_17_1536 : G33.spanB (G33.checked g28_17 l28_17) 1536 128 = true := by decide +kernel

theorem e28_17 : ∀ j, j < 1664 → G33.checked g28_17 l28_17 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s28_17_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s28_17_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s28_17_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s28_17_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s28_17_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s28_17_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s28_17_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s28_17_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s28_17_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s28_17_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s28_17_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s28_17_1408 (by omega) (by omega)
  exact G33.readSpan s28_17_1536 (by omega) (by omega)

theorem shut28_17 : G33.Shut 11 (28, 17) :=
  G33.finish (G33.packCert g28_17 a28_17 e28_17) (by
    intro t ht
    simp [l28_17] at ht)

end QEG

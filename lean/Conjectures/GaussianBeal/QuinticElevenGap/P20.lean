import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 19+12i, 19+13i, 19+14i, 19+15i, 19+16i, 19+17i, 19+18i, 19+19i, 20+0i, 20+1i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g19_12 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 36777329870⟩,
  ⟨37, 31, 10, 996165284⟩,
  ⟨61, 11, 9, 1935033886583836892⟩,
  ⟨61, 50, 9, 1000934938590421703⟩,
  ⟨73, 27, 9, 120606546741086521527⟩,
  ⟨73, 46, 9, 2960003311336788919024⟩,
  ⟨97, 22, 9, 79385334689752081963403720601⟩,
  ⟨97, 75, 9, 60780976050897307662650967095⟩,
  ⟨109, 33, 8, 20369549345152198503539020936458⟩,
  ⟨109, 76, 8, 187874816465361356768785197302114⟩,
  ⟨157, 28, 8, 6035187755523084791321832058165895662304514521⟩,
  ⟨157, 129, 8, 2991492519301274278415580819357284378662822080⟩,
  ⟨181, 19, 8, 1584902295362757877618483939999803131719461637202543876⟩,
  ⟨181, 162, 8, 74961025027966765446975289184066486488545996538545440⟩,
  ⟨193, 81, 8, 5106660620221257237799452669156556293884470431333336933416⟩,
  ⟨193, 112, 8, 219734475749293117151774021906523430239138036861538341008⟩,
  ⟨229, 107, 7, 178896017555848488836881094542684827859602276980439554901211923091664⟩,
  ⟨229, 122, 7, 617157650419157636199702730760204008392519892843857430361368615201541⟩]

def l19_12 : List (Nat × Nat) := []

theorem a19_12 : (g19_12).all (G33.approved 19 12 11) = true := by decide +kernel

theorem s19_12_0 : G33.spanB (G33.checked g19_12 l19_12) 0 128 = true := by decide +kernel

theorem s19_12_128 : G33.spanB (G33.checked g19_12 l19_12) 128 128 = true := by decide +kernel

theorem s19_12_256 : G33.spanB (G33.checked g19_12 l19_12) 256 128 = true := by decide +kernel

theorem s19_12_384 : G33.spanB (G33.checked g19_12 l19_12) 384 128 = true := by decide +kernel

theorem s19_12_512 : G33.spanB (G33.checked g19_12 l19_12) 512 128 = true := by decide +kernel

theorem s19_12_640 : G33.spanB (G33.checked g19_12 l19_12) 640 128 = true := by decide +kernel

theorem s19_12_768 : G33.spanB (G33.checked g19_12 l19_12) 768 128 = true := by decide +kernel

theorem s19_12_896 : G33.spanB (G33.checked g19_12 l19_12) 896 128 = true := by decide +kernel

theorem s19_12_1024 : G33.spanB (G33.checked g19_12 l19_12) 1024 128 = true := by decide +kernel

theorem s19_12_1152 : G33.spanB (G33.checked g19_12 l19_12) 1152 128 = true := by decide +kernel

theorem s19_12_1280 : G33.spanB (G33.checked g19_12 l19_12) 1280 128 = true := by decide +kernel

theorem s19_12_1408 : G33.spanB (G33.checked g19_12 l19_12) 1408 128 = true := by decide +kernel

theorem s19_12_1536 : G33.spanB (G33.checked g19_12 l19_12) 1536 128 = true := by decide +kernel

theorem e19_12 : ∀ j, j < 1664 → G33.checked g19_12 l19_12 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s19_12_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s19_12_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s19_12_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s19_12_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s19_12_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s19_12_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s19_12_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s19_12_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s19_12_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s19_12_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s19_12_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s19_12_1408 (by omega) (by omega)
  exact G33.readSpan s19_12_1536 (by omega) (by omega)

theorem shut19_12 : G33.Shut 11 (19, 12) :=
  G33.finish (G33.packCert g19_12 a19_12 e19_12) (by
    intro t ht
    simp [l19_12] at ht)

def g19_13 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 1393975625⟩,
  ⟨37, 31, 10, 38836324496⟩,
  ⟨61, 11, 9, 921013671251281606⟩,
  ⟨61, 50, 9, 1762044358076399688⟩,
  ⟨73, 27, 9, 2704211633350644011086⟩,
  ⟨73, 46, 9, 355268182360602264800⟩,
  ⟨97, 22, 9, 20440678486120149003908060548⟩,
  ⟨97, 75, 9, 4048090183411913345354361820⟩,
  ⟨109, 33, 8, 90325443959182476842817722278800⟩,
  ⟨109, 76, 8, 163452713362502187848955859767878⟩,
  ⟨157, 28, 8, 418149559493080136083926237945378691818199680⟩,
  ⟨157, 129, 8, 94222265252988750906292634897054978858224243304⟩,
  ⟨181, 19, 8, 815087113900808669885368699561313249892028171818978084⟩,
  ⟨181, 162, 8, 107774007800580267613541503106605767355973159321075938⟩,
  ⟨193, 81, 8, 3163271484009365306446924230304209830292824460343594213024⟩,
  ⟨193, 112, 8, 4145623481490651212814992264825206784847441811595785392191⟩,
  ⟨229, 107, 7, 824810223309576840576628539373418626642606209277037264224276334102634⟩,
  ⟨229, 122, 7, 112296104323874483825463285509736531114067416259151594638789075617081⟩]

def l19_13 : List (Nat × Nat) := []

theorem a19_13 : (g19_13).all (G33.approved 19 13 11) = true := by decide +kernel

theorem s19_13_0 : G33.spanB (G33.checked g19_13 l19_13) 0 128 = true := by decide +kernel

theorem s19_13_128 : G33.spanB (G33.checked g19_13 l19_13) 128 128 = true := by decide +kernel

theorem s19_13_256 : G33.spanB (G33.checked g19_13 l19_13) 256 128 = true := by decide +kernel

theorem s19_13_384 : G33.spanB (G33.checked g19_13 l19_13) 384 128 = true := by decide +kernel

theorem s19_13_512 : G33.spanB (G33.checked g19_13 l19_13) 512 128 = true := by decide +kernel

theorem s19_13_640 : G33.spanB (G33.checked g19_13 l19_13) 640 128 = true := by decide +kernel

theorem s19_13_768 : G33.spanB (G33.checked g19_13 l19_13) 768 128 = true := by decide +kernel

theorem s19_13_896 : G33.spanB (G33.checked g19_13 l19_13) 896 128 = true := by decide +kernel

theorem s19_13_1024 : G33.spanB (G33.checked g19_13 l19_13) 1024 128 = true := by decide +kernel

theorem s19_13_1152 : G33.spanB (G33.checked g19_13 l19_13) 1152 128 = true := by decide +kernel

theorem s19_13_1280 : G33.spanB (G33.checked g19_13 l19_13) 1280 128 = true := by decide +kernel

theorem s19_13_1408 : G33.spanB (G33.checked g19_13 l19_13) 1408 128 = true := by decide +kernel

theorem s19_13_1536 : G33.spanB (G33.checked g19_13 l19_13) 1536 128 = true := by decide +kernel

theorem e19_13 : ∀ j, j < 1664 → G33.checked g19_13 l19_13 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s19_13_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s19_13_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s19_13_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s19_13_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s19_13_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s19_13_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s19_13_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s19_13_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s19_13_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s19_13_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s19_13_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s19_13_1408 (by omega) (by omega)
  exact G33.readSpan s19_13_1536 (by omega) (by omega)

theorem shut19_13 : G33.Shut 11 (19, 13) :=
  G33.finish (G33.packCert g19_13 a19_13 e19_13) (by
    intro t ht
    simp [l19_13] at ht)

def g19_14 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 10742514593⟩,
  ⟨37, 31, 10, 68766995050⟩,
  ⟨61, 11, 9, 38299293966401668⟩,
  ⟨61, 50, 9, 217268926794037552⟩,
  ⟨73, 27, 9, 4769709749097488486942⟩,
  ⟨73, 46, 9, 8860788656999711883298⟩,
  ⟨97, 22, 9, 91803207086048836858889118804⟩,
  ⟨97, 75, 9, 81817274408584801207200017408⟩,
  ⟨109, 33, 8, 346708517641909149893976400610825⟩,
  ⟨109, 76, 8, 399766045253557673627454167059488⟩,
  ⟨157, 28, 8, 47546601979283158576221620361872195378455954166⟩,
  ⟨157, 129, 8, 91399083060172274306631395310571152585934390785⟩,
  ⟨181, 19, 8, 1356310057699442766838507228322282509197662717093749854⟩,
  ⟨181, 162, 8, 781342274426544093282793141839711239375363514800671810⟩,
  ⟨193, 81, 8, 6423122731881392399074541863562251672266461538075624884868⟩,
  ⟨193, 112, 8, 10201490400222569821740169574459876773477898033398795114257⟩,
  ⟨229, 107, 7, 240997411308985719730013489070059617963365260921707319428360339503429⟩,
  ⟨229, 122, 7, 139331829512739107185423432415632116861512109807338400032732922069024⟩,
  ⟨241, 64, 7, 2215572847730707384868406202127515385266430034313691105254346164846818328⟩]

def l19_14 : List (Nat × Nat) := []

theorem a19_14 : (g19_14).all (G33.approved 19 14 11) = true := by decide +kernel

theorem s19_14_0 : G33.spanB (G33.checked g19_14 l19_14) 0 128 = true := by decide +kernel

theorem s19_14_128 : G33.spanB (G33.checked g19_14 l19_14) 128 128 = true := by decide +kernel

theorem s19_14_256 : G33.spanB (G33.checked g19_14 l19_14) 256 128 = true := by decide +kernel

theorem s19_14_384 : G33.spanB (G33.checked g19_14 l19_14) 384 128 = true := by decide +kernel

theorem s19_14_512 : G33.spanB (G33.checked g19_14 l19_14) 512 128 = true := by decide +kernel

theorem s19_14_640 : G33.spanB (G33.checked g19_14 l19_14) 640 128 = true := by decide +kernel

theorem s19_14_768 : G33.spanB (G33.checked g19_14 l19_14) 768 128 = true := by decide +kernel

theorem s19_14_896 : G33.spanB (G33.checked g19_14 l19_14) 896 128 = true := by decide +kernel

theorem s19_14_1024 : G33.spanB (G33.checked g19_14 l19_14) 1024 128 = true := by decide +kernel

theorem s19_14_1152 : G33.spanB (G33.checked g19_14 l19_14) 1152 128 = true := by decide +kernel

theorem s19_14_1280 : G33.spanB (G33.checked g19_14 l19_14) 1280 128 = true := by decide +kernel

theorem s19_14_1408 : G33.spanB (G33.checked g19_14 l19_14) 1408 128 = true := by decide +kernel

theorem s19_14_1536 : G33.spanB (G33.checked g19_14 l19_14) 1536 128 = true := by decide +kernel

theorem e19_14 : ∀ j, j < 1664 → G33.checked g19_14 l19_14 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s19_14_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s19_14_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s19_14_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s19_14_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s19_14_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s19_14_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s19_14_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s19_14_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s19_14_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s19_14_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s19_14_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s19_14_1408 (by omega) (by omega)
  exact G33.readSpan s19_14_1536 (by omega) (by omega)

theorem shut19_14 : G33.Shut 11 (19, 14) :=
  G33.finish (G33.packCert g19_14 a19_14 e19_14) (by
    intro t ht
    simp [l19_14] at ht)

def g19_15 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 17822688022⟩,
  ⟨37, 31, 10, 109003164194⟩,
  ⟨61, 11, 9, 882714377284879939⟩,
  ⟨61, 50, 9, 541141263267657367⟩,
  ⟨73, 27, 9, 2836197050213879858262⟩,
  ⟨73, 46, 9, 5710465953238689752233⟩,
  ⟨97, 22, 9, 24784922938697845911251543170⟩,
  ⟨97, 75, 9, 15233665989302943319289233425⟩,
  ⟨109, 33, 8, 507863664736394783188921520016944⟩,
  ⟨109, 76, 8, 367085213334742642329431117510800⟩,
  ⟨157, 28, 8, 124261890590452669514548366519491846494010485937⟩,
  ⟨157, 129, 8, 92081356032988624942651039804139593374809743760⟩,
  ⟨181, 19, 8, 1181222343964627519038317696283618805249520893348810800⟩,
  ⟨181, 162, 8, 881736928058376413313606277782890782603012830373630020⟩,
  ⟨193, 81, 8, 5497257577787814028252494274912631647976125861124925390861⟩,
  ⟨193, 112, 8, 7998167007859370687102229280316804432344239692303847948420⟩,
  ⟨229, 107, 7, 1158589532862760707953884640169769562321691109481680492930398037063⟩,
  ⟨229, 122, 7, 15753303972547362058222728405750674079891380309504048710061845528699⟩]

def l19_15 : List (Nat × Nat) := []

theorem a19_15 : (g19_15).all (G33.approved 19 15 11) = true := by decide +kernel

theorem s19_15_0 : G33.spanB (G33.checked g19_15 l19_15) 0 128 = true := by decide +kernel

theorem s19_15_128 : G33.spanB (G33.checked g19_15 l19_15) 128 128 = true := by decide +kernel

theorem s19_15_256 : G33.spanB (G33.checked g19_15 l19_15) 256 128 = true := by decide +kernel

theorem s19_15_384 : G33.spanB (G33.checked g19_15 l19_15) 384 128 = true := by decide +kernel

theorem s19_15_512 : G33.spanB (G33.checked g19_15 l19_15) 512 128 = true := by decide +kernel

theorem s19_15_640 : G33.spanB (G33.checked g19_15 l19_15) 640 128 = true := by decide +kernel

theorem s19_15_768 : G33.spanB (G33.checked g19_15 l19_15) 768 128 = true := by decide +kernel

theorem s19_15_896 : G33.spanB (G33.checked g19_15 l19_15) 896 128 = true := by decide +kernel

theorem s19_15_1024 : G33.spanB (G33.checked g19_15 l19_15) 1024 128 = true := by decide +kernel

theorem s19_15_1152 : G33.spanB (G33.checked g19_15 l19_15) 1152 128 = true := by decide +kernel

theorem s19_15_1280 : G33.spanB (G33.checked g19_15 l19_15) 1280 128 = true := by decide +kernel

theorem s19_15_1408 : G33.spanB (G33.checked g19_15 l19_15) 1408 128 = true := by decide +kernel

theorem s19_15_1536 : G33.spanB (G33.checked g19_15 l19_15) 1536 128 = true := by decide +kernel

theorem e19_15 : ∀ j, j < 1664 → G33.checked g19_15 l19_15 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s19_15_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s19_15_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s19_15_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s19_15_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s19_15_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s19_15_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s19_15_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s19_15_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s19_15_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s19_15_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s19_15_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s19_15_1408 (by omega) (by omega)
  exact G33.readSpan s19_15_1536 (by omega) (by omega)

theorem shut19_15 : G33.Shut 11 (19, 15) :=
  G33.finish (G33.packCert g19_15 a19_15 e19_15) (by
    intro t ht
    simp [l19_15] at ht)

def g19_16 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 6648789004⟩,
  ⟨37, 31, 10, 73358778790⟩,
  ⟨61, 11, 9, 950596522229808⟩,
  ⟨61, 50, 9, 1492383756749522590⟩,
  ⟨73, 27, 9, 1125416351094983473172⟩,
  ⟨73, 46, 9, 38066720688013438224⟩,
  ⟨97, 22, 9, 3880077524239547239233259908⟩,
  ⟨97, 75, 9, 2359979832649184347942887687⟩,
  ⟨109, 33, 8, 88990250625258916038749604761621⟩,
  ⟨109, 76, 8, 566739651453469154718096764815360⟩,
  ⟨157, 28, 8, 7671697683772651953031208211191619991277011201⟩,
  ⟨157, 129, 8, 116612002691435887632469696966771805399630351220⟩,
  ⟨181, 19, 8, 317615300816154058805110950499013319367190954015748106⟩,
  ⟨181, 162, 8, 2924717492003509746982350365457477436728738222539416860⟩,
  ⟨193, 81, 8, 796919756826097194531656347980416107756319629446214688052⟩,
  ⟨193, 112, 8, 708041387222308547692658965463381467818734540668987872755⟩,
  ⟨229, 107, 7, 337145176632202290559765790544605281221327796597225623657547735044247⟩,
  ⟨229, 122, 7, 482083515254383136651038824451114776858748206373295339354768389196946⟩]

def l19_16 : List (Nat × Nat) := []

theorem a19_16 : (g19_16).all (G33.approved 19 16 11) = true := by decide +kernel

theorem s19_16_0 : G33.spanB (G33.checked g19_16 l19_16) 0 128 = true := by decide +kernel

theorem s19_16_128 : G33.spanB (G33.checked g19_16 l19_16) 128 128 = true := by decide +kernel

theorem s19_16_256 : G33.spanB (G33.checked g19_16 l19_16) 256 128 = true := by decide +kernel

theorem s19_16_384 : G33.spanB (G33.checked g19_16 l19_16) 384 128 = true := by decide +kernel

theorem s19_16_512 : G33.spanB (G33.checked g19_16 l19_16) 512 128 = true := by decide +kernel

theorem s19_16_640 : G33.spanB (G33.checked g19_16 l19_16) 640 128 = true := by decide +kernel

theorem s19_16_768 : G33.spanB (G33.checked g19_16 l19_16) 768 128 = true := by decide +kernel

theorem s19_16_896 : G33.spanB (G33.checked g19_16 l19_16) 896 128 = true := by decide +kernel

theorem s19_16_1024 : G33.spanB (G33.checked g19_16 l19_16) 1024 128 = true := by decide +kernel

theorem s19_16_1152 : G33.spanB (G33.checked g19_16 l19_16) 1152 128 = true := by decide +kernel

theorem s19_16_1280 : G33.spanB (G33.checked g19_16 l19_16) 1280 128 = true := by decide +kernel

theorem s19_16_1408 : G33.spanB (G33.checked g19_16 l19_16) 1408 128 = true := by decide +kernel

theorem s19_16_1536 : G33.spanB (G33.checked g19_16 l19_16) 1536 128 = true := by decide +kernel

theorem e19_16 : ∀ j, j < 1664 → G33.checked g19_16 l19_16 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s19_16_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s19_16_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s19_16_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s19_16_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s19_16_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s19_16_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s19_16_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s19_16_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s19_16_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s19_16_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s19_16_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s19_16_1408 (by omega) (by omega)
  exact G33.readSpan s19_16_1536 (by omega) (by omega)

theorem shut19_16 : G33.Shut 11 (19, 16) :=
  G33.finish (G33.packCert g19_16 a19_16 e19_16) (by
    intro t ht
    simp [l19_16] at ht)

def g19_17 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 99053997589⟩,
  ⟨37, 31, 10, 92646592514⟩,
  ⟨61, 11, 9, 955159924716972899⟩,
  ⟨61, 50, 9, 480923568349519750⟩,
  ⟨73, 27, 9, 526495861070182812448⟩,
  ⟨73, 46, 9, 4727213260444483524768⟩,
  ⟨97, 22, 9, 11663419868496300269275219434⟩,
  ⟨97, 75, 9, 61976545553843485344011956227⟩,
  ⟨109, 33, 8, 96351449870478498583225934587464⟩,
  ⟨109, 76, 8, 494393338786247387250052802699648⟩,
  ⟨157, 28, 8, 139912662195107962910052855300657285858180544402⟩,
  ⟨157, 129, 8, 84943676130053509047824630074375896013963094281⟩,
  ⟨181, 19, 8, 1425306250491632052727574493533623825419496433215646168⟩,
  ⟨181, 162, 8, 288109973656052596503399839765753092916960432958286476⟩,
  ⟨193, 81, 8, 6669674757444445778198052142801018145118693867184112282142⟩,
  ⟨193, 112, 8, 3475084949414115652335410206129886181291813247018971825548⟩,
  ⟨229, 107, 7, 513935556828248121572080807362211181417268082217658334435038890038170⟩,
  ⟨229, 122, 7, 242962148488581112649932265351083020580414396715014303639126547784705⟩,
  ⟨241, 64, 7, 124280306249136828489901944952946244934033698410279278580166890205876805⟩,
  ⟨241, 177, 7, 3465327143092507451929944118218505569457499455547816708746862393089428497⟩]

def l19_17 : List (Nat × Nat) := []

theorem a19_17 : (g19_17).all (G33.approved 19 17 11) = true := by decide +kernel

theorem s19_17_0 : G33.spanB (G33.checked g19_17 l19_17) 0 128 = true := by decide +kernel

theorem s19_17_128 : G33.spanB (G33.checked g19_17 l19_17) 128 128 = true := by decide +kernel

theorem s19_17_256 : G33.spanB (G33.checked g19_17 l19_17) 256 128 = true := by decide +kernel

theorem s19_17_384 : G33.spanB (G33.checked g19_17 l19_17) 384 128 = true := by decide +kernel

theorem s19_17_512 : G33.spanB (G33.checked g19_17 l19_17) 512 128 = true := by decide +kernel

theorem s19_17_640 : G33.spanB (G33.checked g19_17 l19_17) 640 128 = true := by decide +kernel

theorem s19_17_768 : G33.spanB (G33.checked g19_17 l19_17) 768 128 = true := by decide +kernel

theorem s19_17_896 : G33.spanB (G33.checked g19_17 l19_17) 896 128 = true := by decide +kernel

theorem s19_17_1024 : G33.spanB (G33.checked g19_17 l19_17) 1024 128 = true := by decide +kernel

theorem s19_17_1152 : G33.spanB (G33.checked g19_17 l19_17) 1152 128 = true := by decide +kernel

theorem s19_17_1280 : G33.spanB (G33.checked g19_17 l19_17) 1280 128 = true := by decide +kernel

theorem s19_17_1408 : G33.spanB (G33.checked g19_17 l19_17) 1408 128 = true := by decide +kernel

theorem s19_17_1536 : G33.spanB (G33.checked g19_17 l19_17) 1536 128 = true := by decide +kernel

theorem e19_17 : ∀ j, j < 1664 → G33.checked g19_17 l19_17 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s19_17_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s19_17_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s19_17_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s19_17_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s19_17_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s19_17_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s19_17_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s19_17_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s19_17_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s19_17_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s19_17_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s19_17_1408 (by omega) (by omega)
  exact G33.readSpan s19_17_1536 (by omega) (by omega)

theorem shut19_17 : G33.Shut 11 (19, 17) :=
  G33.finish (G33.packCert g19_17 a19_17 e19_17) (by
    intro t ht
    simp [l19_17] at ht)

def g19_18 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 40139601664⟩,
  ⟨37, 31, 10, 9742504996⟩,
  ⟨61, 11, 9, 288618383766719267⟩,
  ⟨61, 50, 9, 775161744931950820⟩,
  ⟨73, 27, 9, 5018602448409779529758⟩,
  ⟨73, 46, 9, 2405575522276334126092⟩,
  ⟨97, 22, 9, 1407690537185491805625159889⟩,
  ⟨97, 75, 9, 154123879919147898556244495052⟩,
  ⟨109, 33, 8, 81290585001997024088047758150985⟩,
  ⟨109, 76, 8, 81545745394770704942985676412180⟩,
  ⟨157, 28, 8, 91411108505647680689564044722291894762435856014⟩,
  ⟨157, 129, 8, 23675519729265248195728420868109047428322173405⟩,
  ⟨181, 19, 8, 2390081548926884939676421991822030962138771132126613985⟩,
  ⟨181, 162, 8, 1916944110017549651368249934533729104789167819272340144⟩,
  ⟨193, 81, 8, 7380944566388045136296417004489605161862061729214756391341⟩,
  ⟨193, 112, 8, 801712102682781689760498792791014462517507212690914721861⟩,
  ⟨229, 107, 7, 660547078350057762890158390204842607050389911682920265547294024719116⟩,
  ⟨229, 122, 7, 148545253211160957979482298531344875253024480568246863465845746701312⟩]

def l19_18 : List (Nat × Nat) := []

theorem a19_18 : (g19_18).all (G33.approved 19 18 11) = true := by decide +kernel

theorem s19_18_0 : G33.spanB (G33.checked g19_18 l19_18) 0 128 = true := by decide +kernel

theorem s19_18_128 : G33.spanB (G33.checked g19_18 l19_18) 128 128 = true := by decide +kernel

theorem s19_18_256 : G33.spanB (G33.checked g19_18 l19_18) 256 128 = true := by decide +kernel

theorem s19_18_384 : G33.spanB (G33.checked g19_18 l19_18) 384 128 = true := by decide +kernel

theorem s19_18_512 : G33.spanB (G33.checked g19_18 l19_18) 512 128 = true := by decide +kernel

theorem s19_18_640 : G33.spanB (G33.checked g19_18 l19_18) 640 128 = true := by decide +kernel

theorem s19_18_768 : G33.spanB (G33.checked g19_18 l19_18) 768 128 = true := by decide +kernel

theorem s19_18_896 : G33.spanB (G33.checked g19_18 l19_18) 896 128 = true := by decide +kernel

theorem s19_18_1024 : G33.spanB (G33.checked g19_18 l19_18) 1024 128 = true := by decide +kernel

theorem s19_18_1152 : G33.spanB (G33.checked g19_18 l19_18) 1152 128 = true := by decide +kernel

theorem s19_18_1280 : G33.spanB (G33.checked g19_18 l19_18) 1280 128 = true := by decide +kernel

theorem s19_18_1408 : G33.spanB (G33.checked g19_18 l19_18) 1408 128 = true := by decide +kernel

theorem s19_18_1536 : G33.spanB (G33.checked g19_18 l19_18) 1536 128 = true := by decide +kernel

theorem e19_18 : ∀ j, j < 1664 → G33.checked g19_18 l19_18 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s19_18_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s19_18_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s19_18_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s19_18_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s19_18_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s19_18_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s19_18_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s19_18_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s19_18_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s19_18_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s19_18_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s19_18_1408 (by omega) (by omega)
  exact G33.readSpan s19_18_1536 (by omega) (by omega)

theorem shut19_18 : G33.Shut 11 (19, 18) :=
  G33.finish (G33.packCert g19_18 a19_18 e19_18) (by
    intro t ht
    simp [l19_18] at ht)

def g19_19 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 9742504996⟩,
  ⟨37, 31, 10, 40139601664⟩,
  ⟨61, 11, 9, 1373745221078200328⟩,
  ⟨61, 50, 9, 604617091728933952⟩,
  ⟨73, 27, 9, 1560408641527979714227⟩,
  ⟨73, 46, 9, 60571629494693054529⟩,
  ⟨97, 22, 9, 43511998684271588259557345938⟩,
  ⟨97, 75, 9, 63525885665597530656773505342⟩,
  ⟨109, 33, 8, 155099816367266060234367385600265⟩,
  ⟨109, 76, 8, 53917327995385081034756955817927⟩,
  ⟨157, 28, 8, 145592253497575138398861965976457089051588577380⟩,
  ⟨157, 129, 8, 66814778479341241717239957080096506416845696394⟩,
  ⟨181, 19, 8, 694799460551652340224913043496952186951817142030311480⟩,
  ⟨181, 162, 8, 660458484692645411163809668856069966826165820250415580⟩,
  ⟨193, 81, 8, 7478581233631370002326867529672628725363839248319834792077⟩,
  ⟨193, 112, 8, 1770640437874449466716920389635380870278100174460868896519⟩,
  ⟨229, 107, 7, 117136613561397141654203957484361893245731338609679953767082202972296⟩,
  ⟨229, 122, 7, 735452110659466235698224745833457222861635067902602535250732974670912⟩,
  ⟨241, 64, 7, 1007783658568007405994881424525671175985941932940758452667825984229671945⟩]

def l19_19 : List (Nat × Nat) := []

theorem a19_19 : (g19_19).all (G33.approved 19 19 11) = true := by decide +kernel

theorem s19_19_0 : G33.spanB (G33.checked g19_19 l19_19) 0 128 = true := by decide +kernel

theorem s19_19_128 : G33.spanB (G33.checked g19_19 l19_19) 128 128 = true := by decide +kernel

theorem s19_19_256 : G33.spanB (G33.checked g19_19 l19_19) 256 128 = true := by decide +kernel

theorem s19_19_384 : G33.spanB (G33.checked g19_19 l19_19) 384 128 = true := by decide +kernel

theorem s19_19_512 : G33.spanB (G33.checked g19_19 l19_19) 512 128 = true := by decide +kernel

theorem s19_19_640 : G33.spanB (G33.checked g19_19 l19_19) 640 128 = true := by decide +kernel

theorem s19_19_768 : G33.spanB (G33.checked g19_19 l19_19) 768 128 = true := by decide +kernel

theorem s19_19_896 : G33.spanB (G33.checked g19_19 l19_19) 896 128 = true := by decide +kernel

theorem s19_19_1024 : G33.spanB (G33.checked g19_19 l19_19) 1024 128 = true := by decide +kernel

theorem s19_19_1152 : G33.spanB (G33.checked g19_19 l19_19) 1152 128 = true := by decide +kernel

theorem s19_19_1280 : G33.spanB (G33.checked g19_19 l19_19) 1280 128 = true := by decide +kernel

theorem s19_19_1408 : G33.spanB (G33.checked g19_19 l19_19) 1408 128 = true := by decide +kernel

theorem s19_19_1536 : G33.spanB (G33.checked g19_19 l19_19) 1536 128 = true := by decide +kernel

theorem e19_19 : ∀ j, j < 1664 → G33.checked g19_19 l19_19 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s19_19_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s19_19_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s19_19_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s19_19_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s19_19_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s19_19_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s19_19_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s19_19_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s19_19_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s19_19_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s19_19_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s19_19_1408 (by omega) (by omega)
  exact G33.readSpan s19_19_1536 (by omega) (by omega)

theorem shut19_19 : G33.Shut 11 (19, 19) :=
  G33.finish (G33.packCert g19_19 a19_19 e19_19) (by
    intro t ht
    simp [l19_19] at ht)

def g20_0 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 123621212740⟩,
  ⟨37, 31, 10, 123621212740⟩,
  ⟨61, 11, 9, 669374406688763217⟩,
  ⟨61, 50, 9, 669374406688763217⟩,
  ⟨73, 27, 9, 3579957647053561934384⟩,
  ⟨73, 46, 9, 3579957647053561934384⟩,
  ⟨97, 22, 9, 9904172331765665814202315313⟩,
  ⟨97, 75, 9, 9904172331765665814202315313⟩,
  ⟨109, 33, 8, 96351141808699941631406766622232⟩,
  ⟨109, 76, 8, 96351141808699941631406766622232⟩,
  ⟨157, 28, 8, 3573827643495117860589795175948182314311290452⟩,
  ⟨157, 129, 8, 3573827643495117860589795175948182314311290452⟩,
  ⟨181, 19, 8, 660458484692645411163809668856069966826165820250415580⟩,
  ⟨181, 162, 8, 660458484692645411163809668856069966826165820250415580⟩,
  ⟨193, 81, 8, 3433288755310700582451327878940558926126939936247639187977⟩,
  ⟨193, 112, 8, 3433288755310700582451327878940558926126939936247639187977⟩,
  ⟨229, 107, 7, 647293804205830171850567755340599949339308964717812838967619217344512⟩,
  ⟨229, 122, 7, 647293804205830171850567755340599949339308964717812838967619217344512⟩,
  ⟨241, 64, 7, 251820928798893753152564100562638062307317137734076853632643504095394438⟩,
  ⟨241, 177, 7, 251820928798893753152564100562638062307317137734076853632643504095394438⟩,
  ⟨277, 60, 7, 7885328159240035052720930183168844803133155938384211618100136731812980029010307368⟩]

def l20_0 : List (Nat × Nat) := []

theorem a20_0 : (g20_0).all (G33.approved 20 0 11) = true := by decide +kernel

theorem s20_0_0 : G33.spanB (G33.checked g20_0 l20_0) 0 128 = true := by decide +kernel

theorem s20_0_128 : G33.spanB (G33.checked g20_0 l20_0) 128 128 = true := by decide +kernel

theorem s20_0_256 : G33.spanB (G33.checked g20_0 l20_0) 256 128 = true := by decide +kernel

theorem s20_0_384 : G33.spanB (G33.checked g20_0 l20_0) 384 128 = true := by decide +kernel

theorem s20_0_512 : G33.spanB (G33.checked g20_0 l20_0) 512 128 = true := by decide +kernel

theorem s20_0_640 : G33.spanB (G33.checked g20_0 l20_0) 640 128 = true := by decide +kernel

theorem s20_0_768 : G33.spanB (G33.checked g20_0 l20_0) 768 128 = true := by decide +kernel

theorem s20_0_896 : G33.spanB (G33.checked g20_0 l20_0) 896 128 = true := by decide +kernel

theorem s20_0_1024 : G33.spanB (G33.checked g20_0 l20_0) 1024 128 = true := by decide +kernel

theorem s20_0_1152 : G33.spanB (G33.checked g20_0 l20_0) 1152 128 = true := by decide +kernel

theorem s20_0_1280 : G33.spanB (G33.checked g20_0 l20_0) 1280 128 = true := by decide +kernel

theorem s20_0_1408 : G33.spanB (G33.checked g20_0 l20_0) 1408 128 = true := by decide +kernel

theorem s20_0_1536 : G33.spanB (G33.checked g20_0 l20_0) 1536 128 = true := by decide +kernel

theorem e20_0 : ∀ j, j < 1664 → G33.checked g20_0 l20_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s20_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s20_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s20_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s20_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s20_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s20_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s20_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s20_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s20_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s20_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s20_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s20_0_1408 (by omega) (by omega)
  exact G33.readSpan s20_0_1536 (by omega) (by omega)

theorem shut20_0 : G33.Shut 11 (20, 0) :=
  G33.finish (G33.packCert g20_0 a20_0 e20_0) (by
    intro t ht
    simp [l20_0] at ht)

def g20_1 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 90415661193⟩,
  ⟨37, 31, 10, 19891106433⟩,
  ⟨61, 11, 9, 1160259719500677144⟩,
  ⟨61, 50, 9, 1000934938590421703⟩,
  ⟨73, 27, 9, 87929357781159085078⟩,
  ⟨73, 46, 9, 5017531991240971229513⟩,
  ⟨97, 22, 9, 119483039480790704982183647105⟩,
  ⟨97, 75, 9, 261142373214653776867551298⟩,
  ⟨109, 33, 8, 355160432422227890847272169507146⟩,
  ⟨109, 76, 8, 451284697686327999375553054408742⟩,
  ⟨157, 28, 8, 139525372363633062742953753221887330083244627012⟩,
  ⟨157, 129, 8, 94223858736210832302234038351833786870132726641⟩,
  ⟨181, 19, 8, 1916944110017549651368249934533729104789167819272340144⟩,
  ⟨181, 162, 8, 180536543744806519700983700520703367714032230401641415⟩,
  ⟨193, 81, 8, 6811176506374782928637776781975183337634960630330212155426⟩,
  ⟨193, 112, 8, 3534618845606636358367404294962689549844913594803430703456⟩,
  ⟨229, 107, 7, 489105030967362260707970080881089827363918187048278014314130549921568⟩]

def l20_1 : List (Nat × Nat) := []

theorem a20_1 : (g20_1).all (G33.approved 20 1 11) = true := by decide +kernel

theorem s20_1_0 : G33.spanB (G33.checked g20_1 l20_1) 0 128 = true := by decide +kernel

theorem s20_1_128 : G33.spanB (G33.checked g20_1 l20_1) 128 128 = true := by decide +kernel

theorem s20_1_256 : G33.spanB (G33.checked g20_1 l20_1) 256 128 = true := by decide +kernel

theorem s20_1_384 : G33.spanB (G33.checked g20_1 l20_1) 384 128 = true := by decide +kernel

theorem s20_1_512 : G33.spanB (G33.checked g20_1 l20_1) 512 128 = true := by decide +kernel

theorem s20_1_640 : G33.spanB (G33.checked g20_1 l20_1) 640 128 = true := by decide +kernel

theorem s20_1_768 : G33.spanB (G33.checked g20_1 l20_1) 768 128 = true := by decide +kernel

theorem s20_1_896 : G33.spanB (G33.checked g20_1 l20_1) 896 128 = true := by decide +kernel

theorem s20_1_1024 : G33.spanB (G33.checked g20_1 l20_1) 1024 128 = true := by decide +kernel

theorem s20_1_1152 : G33.spanB (G33.checked g20_1 l20_1) 1152 128 = true := by decide +kernel

theorem s20_1_1280 : G33.spanB (G33.checked g20_1 l20_1) 1280 128 = true := by decide +kernel

theorem s20_1_1408 : G33.spanB (G33.checked g20_1 l20_1) 1408 128 = true := by decide +kernel

theorem s20_1_1536 : G33.spanB (G33.checked g20_1 l20_1) 1536 128 = true := by decide +kernel

theorem e20_1 : ∀ j, j < 1664 → G33.checked g20_1 l20_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s20_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s20_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s20_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s20_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s20_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s20_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s20_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s20_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s20_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s20_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s20_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s20_1_1408 (by omega) (by omega)
  exact G33.readSpan s20_1_1536 (by omega) (by omega)

theorem shut20_1 : G33.Shut 11 (20, 1) :=
  G33.finish (G33.packCert g20_1 a20_1 e20_1) (by
    intro t ht
    simp [l20_1] at ht)

end QEG

import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 30+9i, 30+10i, 30+11i, 30+12i, 30+13i, 30+14i, 30+15i, 30+16i, 30+17i, 30+18i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g30_9 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 99053997589⟩,
  ⟨37, 31, 10, 52078859674⟩,
  ⟨61, 11, 9, 38299706551699844⟩,
  ⟨61, 50, 9, 1193457612507842957⟩,
  ⟨73, 27, 9, 2827013329070809191136⟩,
  ⟨73, 46, 9, 8860788656999711883298⟩,
  ⟨97, 22, 9, 27859888209735410785096304649⟩,
  ⟨97, 75, 9, 124032571703676795661244776500⟩,
  ⟨109, 33, 8, 529894126590076699003748065411351⟩,
  ⟨109, 76, 8, 123499867617806487766967459545154⟩,
  ⟨157, 28, 8, 124261890590452669514548366519491846494010485937⟩,
  ⟨157, 129, 8, 91369028157276952060221222706845946505831828481⟩,
  ⟨181, 19, 8, 660458484692645411163809668856069966826165820250415580⟩,
  ⟨181, 162, 8, 440520138624274294130209803831965941829581617350449425⟩,
  ⟨193, 81, 8, 541798284057908554117654925710669428966020250357580906599⟩,
  ⟨193, 112, 8, 768272828934573505858145617370652124589276702792607190566⟩]

def l30_9 : List (Nat × Nat) := []

theorem a30_9 : (g30_9).all (G33.approved 30 9 11) = true := by decide +kernel

theorem s30_9_0 : G33.spanB (G33.checked g30_9 l30_9) 0 128 = true := by decide +kernel

theorem s30_9_128 : G33.spanB (G33.checked g30_9 l30_9) 128 128 = true := by decide +kernel

theorem s30_9_256 : G33.spanB (G33.checked g30_9 l30_9) 256 128 = true := by decide +kernel

theorem s30_9_384 : G33.spanB (G33.checked g30_9 l30_9) 384 128 = true := by decide +kernel

theorem s30_9_512 : G33.spanB (G33.checked g30_9 l30_9) 512 128 = true := by decide +kernel

theorem s30_9_640 : G33.spanB (G33.checked g30_9 l30_9) 640 128 = true := by decide +kernel

theorem s30_9_768 : G33.spanB (G33.checked g30_9 l30_9) 768 128 = true := by decide +kernel

theorem s30_9_896 : G33.spanB (G33.checked g30_9 l30_9) 896 128 = true := by decide +kernel

theorem s30_9_1024 : G33.spanB (G33.checked g30_9 l30_9) 1024 128 = true := by decide +kernel

theorem s30_9_1152 : G33.spanB (G33.checked g30_9 l30_9) 1152 128 = true := by decide +kernel

theorem s30_9_1280 : G33.spanB (G33.checked g30_9 l30_9) 1280 128 = true := by decide +kernel

theorem s30_9_1408 : G33.spanB (G33.checked g30_9 l30_9) 1408 128 = true := by decide +kernel

theorem s30_9_1536 : G33.spanB (G33.checked g30_9 l30_9) 1536 128 = true := by decide +kernel

theorem e30_9 : ∀ j, j < 1664 → G33.checked g30_9 l30_9 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s30_9_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s30_9_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s30_9_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s30_9_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s30_9_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s30_9_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s30_9_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s30_9_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s30_9_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s30_9_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s30_9_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s30_9_1408 (by omega) (by omega)
  exact G33.readSpan s30_9_1536 (by omega) (by omega)

theorem shut30_9 : G33.Shut 11 (30, 9) :=
  G33.finish (G33.packCert g30_9 a30_9 e30_9) (by
    intro t ht
    simp [l30_9] at ht)

def g30_10 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 40139601664⟩,
  ⟨37, 31, 10, 13043770690⟩,
  ⟨61, 11, 9, 1662539082713792282⟩,
  ⟨61, 50, 9, 1312208762290969896⟩,
  ⟨73, 27, 9, 5405527654548002844419⟩,
  ⟨73, 46, 9, 5710465953238689752233⟩,
  ⟨97, 22, 9, 23095471614564292570321533980⟩,
  ⟨97, 75, 9, 16540569887190709953213047124⟩,
  ⟨109, 33, 8, 578049364083911042617880516756371⟩,
  ⟨109, 76, 8, 490633186908719840535977849264373⟩,
  ⟨157, 28, 8, 7671697683772651953031208211191619991277011201⟩,
  ⟨157, 129, 8, 7151518743067414080748117942457207133752035137⟩,
  ⟨181, 19, 8, 1916944110017549651368249934533729104789167819272340144⟩,
  ⟨181, 162, 8, 6151463832858578950041964164737853888053313348312230⟩,
  ⟨193, 81, 8, 2520578293332768275256483617771377409939372339336064282925⟩,
  ⟨193, 112, 8, 5308661196942310149702319988624384299591587488759710223011⟩,
  ⟨229, 107, 7, 27539534749609374829065986241057400791554317796869400558000811036960⟩,
  ⟨229, 122, 7, 27026134284436281312839819836705862092970322874016438547524907971880⟩,
  ⟨241, 64, 7, 2836618772295295526093093158334648135367404642490250155811930549224306186⟩,
  ⟨241, 177, 7, 1680747805324902325497924291326305787496982645600703460230119045699012102⟩,
  ⟨277, 60, 7, 36531046318309781672119653356582091407282843890595130626681251083852527590132826945⟩,
  ⟨277, 217, 7, 64267161092983594264643918544024712193539956338655560026777738290939001388373397649⟩]

def l30_10 : List (Nat × Nat) := []

theorem a30_10 : (g30_10).all (G33.approved 30 10 11) = true := by decide +kernel

theorem s30_10_0 : G33.spanB (G33.checked g30_10 l30_10) 0 128 = true := by decide +kernel

theorem s30_10_128 : G33.spanB (G33.checked g30_10 l30_10) 128 128 = true := by decide +kernel

theorem s30_10_256 : G33.spanB (G33.checked g30_10 l30_10) 256 128 = true := by decide +kernel

theorem s30_10_384 : G33.spanB (G33.checked g30_10 l30_10) 384 128 = true := by decide +kernel

theorem s30_10_512 : G33.spanB (G33.checked g30_10 l30_10) 512 128 = true := by decide +kernel

theorem s30_10_640 : G33.spanB (G33.checked g30_10 l30_10) 640 128 = true := by decide +kernel

theorem s30_10_768 : G33.spanB (G33.checked g30_10 l30_10) 768 128 = true := by decide +kernel

theorem s30_10_896 : G33.spanB (G33.checked g30_10 l30_10) 896 128 = true := by decide +kernel

theorem s30_10_1024 : G33.spanB (G33.checked g30_10 l30_10) 1024 128 = true := by decide +kernel

theorem s30_10_1152 : G33.spanB (G33.checked g30_10 l30_10) 1152 128 = true := by decide +kernel

theorem s30_10_1280 : G33.spanB (G33.checked g30_10 l30_10) 1280 128 = true := by decide +kernel

theorem s30_10_1408 : G33.spanB (G33.checked g30_10 l30_10) 1408 128 = true := by decide +kernel

theorem s30_10_1536 : G33.spanB (G33.checked g30_10 l30_10) 1536 128 = true := by decide +kernel

theorem e30_10 : ∀ j, j < 1664 → G33.checked g30_10 l30_10 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s30_10_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s30_10_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s30_10_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s30_10_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s30_10_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s30_10_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s30_10_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s30_10_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s30_10_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s30_10_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s30_10_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s30_10_1408 (by omega) (by omega)
  exact G33.readSpan s30_10_1536 (by omega) (by omega)

theorem shut30_10 : G33.Shut 11 (30, 10) :=
  G33.finish (G33.packCert g30_10 a30_10 e30_10) (by
    intro t ht
    simp [l30_10] at ht)

def g30_11 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 9742504996⟩,
  ⟨37, 31, 10, 9848526983⟩,
  ⟨61, 11, 9, 1935033886583836892⟩,
  ⟨61, 50, 9, 1160259719500677144⟩,
  ⟨73, 27, 9, 6826606703815942367232⟩,
  ⟨73, 46, 9, 38066720688013438224⟩,
  ⟨97, 22, 9, 93477966942722785361774511201⟩,
  ⟨97, 75, 9, 7740642303652554564063759637⟩,
  ⟨109, 33, 8, 20158884132999307469591362609249⟩,
  ⟨109, 76, 8, 397979161447889630890724368319836⟩,
  ⟨157, 28, 8, 139912662195107962910052855300657285858180544402⟩,
  ⟨157, 129, 8, 1438421915385816786854579323326114206690306116⟩,
  ⟨181, 19, 8, 288109973656052596503399839765753092916960432958286476⟩,
  ⟨181, 162, 8, 230685371282242289093911900229268861721979977616991310⟩,
  ⟨193, 81, 8, 846477127991241972492447079224448819082793573590184935924⟩,
  ⟨193, 112, 8, 8003252616260083938437277996488516459415358028175700754437⟩,
  ⟨229, 107, 7, 580096510555541393949496733964895051364352704517047559318204113359498⟩]

def l30_11 : List (Nat × Nat) := []

theorem a30_11 : (g30_11).all (G33.approved 30 11 11) = true := by decide +kernel

theorem s30_11_0 : G33.spanB (G33.checked g30_11 l30_11) 0 128 = true := by decide +kernel

theorem s30_11_128 : G33.spanB (G33.checked g30_11 l30_11) 128 128 = true := by decide +kernel

theorem s30_11_256 : G33.spanB (G33.checked g30_11 l30_11) 256 128 = true := by decide +kernel

theorem s30_11_384 : G33.spanB (G33.checked g30_11 l30_11) 384 128 = true := by decide +kernel

theorem s30_11_512 : G33.spanB (G33.checked g30_11 l30_11) 512 128 = true := by decide +kernel

theorem s30_11_640 : G33.spanB (G33.checked g30_11 l30_11) 640 128 = true := by decide +kernel

theorem s30_11_768 : G33.spanB (G33.checked g30_11 l30_11) 768 128 = true := by decide +kernel

theorem s30_11_896 : G33.spanB (G33.checked g30_11 l30_11) 896 128 = true := by decide +kernel

theorem s30_11_1024 : G33.spanB (G33.checked g30_11 l30_11) 1024 128 = true := by decide +kernel

theorem s30_11_1152 : G33.spanB (G33.checked g30_11 l30_11) 1152 128 = true := by decide +kernel

theorem s30_11_1280 : G33.spanB (G33.checked g30_11 l30_11) 1280 128 = true := by decide +kernel

theorem s30_11_1408 : G33.spanB (G33.checked g30_11 l30_11) 1408 128 = true := by decide +kernel

theorem s30_11_1536 : G33.spanB (G33.checked g30_11 l30_11) 1536 128 = true := by decide +kernel

theorem e30_11 : ∀ j, j < 1664 → G33.checked g30_11 l30_11 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s30_11_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s30_11_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s30_11_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s30_11_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s30_11_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s30_11_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s30_11_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s30_11_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s30_11_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s30_11_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s30_11_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s30_11_1408 (by omega) (by omega)
  exact G33.readSpan s30_11_1536 (by omega) (by omega)

theorem shut30_11 : G33.Shut 11 (30, 11) :=
  G33.finish (G33.packCert g30_11 a30_11 e30_11) (by
    intro t ht
    simp [l30_11] at ht)

def g30_12 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 92646592514⟩,
  ⟨37, 31, 10, 77319957208⟩,
  ⟨61, 11, 9, 921013671251281606⟩,
  ⟨61, 50, 9, 669374406688763217⟩,
  ⟨73, 27, 9, 1296701423000696435908⟩,
  ⟨73, 46, 9, 4727213260444483524768⟩,
  ⟨97, 22, 9, 16596799681247298847411634304⟩,
  ⟨97, 75, 9, 79800046049467778137407386132⟩,
  ⟨109, 33, 8, 348736702265949089667020365324992⟩,
  ⟨109, 76, 8, 270488834809631834163268087287172⟩,
  ⟨157, 28, 8, 91411108505647680689564044722291894762435856014⟩,
  ⟨157, 129, 8, 21199671787134511890660792121362349910261309507⟩,
  ⟨181, 19, 8, 2924717492003509746982350365457477436728738222539416860⟩,
  ⟨181, 162, 8, 1200744334068912174268369241493704485735438863477934480⟩,
  ⟨193, 81, 8, 4735803821543852518026164792083726434666470991305862972674⟩,
  ⟨193, 112, 8, 2241095542755659582065314616306997790063776593246754184259⟩,
  ⟨229, 107, 7, 95442977972096460423816345561154966124573409849823224735707014273301⟩,
  ⟨229, 122, 7, 221261125939727842371273514976392224477928079072184081697911960799707⟩,
  ⟨241, 64, 7, 1602078575808002777005580288698599733717028989489552632569734430264493068⟩,
  ⟨241, 177, 7, 3029166319540032919054777527054470963442379989641155432435591265600407760⟩]

def l30_12 : List (Nat × Nat) := []

theorem a30_12 : (g30_12).all (G33.approved 30 12 11) = true := by decide +kernel

theorem s30_12_0 : G33.spanB (G33.checked g30_12 l30_12) 0 128 = true := by decide +kernel

theorem s30_12_128 : G33.spanB (G33.checked g30_12 l30_12) 128 128 = true := by decide +kernel

theorem s30_12_256 : G33.spanB (G33.checked g30_12 l30_12) 256 128 = true := by decide +kernel

theorem s30_12_384 : G33.spanB (G33.checked g30_12 l30_12) 384 128 = true := by decide +kernel

theorem s30_12_512 : G33.spanB (G33.checked g30_12 l30_12) 512 128 = true := by decide +kernel

theorem s30_12_640 : G33.spanB (G33.checked g30_12 l30_12) 640 128 = true := by decide +kernel

theorem s30_12_768 : G33.spanB (G33.checked g30_12 l30_12) 768 128 = true := by decide +kernel

theorem s30_12_896 : G33.spanB (G33.checked g30_12 l30_12) 896 128 = true := by decide +kernel

theorem s30_12_1024 : G33.spanB (G33.checked g30_12 l30_12) 1024 128 = true := by decide +kernel

theorem s30_12_1152 : G33.spanB (G33.checked g30_12 l30_12) 1152 128 = true := by decide +kernel

theorem s30_12_1280 : G33.spanB (G33.checked g30_12 l30_12) 1280 128 = true := by decide +kernel

theorem s30_12_1408 : G33.spanB (G33.checked g30_12 l30_12) 1408 128 = true := by decide +kernel

theorem s30_12_1536 : G33.spanB (G33.checked g30_12 l30_12) 1536 128 = true := by decide +kernel

theorem e30_12 : ∀ j, j < 1664 → G33.checked g30_12 l30_12 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s30_12_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s30_12_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s30_12_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s30_12_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s30_12_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s30_12_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s30_12_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s30_12_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s30_12_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s30_12_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s30_12_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s30_12_1408 (by omega) (by omega)
  exact G33.readSpan s30_12_1536 (by omega) (by omega)

theorem shut30_12 : G33.Shut 11 (30, 12) :=
  G33.finish (G33.packCert g30_12 a30_12 e30_12) (by
    intro t ht
    simp [l30_12] at ht)

def g30_13 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 73358778790⟩,
  ⟨37, 31, 10, 90415661193⟩,
  ⟨61, 11, 9, 38299293966401668⟩,
  ⟨61, 50, 9, 1000934938590421703⟩,
  ⟨73, 27, 9, 11309735114307971424⟩,
  ⟨73, 46, 9, 2405575522276334126092⟩,
  ⟨97, 22, 9, 35049380573128481008218290248⟩,
  ⟨97, 75, 9, 12392103946405933399121402696⟩,
  ⟨109, 33, 8, 412522483768480279127951012797665⟩,
  ⟨109, 76, 8, 81867544214124593263320411220676⟩,
  ⟨157, 28, 8, 145592253497575138398861965976457089051588577380⟩,
  ⟨157, 129, 8, 60571786287861061140077015304447702812923560256⟩,
  ⟨181, 19, 8, 881736928058376413313606277782890782603012830373630020⟩,
  ⟨181, 162, 8, 892312705749142591806833340563600405193515026905043969⟩,
  ⟨193, 81, 8, 2208493821236216854274588704261555292904927079074136657924⟩,
  ⟨193, 112, 8, 276358340285212857102175375908041801963690698348133744906⟩,
  ⟨229, 107, 7, 735452110659466235698224745833457222861635067902602535250732974670912⟩,
  ⟨229, 122, 7, 6852206746528340846284445383659033681151348873775576728269425306377⟩,
  ⟨241, 64, 7, 886139969399426417141195247066747493470392184988924262046046968940597381⟩]

def l30_13 : List (Nat × Nat) := []

theorem a30_13 : (g30_13).all (G33.approved 30 13 11) = true := by decide +kernel

theorem s30_13_0 : G33.spanB (G33.checked g30_13 l30_13) 0 128 = true := by decide +kernel

theorem s30_13_128 : G33.spanB (G33.checked g30_13 l30_13) 128 128 = true := by decide +kernel

theorem s30_13_256 : G33.spanB (G33.checked g30_13 l30_13) 256 128 = true := by decide +kernel

theorem s30_13_384 : G33.spanB (G33.checked g30_13 l30_13) 384 128 = true := by decide +kernel

theorem s30_13_512 : G33.spanB (G33.checked g30_13 l30_13) 512 128 = true := by decide +kernel

theorem s30_13_640 : G33.spanB (G33.checked g30_13 l30_13) 640 128 = true := by decide +kernel

theorem s30_13_768 : G33.spanB (G33.checked g30_13 l30_13) 768 128 = true := by decide +kernel

theorem s30_13_896 : G33.spanB (G33.checked g30_13 l30_13) 896 128 = true := by decide +kernel

theorem s30_13_1024 : G33.spanB (G33.checked g30_13 l30_13) 1024 128 = true := by decide +kernel

theorem s30_13_1152 : G33.spanB (G33.checked g30_13 l30_13) 1152 128 = true := by decide +kernel

theorem s30_13_1280 : G33.spanB (G33.checked g30_13 l30_13) 1280 128 = true := by decide +kernel

theorem s30_13_1408 : G33.spanB (G33.checked g30_13 l30_13) 1408 128 = true := by decide +kernel

theorem s30_13_1536 : G33.spanB (G33.checked g30_13 l30_13) 1536 128 = true := by decide +kernel

theorem e30_13 : ∀ j, j < 1664 → G33.checked g30_13 l30_13 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s30_13_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s30_13_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s30_13_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s30_13_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s30_13_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s30_13_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s30_13_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s30_13_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s30_13_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s30_13_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s30_13_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s30_13_1408 (by omega) (by omega)
  exact G33.readSpan s30_13_1536 (by omega) (by omega)

theorem shut30_13 : G33.Shut 11 (30, 13) :=
  G33.finish (G33.packCert g30_13 a30_13 e30_13) (by
    intro t ht
    simp [l30_13] at ht)

def g30_14 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 109003164194⟩,
  ⟨37, 31, 10, 123621212740⟩,
  ⟨61, 11, 9, 882714377284879939⟩,
  ⟨61, 50, 9, 1762044358076399688⟩,
  ⟨73, 27, 9, 1411248103568632422181⟩,
  ⟨73, 46, 9, 60571629494693054529⟩,
  ⟨97, 22, 9, 79315319644837829467618476325⟩,
  ⟨97, 75, 9, 40571903547513000413546053908⟩,
  ⟨109, 33, 8, 418649968486022692532834208370786⟩,
  ⟨109, 76, 8, 204211217647823240795691923567627⟩,
  ⟨157, 28, 8, 24101838073648755631836070427167038994877939271⟩,
  ⟨157, 129, 8, 48761332088786966511012828653811639152250471302⟩,
  ⟨181, 19, 8, 781342274426544093282793141839711239375363514800671810⟩,
  ⟨181, 162, 8, 354837681673794951600918664946613326939187006104156488⟩,
  ⟨193, 81, 8, 1002301545606145455651693132417735695869604662917448664642⟩,
  ⟨193, 112, 8, 4174231846960473948453543516639639825914012515814518905446⟩,
  ⟨229, 107, 7, 148545253211160957979482298531344875253024480568246863465845746701312⟩,
  ⟨229, 122, 7, 169633450663831199710535299101991151805021298221208494115384990938672⟩,
  ⟨241, 64, 7, 883553974938250084978054548317462358276046788076272868511295314766300164⟩]

def l30_14 : List (Nat × Nat) := []

theorem a30_14 : (g30_14).all (G33.approved 30 14 11) = true := by decide +kernel

theorem s30_14_0 : G33.spanB (G33.checked g30_14 l30_14) 0 128 = true := by decide +kernel

theorem s30_14_128 : G33.spanB (G33.checked g30_14 l30_14) 128 128 = true := by decide +kernel

theorem s30_14_256 : G33.spanB (G33.checked g30_14 l30_14) 256 128 = true := by decide +kernel

theorem s30_14_384 : G33.spanB (G33.checked g30_14 l30_14) 384 128 = true := by decide +kernel

theorem s30_14_512 : G33.spanB (G33.checked g30_14 l30_14) 512 128 = true := by decide +kernel

theorem s30_14_640 : G33.spanB (G33.checked g30_14 l30_14) 640 128 = true := by decide +kernel

theorem s30_14_768 : G33.spanB (G33.checked g30_14 l30_14) 768 128 = true := by decide +kernel

theorem s30_14_896 : G33.spanB (G33.checked g30_14 l30_14) 896 128 = true := by decide +kernel

theorem s30_14_1024 : G33.spanB (G33.checked g30_14 l30_14) 1024 128 = true := by decide +kernel

theorem s30_14_1152 : G33.spanB (G33.checked g30_14 l30_14) 1152 128 = true := by decide +kernel

theorem s30_14_1280 : G33.spanB (G33.checked g30_14 l30_14) 1280 128 = true := by decide +kernel

theorem s30_14_1408 : G33.spanB (G33.checked g30_14 l30_14) 1408 128 = true := by decide +kernel

theorem s30_14_1536 : G33.spanB (G33.checked g30_14 l30_14) 1536 128 = true := by decide +kernel

theorem e30_14 : ∀ j, j < 1664 → G33.checked g30_14 l30_14 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s30_14_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s30_14_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s30_14_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s30_14_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s30_14_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s30_14_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s30_14_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s30_14_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s30_14_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s30_14_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s30_14_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s30_14_1408 (by omega) (by omega)
  exact G33.readSpan s30_14_1536 (by omega) (by omega)

theorem shut30_14 : G33.Shut 11 (30, 14) :=
  G33.finish (G33.packCert g30_14 a30_14 e30_14) (by
    intro t ht
    simp [l30_14] at ht)

def g30_15 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 68766995050⟩,
  ⟨37, 31, 10, 19891106433⟩,
  ⟨61, 11, 9, 950596522229808⟩,
  ⟨61, 50, 9, 217268926794037552⟩,
  ⟨73, 27, 9, 2658639180022775181469⟩,
  ⟨73, 46, 9, 2068636702444840593927⟩,
  ⟨97, 22, 9, 120985367535822317944806848523⟩,
  ⟨97, 75, 9, 87197789986168170004896559796⟩,
  ⟨109, 33, 8, 123608119730747906220096810254536⟩,
  ⟨109, 76, 8, 276413441998823216785268488537662⟩,
  ⟨157, 28, 8, 113657264293258176742296143962929966058993844240⟩,
  ⟨157, 129, 8, 87129015453934372932865577479251519151399060228⟩,
  ⟨181, 19, 8, 107774007800580267613541503106605767355973159321075938⟩,
  ⟨181, 162, 8, 178984607986240860841433400562558272608413539779468069⟩,
  ⟨193, 81, 8, 819415953342193991267431132698788734856868609345651966529⟩,
  ⟨193, 112, 8, 3250450894832917822237885447861523466068382073291394270469⟩,
  ⟨229, 107, 7, 242962148488581112649932265351083020580414396715014303639126547784705⟩]

def l30_15 : List (Nat × Nat) := []

theorem a30_15 : (g30_15).all (G33.approved 30 15 11) = true := by decide +kernel

theorem s30_15_0 : G33.spanB (G33.checked g30_15 l30_15) 0 128 = true := by decide +kernel

theorem s30_15_128 : G33.spanB (G33.checked g30_15 l30_15) 128 128 = true := by decide +kernel

theorem s30_15_256 : G33.spanB (G33.checked g30_15 l30_15) 256 128 = true := by decide +kernel

theorem s30_15_384 : G33.spanB (G33.checked g30_15 l30_15) 384 128 = true := by decide +kernel

theorem s30_15_512 : G33.spanB (G33.checked g30_15 l30_15) 512 128 = true := by decide +kernel

theorem s30_15_640 : G33.spanB (G33.checked g30_15 l30_15) 640 128 = true := by decide +kernel

theorem s30_15_768 : G33.spanB (G33.checked g30_15 l30_15) 768 128 = true := by decide +kernel

theorem s30_15_896 : G33.spanB (G33.checked g30_15 l30_15) 896 128 = true := by decide +kernel

theorem s30_15_1024 : G33.spanB (G33.checked g30_15 l30_15) 1024 128 = true := by decide +kernel

theorem s30_15_1152 : G33.spanB (G33.checked g30_15 l30_15) 1152 128 = true := by decide +kernel

theorem s30_15_1280 : G33.spanB (G33.checked g30_15 l30_15) 1280 128 = true := by decide +kernel

theorem s30_15_1408 : G33.spanB (G33.checked g30_15 l30_15) 1408 128 = true := by decide +kernel

theorem s30_15_1536 : G33.spanB (G33.checked g30_15 l30_15) 1536 128 = true := by decide +kernel

theorem e30_15 : ∀ j, j < 1664 → G33.checked g30_15 l30_15 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s30_15_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s30_15_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s30_15_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s30_15_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s30_15_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s30_15_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s30_15_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s30_15_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s30_15_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s30_15_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s30_15_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s30_15_1408 (by omega) (by omega)
  exact G33.readSpan s30_15_1536 (by omega) (by omega)

theorem shut30_15 : G33.Shut 11 (30, 15) :=
  G33.finish (G33.packCert g30_15 a30_15 e30_15) (by
    intro t ht
    simp [l30_15] at ht)

def g30_16 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 38836324496⟩,
  ⟨37, 31, 10, 6189514833⟩,
  ⟨61, 11, 9, 955159924716972899⟩,
  ⟨61, 50, 9, 541141263267657367⟩,
  ⟨73, 27, 9, 2071387388616267469833⟩,
  ⟨73, 46, 9, 215192750293779493250⟩,
  ⟨97, 22, 9, 11535575195864282903063429448⟩,
  ⟨97, 75, 9, 119229484815911279796104505620⟩,
  ⟨109, 33, 8, 507080199585290615445975003562138⟩,
  ⟨109, 76, 8, 71052305476728445900742673697280⟩,
  ⟨157, 28, 8, 11685957994303785874230848384937286891078356001⟩,
  ⟨157, 129, 8, 11426388526916884067964526383619942423681329508⟩,
  ⟨181, 19, 8, 74961025027966765446975289184066486488545996538545440⟩,
  ⟨181, 162, 8, 768522976431734922755032553984910986803782823046106656⟩,
  ⟨193, 81, 8, 418996478049347796411907387220043108370208443974161728576⟩,
  ⟨193, 112, 8, 151393844935268358995283470807033075396559343646140533040⟩,
  ⟨229, 107, 7, 482083515254383136651038824451114776858748206373295339354768389196946⟩,
  ⟨229, 122, 7, 347125382849879959449895556597169934922446982621097389404495682765648⟩]

def l30_16 : List (Nat × Nat) := []

theorem a30_16 : (g30_16).all (G33.approved 30 16 11) = true := by decide +kernel

theorem s30_16_0 : G33.spanB (G33.checked g30_16 l30_16) 0 128 = true := by decide +kernel

theorem s30_16_128 : G33.spanB (G33.checked g30_16 l30_16) 128 128 = true := by decide +kernel

theorem s30_16_256 : G33.spanB (G33.checked g30_16 l30_16) 256 128 = true := by decide +kernel

theorem s30_16_384 : G33.spanB (G33.checked g30_16 l30_16) 384 128 = true := by decide +kernel

theorem s30_16_512 : G33.spanB (G33.checked g30_16 l30_16) 512 128 = true := by decide +kernel

theorem s30_16_640 : G33.spanB (G33.checked g30_16 l30_16) 640 128 = true := by decide +kernel

theorem s30_16_768 : G33.spanB (G33.checked g30_16 l30_16) 768 128 = true := by decide +kernel

theorem s30_16_896 : G33.spanB (G33.checked g30_16 l30_16) 896 128 = true := by decide +kernel

theorem s30_16_1024 : G33.spanB (G33.checked g30_16 l30_16) 1024 128 = true := by decide +kernel

theorem s30_16_1152 : G33.spanB (G33.checked g30_16 l30_16) 1152 128 = true := by decide +kernel

theorem s30_16_1280 : G33.spanB (G33.checked g30_16 l30_16) 1280 128 = true := by decide +kernel

theorem s30_16_1408 : G33.spanB (G33.checked g30_16 l30_16) 1408 128 = true := by decide +kernel

theorem s30_16_1536 : G33.spanB (G33.checked g30_16 l30_16) 1536 128 = true := by decide +kernel

theorem e30_16 : ∀ j, j < 1664 → G33.checked g30_16 l30_16 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s30_16_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s30_16_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s30_16_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s30_16_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s30_16_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s30_16_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s30_16_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s30_16_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s30_16_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s30_16_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s30_16_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s30_16_1408 (by omega) (by omega)
  exact G33.readSpan s30_16_1536 (by omega) (by omega)

theorem shut30_16 : G33.Shut 11 (30, 16) :=
  G33.finish (G33.packCert g30_16 a30_16 e30_16) (by
    intro t ht
    simp [l30_16] at ht)

def g30_17 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 996165284⟩,
  ⟨37, 31, 10, 112495597832⟩,
  ⟨61, 11, 9, 288618383766719267⟩,
  ⟨61, 50, 9, 1492383756749522590⟩,
  ⟨73, 27, 9, 120606546741086521527⟩,
  ⟨73, 46, 9, 7638467513223500274515⟩,
  ⟨97, 22, 9, 1559541798184799316178179944⟩,
  ⟨97, 75, 9, 105393097838348297599987620200⟩,
  ⟨109, 33, 8, 53917327995385081034756955817927⟩,
  ⟨109, 76, 8, 447813113775751045174121944125826⟩,
  ⟨157, 28, 8, 34361209341847682697703571090245265348172481838⟩,
  ⟨157, 129, 8, 127565984992402549878171801575978043229512370436⟩,
  ⟨181, 19, 8, 290343030041830032984423472806100675930592654721163272⟩,
  ⟨181, 162, 8, 1704918087480684512088231073406245839062543577289737472⟩,
  ⟨193, 81, 8, 804946750368579222070544099566061379721744791463375799298⟩,
  ⟨193, 112, 8, 10258011838641101270876565592996926824643557295053442002978⟩,
  ⟨229, 107, 7, 15753303972547362058222728405750674079891380309504048710061845528699⟩,
  ⟨229, 122, 7, 117723628843936330756241702345125419659619772245222542594023437303857⟩]

def l30_17 : List (Nat × Nat) := []

theorem a30_17 : (g30_17).all (G33.approved 30 17 11) = true := by decide +kernel

theorem s30_17_0 : G33.spanB (G33.checked g30_17 l30_17) 0 128 = true := by decide +kernel

theorem s30_17_128 : G33.spanB (G33.checked g30_17 l30_17) 128 128 = true := by decide +kernel

theorem s30_17_256 : G33.spanB (G33.checked g30_17 l30_17) 256 128 = true := by decide +kernel

theorem s30_17_384 : G33.spanB (G33.checked g30_17 l30_17) 384 128 = true := by decide +kernel

theorem s30_17_512 : G33.spanB (G33.checked g30_17 l30_17) 512 128 = true := by decide +kernel

theorem s30_17_640 : G33.spanB (G33.checked g30_17 l30_17) 640 128 = true := by decide +kernel

theorem s30_17_768 : G33.spanB (G33.checked g30_17 l30_17) 768 128 = true := by decide +kernel

theorem s30_17_896 : G33.spanB (G33.checked g30_17 l30_17) 896 128 = true := by decide +kernel

theorem s30_17_1024 : G33.spanB (G33.checked g30_17 l30_17) 1024 128 = true := by decide +kernel

theorem s30_17_1152 : G33.spanB (G33.checked g30_17 l30_17) 1152 128 = true := by decide +kernel

theorem s30_17_1280 : G33.spanB (G33.checked g30_17 l30_17) 1280 128 = true := by decide +kernel

theorem s30_17_1408 : G33.spanB (G33.checked g30_17 l30_17) 1408 128 = true := by decide +kernel

theorem s30_17_1536 : G33.spanB (G33.checked g30_17 l30_17) 1536 128 = true := by decide +kernel

theorem e30_17 : ∀ j, j < 1664 → G33.checked g30_17 l30_17 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s30_17_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s30_17_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s30_17_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s30_17_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s30_17_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s30_17_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s30_17_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s30_17_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s30_17_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s30_17_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s30_17_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s30_17_1408 (by omega) (by omega)
  exact G33.readSpan s30_17_1536 (by omega) (by omega)

theorem shut30_17 : G33.Shut 11 (30, 17) :=
  G33.finish (G33.packCert g30_17 a30_17 e30_17) (by
    intro t ht
    simp [l30_17] at ht)

def g30_18 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 43420090939⟩,
  ⟨37, 31, 10, 51666259040⟩,
  ⟨61, 11, 9, 1373745221078200328⟩,
  ⟨61, 50, 9, 480923568349519750⟩,
  ⟨73, 27, 9, 2704211633350644011086⟩,
  ⟨73, 46, 9, 3793690925656793210940⟩,
  ⟨97, 22, 9, 40869362154748009321844787276⟩,
  ⟨97, 75, 9, 25099004005659299691764211713⟩,
  ⟨109, 33, 8, 81545745394770704942985676412180⟩,
  ⟨109, 76, 8, 182543594197622043440820194031671⟩,
  ⟨157, 28, 8, 1439584970372340697326680165250308280678257546⟩,
  ⟨157, 129, 8, 2991492519301274278415580819357284378662822080⟩,
  ⟨181, 19, 8, 1582630938729250064586407286402909128971770998454027010⟩,
  ⟨181, 162, 8, 149713120750778638662306166306292272724945635540734338⟩,
  ⟨193, 81, 8, 6289510280054445992654495963646191129692885550983907683344⟩,
  ⟨193, 112, 8, 7987591059514284575424437908179196090123173530081025468752⟩,
  ⟨229, 107, 7, 139331829512739107185423432415632116861512109807338400032732922069024⟩,
  ⟨229, 122, 7, 505578524964175845276559281919682521257897925730457360488414128081671⟩,
  ⟨241, 64, 7, 256335387137116759053722055483845326400805058518965520064510651842201605⟩]

def l30_18 : List (Nat × Nat) := []

theorem a30_18 : (g30_18).all (G33.approved 30 18 11) = true := by decide +kernel

theorem s30_18_0 : G33.spanB (G33.checked g30_18 l30_18) 0 128 = true := by decide +kernel

theorem s30_18_128 : G33.spanB (G33.checked g30_18 l30_18) 128 128 = true := by decide +kernel

theorem s30_18_256 : G33.spanB (G33.checked g30_18 l30_18) 256 128 = true := by decide +kernel

theorem s30_18_384 : G33.spanB (G33.checked g30_18 l30_18) 384 128 = true := by decide +kernel

theorem s30_18_512 : G33.spanB (G33.checked g30_18 l30_18) 512 128 = true := by decide +kernel

theorem s30_18_640 : G33.spanB (G33.checked g30_18 l30_18) 640 128 = true := by decide +kernel

theorem s30_18_768 : G33.spanB (G33.checked g30_18 l30_18) 768 128 = true := by decide +kernel

theorem s30_18_896 : G33.spanB (G33.checked g30_18 l30_18) 896 128 = true := by decide +kernel

theorem s30_18_1024 : G33.spanB (G33.checked g30_18 l30_18) 1024 128 = true := by decide +kernel

theorem s30_18_1152 : G33.spanB (G33.checked g30_18 l30_18) 1152 128 = true := by decide +kernel

theorem s30_18_1280 : G33.spanB (G33.checked g30_18 l30_18) 1280 128 = true := by decide +kernel

theorem s30_18_1408 : G33.spanB (G33.checked g30_18 l30_18) 1408 128 = true := by decide +kernel

theorem s30_18_1536 : G33.spanB (G33.checked g30_18 l30_18) 1536 128 = true := by decide +kernel

theorem e30_18 : ∀ j, j < 1664 → G33.checked g30_18 l30_18 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s30_18_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s30_18_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s30_18_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s30_18_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s30_18_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s30_18_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s30_18_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s30_18_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s30_18_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s30_18_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s30_18_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s30_18_1408 (by omega) (by omega)
  exact G33.readSpan s30_18_1536 (by omega) (by omega)

theorem shut30_18 : G33.Shut 11 (30, 18) :=
  G33.finish (G33.packCert g30_18 a30_18 e30_18) (by
    intro t ht
    simp [l30_18] at ht)

end QEG

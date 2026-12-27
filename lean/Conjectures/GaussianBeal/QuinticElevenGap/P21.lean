import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 20+2i, 20+3i, 20+4i, 20+5i, 20+6i, 20+7i, 20+8i, 20+9i, 20+10i, 20+11i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g20_2 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 77319957208⟩,
  ⟨37, 31, 10, 6189514833⟩,
  ⟨61, 11, 9, 1312208762290969896⟩,
  ⟨61, 50, 9, 1762044358076399688⟩,
  ⟨73, 27, 9, 657538356078578828051⟩,
  ⟨73, 46, 9, 4983071160895038410896⟩,
  ⟨97, 22, 9, 79291575337552059552771213389⟩,
  ⟨97, 75, 9, 74079555823254701506482709184⟩,
  ⟨109, 33, 8, 36603541804409774878313322961547⟩,
  ⟨109, 76, 8, 506501370916866443328265730147665⟩,
  ⟨157, 28, 8, 46757184767295398557402697608646787370013700284⟩,
  ⟨157, 129, 8, 48659545729127077580830555680716880219604009088⟩,
  ⟨181, 19, 8, 288109973656052596503399839765753092916960432958286476⟩,
  ⟨181, 162, 8, 670841626175555533562299014446590562446965996597289144⟩,
  ⟨193, 81, 8, 7169235657102846044463373358438802592960436708141817172131⟩,
  ⟨193, 112, 8, 3191467609915316690725336060831179122674188331918928257696⟩,
  ⟨229, 107, 7, 1283589971412933163837739706056981799276150361632803215430485942478⟩,
  ⟨229, 122, 7, 438218589104691494037500466884086533273391240267673712778909283587092⟩]

def l20_2 : List (Nat × Nat) := []

theorem a20_2 : (g20_2).all (G33.approved 20 2 11) = true := by decide +kernel

theorem s20_2_0 : G33.spanB (G33.checked g20_2 l20_2) 0 128 = true := by decide +kernel

theorem s20_2_128 : G33.spanB (G33.checked g20_2 l20_2) 128 128 = true := by decide +kernel

theorem s20_2_256 : G33.spanB (G33.checked g20_2 l20_2) 256 128 = true := by decide +kernel

theorem s20_2_384 : G33.spanB (G33.checked g20_2 l20_2) 384 128 = true := by decide +kernel

theorem s20_2_512 : G33.spanB (G33.checked g20_2 l20_2) 512 128 = true := by decide +kernel

theorem s20_2_640 : G33.spanB (G33.checked g20_2 l20_2) 640 128 = true := by decide +kernel

theorem s20_2_768 : G33.spanB (G33.checked g20_2 l20_2) 768 128 = true := by decide +kernel

theorem s20_2_896 : G33.spanB (G33.checked g20_2 l20_2) 896 128 = true := by decide +kernel

theorem s20_2_1024 : G33.spanB (G33.checked g20_2 l20_2) 1024 128 = true := by decide +kernel

theorem s20_2_1152 : G33.spanB (G33.checked g20_2 l20_2) 1152 128 = true := by decide +kernel

theorem s20_2_1280 : G33.spanB (G33.checked g20_2 l20_2) 1280 128 = true := by decide +kernel

theorem s20_2_1408 : G33.spanB (G33.checked g20_2 l20_2) 1408 128 = true := by decide +kernel

theorem s20_2_1536 : G33.spanB (G33.checked g20_2 l20_2) 1536 128 = true := by decide +kernel

theorem e20_2 : ∀ j, j < 1664 → G33.checked g20_2 l20_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s20_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s20_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s20_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s20_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s20_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s20_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s20_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s20_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s20_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s20_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s20_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s20_2_1408 (by omega) (by omega)
  exact G33.readSpan s20_2_1536 (by omega) (by omega)

theorem shut20_2 : G33.Shut 11 (20, 2) :=
  G33.finish (G33.packCert g20_2 a20_2 e20_2) (by
    intro t ht
    simp [l20_2] at ht)

def g20_3 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 9848526983⟩,
  ⟨37, 31, 10, 112495597832⟩,
  ⟨61, 11, 9, 1193457612507842957⟩,
  ⟨61, 50, 9, 217268926794037552⟩,
  ⟨73, 27, 9, 4814652127975501103220⟩,
  ⟨73, 46, 9, 609089407597419709724⟩,
  ⟨97, 22, 9, 63525885665597530656773505342⟩,
  ⟨97, 75, 9, 133853029458955238932417910925⟩,
  ⟨109, 33, 8, 16610839447268358468131596624674⟩,
  ⟨109, 76, 8, 206205250904079884900161323837448⟩,
  ⟨157, 28, 8, 55072561901212140906689924749499523144318287888⟩,
  ⟨157, 129, 8, 4109360979752849092444928892710450074568442017⟩,
  ⟨181, 19, 8, 2924717492003509746982350365457477436728738222539416860⟩,
  ⟨181, 162, 8, 1007970256509080416093350642002680417676991436824602504⟩,
  ⟨193, 81, 8, 394120182721641693261075600677018428623534076619035128086⟩,
  ⟨193, 112, 8, 2480349367389681202485897854472609757436309102024687501456⟩,
  ⟨229, 107, 7, 377860556662503836493177706857140453845019171646274428684230176407584⟩,
  ⟨229, 122, 7, 11924099482323796649412832962031656218167631465014787030182060393504⟩]

def l20_3 : List (Nat × Nat) := []

theorem a20_3 : (g20_3).all (G33.approved 20 3 11) = true := by decide +kernel

theorem s20_3_0 : G33.spanB (G33.checked g20_3 l20_3) 0 128 = true := by decide +kernel

theorem s20_3_128 : G33.spanB (G33.checked g20_3 l20_3) 128 128 = true := by decide +kernel

theorem s20_3_256 : G33.spanB (G33.checked g20_3 l20_3) 256 128 = true := by decide +kernel

theorem s20_3_384 : G33.spanB (G33.checked g20_3 l20_3) 384 128 = true := by decide +kernel

theorem s20_3_512 : G33.spanB (G33.checked g20_3 l20_3) 512 128 = true := by decide +kernel

theorem s20_3_640 : G33.spanB (G33.checked g20_3 l20_3) 640 128 = true := by decide +kernel

theorem s20_3_768 : G33.spanB (G33.checked g20_3 l20_3) 768 128 = true := by decide +kernel

theorem s20_3_896 : G33.spanB (G33.checked g20_3 l20_3) 896 128 = true := by decide +kernel

theorem s20_3_1024 : G33.spanB (G33.checked g20_3 l20_3) 1024 128 = true := by decide +kernel

theorem s20_3_1152 : G33.spanB (G33.checked g20_3 l20_3) 1152 128 = true := by decide +kernel

theorem s20_3_1280 : G33.spanB (G33.checked g20_3 l20_3) 1280 128 = true := by decide +kernel

theorem s20_3_1408 : G33.spanB (G33.checked g20_3 l20_3) 1408 128 = true := by decide +kernel

theorem s20_3_1536 : G33.spanB (G33.checked g20_3 l20_3) 1536 128 = true := by decide +kernel

theorem e20_3 : ∀ j, j < 1664 → G33.checked g20_3 l20_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s20_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s20_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s20_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s20_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s20_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s20_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s20_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s20_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s20_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s20_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s20_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s20_3_1408 (by omega) (by omega)
  exact G33.readSpan s20_3_1536 (by omega) (by omega)

theorem shut20_3 : G33.Shut 11 (20, 3) :=
  G33.finish (G33.packCert g20_3 a20_3 e20_3) (by
    intro t ht
    simp [l20_3] at ht)

def g20_4 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 13043770690⟩,
  ⟨37, 31, 10, 51666259040⟩,
  ⟨61, 11, 9, 2657387869636897⟩,
  ⟨61, 50, 9, 541141263267657367⟩,
  ⟨73, 27, 9, 3793690925656793210940⟩,
  ⟨73, 46, 9, 2808880319038849756872⟩,
  ⟨97, 22, 9, 154123879919147898556244495052⟩,
  ⟨97, 75, 9, 5539471731418081267142199360⟩,
  ⟨109, 33, 8, 30518026716214544694303372058561⟩,
  ⟨109, 76, 8, 7731163579137463670203572158854⟩,
  ⟨157, 28, 8, 46484916998943597132005559233816440122684507802⟩,
  ⟨157, 129, 8, 286969738518145824185845020107450112542842883⟩,
  ⟨181, 19, 8, 881736928058376413313606277782890782603012830373630020⟩,
  ⟨181, 162, 8, 517441740328655042947042322005651923841394445006209745⟩,
  ⟨193, 81, 8, 6891280263122027524609778384270328079231314425802434809865⟩,
  ⟨193, 112, 8, 567407912678942012096987674719314212002048256311026516666⟩,
  ⟨229, 107, 7, 503882629238683695230965448801986297583385547758172032411544182333448⟩,
  ⟨229, 122, 7, 595034623408107814493937832765341916247414461503523387489481005320304⟩,
  ⟨241, 64, 7, 1104300060200201123482409919708399232393522422339720054926145107549291584⟩]

def l20_4 : List (Nat × Nat) := []

theorem a20_4 : (g20_4).all (G33.approved 20 4 11) = true := by decide +kernel

theorem s20_4_0 : G33.spanB (G33.checked g20_4 l20_4) 0 128 = true := by decide +kernel

theorem s20_4_128 : G33.spanB (G33.checked g20_4 l20_4) 128 128 = true := by decide +kernel

theorem s20_4_256 : G33.spanB (G33.checked g20_4 l20_4) 256 128 = true := by decide +kernel

theorem s20_4_384 : G33.spanB (G33.checked g20_4 l20_4) 384 128 = true := by decide +kernel

theorem s20_4_512 : G33.spanB (G33.checked g20_4 l20_4) 512 128 = true := by decide +kernel

theorem s20_4_640 : G33.spanB (G33.checked g20_4 l20_4) 640 128 = true := by decide +kernel

theorem s20_4_768 : G33.spanB (G33.checked g20_4 l20_4) 768 128 = true := by decide +kernel

theorem s20_4_896 : G33.spanB (G33.checked g20_4 l20_4) 896 128 = true := by decide +kernel

theorem s20_4_1024 : G33.spanB (G33.checked g20_4 l20_4) 1024 128 = true := by decide +kernel

theorem s20_4_1152 : G33.spanB (G33.checked g20_4 l20_4) 1152 128 = true := by decide +kernel

theorem s20_4_1280 : G33.spanB (G33.checked g20_4 l20_4) 1280 128 = true := by decide +kernel

theorem s20_4_1408 : G33.spanB (G33.checked g20_4 l20_4) 1408 128 = true := by decide +kernel

theorem s20_4_1536 : G33.spanB (G33.checked g20_4 l20_4) 1536 128 = true := by decide +kernel

theorem e20_4 : ∀ j, j < 1664 → G33.checked g20_4 l20_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s20_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s20_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s20_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s20_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s20_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s20_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s20_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s20_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s20_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s20_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s20_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s20_4_1408 (by omega) (by omega)
  exact G33.readSpan s20_4_1536 (by omega) (by omega)

theorem shut20_4 : G33.Shut 11 (20, 4) :=
  G33.finish (G33.packCert g20_4 a20_4 e20_4) (by
    intro t ht
    simp [l20_4] at ht)

def g20_5 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 52078859674⟩,
  ⟨37, 31, 10, 43420090939⟩,
  ⟨61, 11, 9, 75278037629529392⟩,
  ⟨61, 50, 9, 1492383756749522590⟩,
  ⟨73, 27, 9, 7638467513223500274515⟩,
  ⟨73, 46, 9, 1921965336199653982274⟩,
  ⟨97, 22, 9, 61976545553843485344011956227⟩,
  ⟨97, 75, 9, 114356197494416779239247005882⟩,
  ⟨109, 33, 8, 373959421163346260502149380177999⟩,
  ⟨109, 76, 8, 387026203330745492358455927798⟩,
  ⟨157, 28, 8, 4317068197956019883187370582238211855790708800⟩,
  ⟨157, 129, 8, 17737507640275085443154918531622904214325862664⟩,
  ⟨181, 19, 8, 781342274426544093282793141839711239375363514800671810⟩,
  ⟨181, 162, 8, 215645485649318485547193055318565085546480947496266890⟩,
  ⟨193, 81, 8, 3360798639498861229389052622210197221800860386018638043969⟩,
  ⟨193, 112, 8, 3960312188184808484958376995345268527532291179759804664067⟩,
  ⟨229, 107, 7, 20598948319136765712624646788587013068390513480695467963140333021292⟩]

def l20_5 : List (Nat × Nat) := []

theorem a20_5 : (g20_5).all (G33.approved 20 5 11) = true := by decide +kernel

theorem s20_5_0 : G33.spanB (G33.checked g20_5 l20_5) 0 128 = true := by decide +kernel

theorem s20_5_128 : G33.spanB (G33.checked g20_5 l20_5) 128 128 = true := by decide +kernel

theorem s20_5_256 : G33.spanB (G33.checked g20_5 l20_5) 256 128 = true := by decide +kernel

theorem s20_5_384 : G33.spanB (G33.checked g20_5 l20_5) 384 128 = true := by decide +kernel

theorem s20_5_512 : G33.spanB (G33.checked g20_5 l20_5) 512 128 = true := by decide +kernel

theorem s20_5_640 : G33.spanB (G33.checked g20_5 l20_5) 640 128 = true := by decide +kernel

theorem s20_5_768 : G33.spanB (G33.checked g20_5 l20_5) 768 128 = true := by decide +kernel

theorem s20_5_896 : G33.spanB (G33.checked g20_5 l20_5) 896 128 = true := by decide +kernel

theorem s20_5_1024 : G33.spanB (G33.checked g20_5 l20_5) 1024 128 = true := by decide +kernel

theorem s20_5_1152 : G33.spanB (G33.checked g20_5 l20_5) 1152 128 = true := by decide +kernel

theorem s20_5_1280 : G33.spanB (G33.checked g20_5 l20_5) 1280 128 = true := by decide +kernel

theorem s20_5_1408 : G33.spanB (G33.checked g20_5 l20_5) 1408 128 = true := by decide +kernel

theorem s20_5_1536 : G33.spanB (G33.checked g20_5 l20_5) 1536 128 = true := by decide +kernel

theorem e20_5 : ∀ j, j < 1664 → G33.checked g20_5 l20_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s20_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s20_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s20_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s20_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s20_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s20_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s20_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s20_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s20_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s20_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s20_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s20_5_1408 (by omega) (by omega)
  exact G33.readSpan s20_5_1536 (by omega) (by omega)

theorem shut20_5 : G33.Shut 11 (20, 5) :=
  G33.finish (G33.packCert g20_5 a20_5 e20_5) (by
    intro t ht
    simp [l20_5] at ht)

def g20_6 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 16743794376⟩,
  ⟨37, 31, 10, 996165284⟩,
  ⟨61, 11, 9, 156662828856512512⟩,
  ⟨61, 50, 9, 480923568349519750⟩,
  ⟨73, 27, 9, 215192750293779493250⟩,
  ⟨73, 46, 9, 4780626548345253554920⟩,
  ⟨97, 22, 9, 2359979832649184347942887687⟩,
  ⟨97, 75, 9, 104639783245430526952011351274⟩,
  ⟨109, 33, 8, 529894126590076699003748065411351⟩,
  ⟨109, 76, 8, 46220039428172553364249499969042⟩,
  ⟨157, 28, 8, 31817634521110829614450408412600515248522403906⟩,
  ⟨157, 129, 8, 102851521791614191776200667606446033834162332944⟩,
  ⟨181, 19, 8, 107774007800580267613541503106605767355973159321075938⟩,
  ⟨181, 162, 8, 17401129489689240772309244911642636185262194739102272⟩,
  ⟨193, 81, 8, 9852249250361331741695091817234262580356694437206512806880⟩,
  ⟨193, 112, 8, 140254877008495243538408836411763580913535589627177449984⟩,
  ⟨229, 107, 7, 21122172177367031617604625446546316387023477729789432510505182945800⟩,
  ⟨229, 122, 7, 262941935662416055648801742954834682782612587960782126256343824211044⟩]

def l20_6 : List (Nat × Nat) := []

theorem a20_6 : (g20_6).all (G33.approved 20 6 11) = true := by decide +kernel

theorem s20_6_0 : G33.spanB (G33.checked g20_6 l20_6) 0 128 = true := by decide +kernel

theorem s20_6_128 : G33.spanB (G33.checked g20_6 l20_6) 128 128 = true := by decide +kernel

theorem s20_6_256 : G33.spanB (G33.checked g20_6 l20_6) 256 128 = true := by decide +kernel

theorem s20_6_384 : G33.spanB (G33.checked g20_6 l20_6) 384 128 = true := by decide +kernel

theorem s20_6_512 : G33.spanB (G33.checked g20_6 l20_6) 512 128 = true := by decide +kernel

theorem s20_6_640 : G33.spanB (G33.checked g20_6 l20_6) 640 128 = true := by decide +kernel

theorem s20_6_768 : G33.spanB (G33.checked g20_6 l20_6) 768 128 = true := by decide +kernel

theorem s20_6_896 : G33.spanB (G33.checked g20_6 l20_6) 896 128 = true := by decide +kernel

theorem s20_6_1024 : G33.spanB (G33.checked g20_6 l20_6) 1024 128 = true := by decide +kernel

theorem s20_6_1152 : G33.spanB (G33.checked g20_6 l20_6) 1152 128 = true := by decide +kernel

theorem s20_6_1280 : G33.spanB (G33.checked g20_6 l20_6) 1280 128 = true := by decide +kernel

theorem s20_6_1408 : G33.spanB (G33.checked g20_6 l20_6) 1408 128 = true := by decide +kernel

theorem s20_6_1536 : G33.spanB (G33.checked g20_6 l20_6) 1536 128 = true := by decide +kernel

theorem e20_6 : ∀ j, j < 1664 → G33.checked g20_6 l20_6 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s20_6_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s20_6_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s20_6_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s20_6_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s20_6_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s20_6_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s20_6_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s20_6_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s20_6_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s20_6_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s20_6_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s20_6_1408 (by omega) (by omega)
  exact G33.readSpan s20_6_1536 (by omega) (by omega)

theorem shut20_6 : G33.Shut 11 (20, 6) :=
  G33.finish (G33.packCert g20_6 a20_6 e20_6) (by
    intro t ht
    simp [l20_6] at ht)

def g20_7 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 46006609920⟩,
  ⟨37, 31, 10, 38836324496⟩,
  ⟨61, 11, 9, 563468302961936⟩,
  ⟨61, 50, 9, 775161744931950820⟩,
  ⟨73, 27, 9, 2068636702444840593927⟩,
  ⟨73, 46, 9, 8339802586311690293848⟩,
  ⟨97, 22, 9, 15233665989302943319289233425⟩,
  ⟨97, 75, 9, 82324330750202977733311627328⟩,
  ⟨109, 33, 8, 578049364083911042617880516756371⟩,
  ⟨109, 76, 8, 21234563475427803035440133499762⟩,
  ⟨157, 28, 8, 547849892942427098039444807881941350937497603⟩,
  ⟨157, 129, 8, 39452893448190953179229805500480066347646191488⟩,
  ⟨181, 19, 8, 74961025027966765446975289184066486488545996538545440⟩,
  ⟨181, 162, 8, 2985581858027166127011863894755259566690784511467954779⟩,
  ⟨193, 81, 8, 6798226737879856583107142665791855306391293814414346683501⟩,
  ⟨193, 112, 8, 1134251090606268201717482735286153570940106722058940198470⟩,
  ⟨229, 107, 7, 669054755135336140735517955774995261928036981561231501626870528885032⟩,
  ⟨229, 122, 7, 241053461111954850455250303942262392256349931966257630545721271897669⟩]

def l20_7 : List (Nat × Nat) := []

theorem a20_7 : (g20_7).all (G33.approved 20 7 11) = true := by decide +kernel

theorem s20_7_0 : G33.spanB (G33.checked g20_7 l20_7) 0 128 = true := by decide +kernel

theorem s20_7_128 : G33.spanB (G33.checked g20_7 l20_7) 128 128 = true := by decide +kernel

theorem s20_7_256 : G33.spanB (G33.checked g20_7 l20_7) 256 128 = true := by decide +kernel

theorem s20_7_384 : G33.spanB (G33.checked g20_7 l20_7) 384 128 = true := by decide +kernel

theorem s20_7_512 : G33.spanB (G33.checked g20_7 l20_7) 512 128 = true := by decide +kernel

theorem s20_7_640 : G33.spanB (G33.checked g20_7 l20_7) 640 128 = true := by decide +kernel

theorem s20_7_768 : G33.spanB (G33.checked g20_7 l20_7) 768 128 = true := by decide +kernel

theorem s20_7_896 : G33.spanB (G33.checked g20_7 l20_7) 896 128 = true := by decide +kernel

theorem s20_7_1024 : G33.spanB (G33.checked g20_7 l20_7) 1024 128 = true := by decide +kernel

theorem s20_7_1152 : G33.spanB (G33.checked g20_7 l20_7) 1152 128 = true := by decide +kernel

theorem s20_7_1280 : G33.spanB (G33.checked g20_7 l20_7) 1280 128 = true := by decide +kernel

theorem s20_7_1408 : G33.spanB (G33.checked g20_7 l20_7) 1408 128 = true := by decide +kernel

theorem s20_7_1536 : G33.spanB (G33.checked g20_7 l20_7) 1536 128 = true := by decide +kernel

theorem e20_7 : ∀ j, j < 1664 → G33.checked g20_7 l20_7 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s20_7_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s20_7_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s20_7_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s20_7_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s20_7_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s20_7_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s20_7_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s20_7_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s20_7_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s20_7_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s20_7_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s20_7_1408 (by omega) (by omega)
  exact G33.readSpan s20_7_1536 (by omega) (by omega)

theorem shut20_7 : G33.Shut 11 (20, 7) :=
  G33.finish (G33.packCert g20_7 a20_7 e20_7) (by
    intro t ht
    simp [l20_7] at ht)

def g20_8 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 64961474661⟩,
  ⟨37, 31, 10, 68766995050⟩,
  ⟨61, 11, 9, 229108037791757344⟩,
  ⟨61, 50, 9, 604617091728933952⟩,
  ⟨73, 27, 9, 60571629494693054529⟩,
  ⟨73, 46, 9, 1939225320601191276686⟩,
  ⟨97, 22, 9, 81817274408584801207200017408⟩,
  ⟨97, 75, 9, 40869362154748009321844787276⟩,
  ⟨109, 33, 8, 20158884132999307469591362609249⟩,
  ⟨109, 76, 8, 498361488248156074004048370613252⟩,
  ⟨157, 28, 8, 13592991575306041339354076717518345069799809282⟩,
  ⟨157, 129, 8, 120637292643061621030984932017296727439257152096⟩,
  ⟨181, 19, 8, 290343030041830032984423472806100675930592654721163272⟩,
  ⟨181, 162, 8, 320509511808989975121550915103258654443965393649938571⟩,
  ⟨193, 81, 8, 3139191445568182875794792503400358782743539342811933350283⟩,
  ⟨193, 112, 8, 7271692053549842062725951341514963035555916926533989339912⟩,
  ⟨229, 107, 7, 30645916262432277760140405011051065437828522045525661042204758787082⟩,
  ⟨229, 122, 7, 388866045263679173520008345857293622110987707209174612682689849332224⟩,
  ⟨241, 64, 7, 1725554856538567558149425902372538847278413691965310296637406525570483220⟩]

def l20_8 : List (Nat × Nat) := []

theorem a20_8 : (g20_8).all (G33.approved 20 8 11) = true := by decide +kernel

theorem s20_8_0 : G33.spanB (G33.checked g20_8 l20_8) 0 128 = true := by decide +kernel

theorem s20_8_128 : G33.spanB (G33.checked g20_8 l20_8) 128 128 = true := by decide +kernel

theorem s20_8_256 : G33.spanB (G33.checked g20_8 l20_8) 256 128 = true := by decide +kernel

theorem s20_8_384 : G33.spanB (G33.checked g20_8 l20_8) 384 128 = true := by decide +kernel

theorem s20_8_512 : G33.spanB (G33.checked g20_8 l20_8) 512 128 = true := by decide +kernel

theorem s20_8_640 : G33.spanB (G33.checked g20_8 l20_8) 640 128 = true := by decide +kernel

theorem s20_8_768 : G33.spanB (G33.checked g20_8 l20_8) 768 128 = true := by decide +kernel

theorem s20_8_896 : G33.spanB (G33.checked g20_8 l20_8) 896 128 = true := by decide +kernel

theorem s20_8_1024 : G33.spanB (G33.checked g20_8 l20_8) 1024 128 = true := by decide +kernel

theorem s20_8_1152 : G33.spanB (G33.checked g20_8 l20_8) 1152 128 = true := by decide +kernel

theorem s20_8_1280 : G33.spanB (G33.checked g20_8 l20_8) 1280 128 = true := by decide +kernel

theorem s20_8_1408 : G33.spanB (G33.checked g20_8 l20_8) 1408 128 = true := by decide +kernel

theorem s20_8_1536 : G33.spanB (G33.checked g20_8 l20_8) 1536 128 = true := by decide +kernel

theorem e20_8 : ∀ j, j < 1664 → G33.checked g20_8 l20_8 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s20_8_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s20_8_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s20_8_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s20_8_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s20_8_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s20_8_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s20_8_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s20_8_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s20_8_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s20_8_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s20_8_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s20_8_1408 (by omega) (by omega)
  exact G33.readSpan s20_8_1536 (by omega) (by omega)

theorem shut20_8 : G33.Shut 11 (20, 8) :=
  G33.finish (G33.packCert g20_8 a20_8 e20_8) (by
    intro t ht
    simp [l20_8] at ht)

def g20_9 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 71613566275⟩,
  ⟨37, 31, 10, 109003164194⟩,
  ⟨61, 11, 9, 82190738863137793⟩,
  ⟨61, 50, 9, 1603271122103063098⟩,
  ⟨73, 27, 9, 2405575522276334126092⟩,
  ⟨73, 46, 9, 1721965954347017982722⟩,
  ⟨97, 22, 9, 4048090183411913345354361820⟩,
  ⟨97, 75, 9, 1559541798184799316178179944⟩,
  ⟨109, 33, 8, 348736702265949089667020365324992⟩,
  ⟨109, 76, 8, 357485093366153538551667189002404⟩,
  ⟨157, 28, 8, 66814778479341241717239957080096506416845696394⟩,
  ⟨157, 129, 8, 119889373393730603455691822239548194457439469733⟩,
  ⟨181, 19, 8, 1582630938729250064586407286402909128971770998454027010⟩,
  ⟨181, 162, 8, 918216956573984823522470680811252805908180459283616547⟩,
  ⟨193, 81, 8, 6494800004831506968033750453559156985278536602319003425641⟩,
  ⟨193, 112, 8, 1681734267813186770218520544460664325822488282206545907790⟩,
  ⟨229, 107, 7, 404413071611395505026973607130254922675040906759872350575281939793446⟩]

def l20_9 : List (Nat × Nat) := []

theorem a20_9 : (g20_9).all (G33.approved 20 9 11) = true := by decide +kernel

theorem s20_9_0 : G33.spanB (G33.checked g20_9 l20_9) 0 128 = true := by decide +kernel

theorem s20_9_128 : G33.spanB (G33.checked g20_9 l20_9) 128 128 = true := by decide +kernel

theorem s20_9_256 : G33.spanB (G33.checked g20_9 l20_9) 256 128 = true := by decide +kernel

theorem s20_9_384 : G33.spanB (G33.checked g20_9 l20_9) 384 128 = true := by decide +kernel

theorem s20_9_512 : G33.spanB (G33.checked g20_9 l20_9) 512 128 = true := by decide +kernel

theorem s20_9_640 : G33.spanB (G33.checked g20_9 l20_9) 640 128 = true := by decide +kernel

theorem s20_9_768 : G33.spanB (G33.checked g20_9 l20_9) 768 128 = true := by decide +kernel

theorem s20_9_896 : G33.spanB (G33.checked g20_9 l20_9) 896 128 = true := by decide +kernel

theorem s20_9_1024 : G33.spanB (G33.checked g20_9 l20_9) 1024 128 = true := by decide +kernel

theorem s20_9_1152 : G33.spanB (G33.checked g20_9 l20_9) 1152 128 = true := by decide +kernel

theorem s20_9_1280 : G33.spanB (G33.checked g20_9 l20_9) 1280 128 = true := by decide +kernel

theorem s20_9_1408 : G33.spanB (G33.checked g20_9 l20_9) 1408 128 = true := by decide +kernel

theorem s20_9_1536 : G33.spanB (G33.checked g20_9 l20_9) 1536 128 = true := by decide +kernel

theorem e20_9 : ∀ j, j < 1664 → G33.checked g20_9 l20_9 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s20_9_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s20_9_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s20_9_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s20_9_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s20_9_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s20_9_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s20_9_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s20_9_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s20_9_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s20_9_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s20_9_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s20_9_1408 (by omega) (by omega)
  exact G33.readSpan s20_9_1536 (by omega) (by omega)

theorem shut20_9 : G33.Shut 11 (20, 9) :=
  G33.finish (G33.packCert g20_9 a20_9 e20_9) (by
    intro t ht
    simp [l20_9] at ht)

def g20_10 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 40863007037⟩,
  ⟨37, 31, 10, 73358778790⟩,
  ⟨61, 11, 9, 892847448017338947⟩,
  ⟨61, 50, 9, 1063567616133453526⟩,
  ⟨73, 27, 9, 4727213260444483524768⟩,
  ⟨73, 46, 9, 4870491368889959854168⟩,
  ⟨97, 22, 9, 60780976050897307662650967095⟩,
  ⟨97, 75, 9, 11535575195864282903063429448⟩,
  ⟨109, 33, 8, 412522483768480279127951012797665⟩,
  ⟨109, 76, 8, 35835295885945669938381756179591⟩,
  ⟨157, 28, 8, 23675519729265248195728420868109047428322173405⟩,
  ⟨157, 129, 8, 13708339211575646836353676147853172734421665823⟩,
  ⟨181, 19, 8, 981855367294587464806774143557531510494671926783139855⟩,
  ⟨181, 162, 8, 404044117441105159550142592658573946921276761942905456⟩,
  ⟨193, 81, 8, 7895515830508997807818709571966378424963373891595595844416⟩,
  ⟨193, 112, 8, 5052331525824761502431710072222470276184719866200903129172⟩,
  ⟨229, 107, 7, 597333945698064759760169899353636903089620030845610239827200272982044⟩,
  ⟨229, 122, 7, 479186358618494073149132428986434720426463541427272141620623824127864⟩,
  ⟨241, 64, 7, 477013566662156289283810250180685954001391557337844252209994260341123660⟩]

def l20_10 : List (Nat × Nat) := []

theorem a20_10 : (g20_10).all (G33.approved 20 10 11) = true := by decide +kernel

theorem s20_10_0 : G33.spanB (G33.checked g20_10 l20_10) 0 128 = true := by decide +kernel

theorem s20_10_128 : G33.spanB (G33.checked g20_10 l20_10) 128 128 = true := by decide +kernel

theorem s20_10_256 : G33.spanB (G33.checked g20_10 l20_10) 256 128 = true := by decide +kernel

theorem s20_10_384 : G33.spanB (G33.checked g20_10 l20_10) 384 128 = true := by decide +kernel

theorem s20_10_512 : G33.spanB (G33.checked g20_10 l20_10) 512 128 = true := by decide +kernel

theorem s20_10_640 : G33.spanB (G33.checked g20_10 l20_10) 640 128 = true := by decide +kernel

theorem s20_10_768 : G33.spanB (G33.checked g20_10 l20_10) 768 128 = true := by decide +kernel

theorem s20_10_896 : G33.spanB (G33.checked g20_10 l20_10) 896 128 = true := by decide +kernel

theorem s20_10_1024 : G33.spanB (G33.checked g20_10 l20_10) 1024 128 = true := by decide +kernel

theorem s20_10_1152 : G33.spanB (G33.checked g20_10 l20_10) 1152 128 = true := by decide +kernel

theorem s20_10_1280 : G33.spanB (G33.checked g20_10 l20_10) 1280 128 = true := by decide +kernel

theorem s20_10_1408 : G33.spanB (G33.checked g20_10 l20_10) 1408 128 = true := by decide +kernel

theorem s20_10_1536 : G33.spanB (G33.checked g20_10 l20_10) 1536 128 = true := by decide +kernel

theorem e20_10 : ∀ j, j < 1664 → G33.checked g20_10 l20_10 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s20_10_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s20_10_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s20_10_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s20_10_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s20_10_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s20_10_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s20_10_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s20_10_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s20_10_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s20_10_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s20_10_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s20_10_1408 (by omega) (by omega)
  exact G33.readSpan s20_10_1536 (by omega) (by omega)

theorem shut20_10 : G33.Shut 11 (20, 10) :=
  G33.finish (G33.packCert g20_10 a20_10 e20_10) (by
    intro t ht
    simp [l20_10] at ht)

def g20_11 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 86711124⟩,
  ⟨37, 31, 10, 92646592514⟩,
  ⟨61, 11, 9, 373253923845827346⟩,
  ⟨61, 50, 9, 1790210581310342348⟩,
  ⟨73, 27, 9, 38066720688013438224⟩,
  ⟨73, 46, 9, 1435640605801000896612⟩,
  ⟨97, 22, 9, 2561500789462583126999014944⟩,
  ⟨97, 75, 9, 120985367535822317944806848523⟩,
  ⟨109, 33, 8, 418649968486022692532834208370786⟩,
  ⟨109, 76, 8, 15312124179297113903858483540073⟩,
  ⟨157, 28, 8, 84943676130053509047824630074375896013963094281⟩,
  ⟨157, 129, 8, 44075218538486492831127608421144692735441373060⟩,
  ⟨181, 19, 8, 1694272864339598908521883454053228298020294385798238529⟩,
  ⟨181, 162, 8, 1556443889799168400761379222518396904562137038983036931⟩,
  ⟨193, 81, 8, 10038810034455471119810079875965810777545487795758385262932⟩,
  ⟨193, 112, 8, 705905946316164083428787575371781402005755797163927945737⟩,
  ⟨229, 107, 7, 593334314967596355131014401351224654261059368037178275134134381017265⟩,
  ⟨229, 122, 7, 505514838631721866616917939228302364803850549942535269281768445968394⟩,
  ⟨241, 64, 7, 1113555743771489474981314821544253428198310985602069834336425423589245067⟩]

def l20_11 : List (Nat × Nat) := []

theorem a20_11 : (g20_11).all (G33.approved 20 11 11) = true := by decide +kernel

theorem s20_11_0 : G33.spanB (G33.checked g20_11 l20_11) 0 128 = true := by decide +kernel

theorem s20_11_128 : G33.spanB (G33.checked g20_11 l20_11) 128 128 = true := by decide +kernel

theorem s20_11_256 : G33.spanB (G33.checked g20_11 l20_11) 256 128 = true := by decide +kernel

theorem s20_11_384 : G33.spanB (G33.checked g20_11 l20_11) 384 128 = true := by decide +kernel

theorem s20_11_512 : G33.spanB (G33.checked g20_11 l20_11) 512 128 = true := by decide +kernel

theorem s20_11_640 : G33.spanB (G33.checked g20_11 l20_11) 640 128 = true := by decide +kernel

theorem s20_11_768 : G33.spanB (G33.checked g20_11 l20_11) 768 128 = true := by decide +kernel

theorem s20_11_896 : G33.spanB (G33.checked g20_11 l20_11) 896 128 = true := by decide +kernel

theorem s20_11_1024 : G33.spanB (G33.checked g20_11 l20_11) 1024 128 = true := by decide +kernel

theorem s20_11_1152 : G33.spanB (G33.checked g20_11 l20_11) 1152 128 = true := by decide +kernel

theorem s20_11_1280 : G33.spanB (G33.checked g20_11 l20_11) 1280 128 = true := by decide +kernel

theorem s20_11_1408 : G33.spanB (G33.checked g20_11 l20_11) 1408 128 = true := by decide +kernel

theorem s20_11_1536 : G33.spanB (G33.checked g20_11 l20_11) 1536 128 = true := by decide +kernel

theorem e20_11 : ∀ j, j < 1664 → G33.checked g20_11 l20_11 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s20_11_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s20_11_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s20_11_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s20_11_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s20_11_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s20_11_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s20_11_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s20_11_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s20_11_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s20_11_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s20_11_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s20_11_1408 (by omega) (by omega)
  exact G33.readSpan s20_11_1536 (by omega) (by omega)

theorem shut20_11 : G33.Shut 11 (20, 11) :=
  G33.finish (G33.packCert g20_11 a20_11 e20_11) (by
    intro t ht
    simp [l20_11] at ht)

end QEG

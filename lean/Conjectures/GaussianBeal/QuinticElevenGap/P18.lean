import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 18+11i, 18+12i, 18+13i, 18+14i, 18+15i, 18+16i, 18+17i, 18+18i, 19+0i, 19+1i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g18_11 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 99053997589⟩,
  ⟨37, 31, 10, 90415661193⟩,
  ⟨61, 11, 9, 108475105466098852⟩,
  ⟨61, 50, 9, 373253923845827346⟩,
  ⟨73, 27, 9, 1939225320601191276686⟩,
  ⟨73, 46, 9, 1125416351094983473172⟩,
  ⟨97, 22, 9, 119229484815911279796104505620⟩,
  ⟨97, 75, 9, 82703222778294630267965083657⟩,
  ⟨109, 33, 8, 21391924433254921290867094802593⟩,
  ⟨109, 76, 8, 164993530962488505303767445948224⟩,
  ⟨157, 28, 8, 6781169354137801424045944001585147013586580782⟩,
  ⟨157, 129, 8, 139912662195107962910052855300657285858180544402⟩,
  ⟨181, 19, 8, 1532031646654902593147148521239227841220269230801921⟩,
  ⟨181, 162, 8, 1550501241044121270893324381071000015156426768841185346⟩,
  ⟨193, 81, 8, 6289510280054445992654495963646191129692885550983907683344⟩,
  ⟨193, 112, 8, 6669732477125460657635336568179160969193887575923140611746⟩,
  ⟨229, 107, 7, 595034623408107814493937832765341916247414461503523387489481005320304⟩]

def l18_11 : List (Nat × Nat) := []

theorem a18_11 : (g18_11).all (G33.approved 18 11 11) = true := by decide +kernel

theorem s18_11_0 : G33.spanB (G33.checked g18_11 l18_11) 0 128 = true := by decide +kernel

theorem s18_11_128 : G33.spanB (G33.checked g18_11 l18_11) 128 128 = true := by decide +kernel

theorem s18_11_256 : G33.spanB (G33.checked g18_11 l18_11) 256 128 = true := by decide +kernel

theorem s18_11_384 : G33.spanB (G33.checked g18_11 l18_11) 384 128 = true := by decide +kernel

theorem s18_11_512 : G33.spanB (G33.checked g18_11 l18_11) 512 128 = true := by decide +kernel

theorem s18_11_640 : G33.spanB (G33.checked g18_11 l18_11) 640 128 = true := by decide +kernel

theorem s18_11_768 : G33.spanB (G33.checked g18_11 l18_11) 768 128 = true := by decide +kernel

theorem s18_11_896 : G33.spanB (G33.checked g18_11 l18_11) 896 128 = true := by decide +kernel

theorem s18_11_1024 : G33.spanB (G33.checked g18_11 l18_11) 1024 128 = true := by decide +kernel

theorem s18_11_1152 : G33.spanB (G33.checked g18_11 l18_11) 1152 128 = true := by decide +kernel

theorem s18_11_1280 : G33.spanB (G33.checked g18_11 l18_11) 1280 128 = true := by decide +kernel

theorem s18_11_1408 : G33.spanB (G33.checked g18_11 l18_11) 1408 128 = true := by decide +kernel

theorem s18_11_1536 : G33.spanB (G33.checked g18_11 l18_11) 1536 128 = true := by decide +kernel

theorem e18_11 : ∀ j, j < 1664 → G33.checked g18_11 l18_11 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s18_11_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s18_11_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s18_11_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s18_11_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s18_11_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s18_11_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s18_11_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s18_11_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s18_11_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s18_11_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s18_11_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s18_11_1408 (by omega) (by omega)
  exact G33.readSpan s18_11_1536 (by omega) (by omega)

theorem shut18_11 : G33.Shut 11 (18, 11) :=
  G33.finish (G33.packCert g18_11 a18_11 e18_11) (by
    intro t ht
    simp [l18_11] at ht)

def g18_12 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 40139601664⟩,
  ⟨37, 31, 10, 123621212740⟩,
  ⟨61, 11, 9, 1337717523566825613⟩,
  ⟨61, 50, 9, 892847448017338947⟩,
  ⟨73, 27, 9, 8339802586311690293848⟩,
  ⟨73, 46, 9, 2836197050213879858262⟩,
  ⟨97, 22, 9, 87197789986168170004896559796⟩,
  ⟨97, 75, 9, 124807103836035010787583079379⟩,
  ⟨109, 33, 8, 147124087283907972610722881629394⟩,
  ⟨109, 76, 8, 40565666727246365061482986508436⟩,
  ⟨157, 28, 8, 53174822995961765272507214806307966231324477858⟩,
  ⟨157, 129, 8, 7671697683772651953031208211191619991277011201⟩,
  ⟨181, 19, 8, 315240062879009645791644426631454663392789808873154060⟩,
  ⟨181, 162, 8, 2682449610048085728150312426207310911075775347956416661⟩,
  ⟨193, 81, 8, 208708309276123155921713909514593961223915169765197718048⟩,
  ⟨193, 112, 8, 6770974384158542211375110861369720573971564269077258639507⟩]

def l18_12 : List (Nat × Nat) := []

theorem a18_12 : (g18_12).all (G33.approved 18 12 11) = true := by decide +kernel

theorem s18_12_0 : G33.spanB (G33.checked g18_12 l18_12) 0 128 = true := by decide +kernel

theorem s18_12_128 : G33.spanB (G33.checked g18_12 l18_12) 128 128 = true := by decide +kernel

theorem s18_12_256 : G33.spanB (G33.checked g18_12 l18_12) 256 128 = true := by decide +kernel

theorem s18_12_384 : G33.spanB (G33.checked g18_12 l18_12) 384 128 = true := by decide +kernel

theorem s18_12_512 : G33.spanB (G33.checked g18_12 l18_12) 512 128 = true := by decide +kernel

theorem s18_12_640 : G33.spanB (G33.checked g18_12 l18_12) 640 128 = true := by decide +kernel

theorem s18_12_768 : G33.spanB (G33.checked g18_12 l18_12) 768 128 = true := by decide +kernel

theorem s18_12_896 : G33.spanB (G33.checked g18_12 l18_12) 896 128 = true := by decide +kernel

theorem s18_12_1024 : G33.spanB (G33.checked g18_12 l18_12) 1024 128 = true := by decide +kernel

theorem s18_12_1152 : G33.spanB (G33.checked g18_12 l18_12) 1152 128 = true := by decide +kernel

theorem s18_12_1280 : G33.spanB (G33.checked g18_12 l18_12) 1280 128 = true := by decide +kernel

theorem s18_12_1408 : G33.spanB (G33.checked g18_12 l18_12) 1408 128 = true := by decide +kernel

theorem s18_12_1536 : G33.spanB (G33.checked g18_12 l18_12) 1536 128 = true := by decide +kernel

theorem e18_12 : ∀ j, j < 1664 → G33.checked g18_12 l18_12 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s18_12_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s18_12_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s18_12_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s18_12_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s18_12_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s18_12_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s18_12_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s18_12_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s18_12_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s18_12_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s18_12_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s18_12_1408 (by omega) (by omega)
  exact G33.readSpan s18_12_1536 (by omega) (by omega)

theorem shut18_12 : G33.Shut 11 (18, 12) :=
  G33.finish (G33.packCert g18_12 a18_12 e18_12) (by
    intro t ht
    simp [l18_12] at ht)

def g18_13 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 9742504996⟩,
  ⟨37, 31, 10, 19891106433⟩,
  ⟨61, 11, 9, 1229485310019217672⟩,
  ⟨61, 50, 9, 82190738863137793⟩,
  ⟨73, 27, 9, 4780626548345253554920⟩,
  ⟨73, 46, 9, 4769709749097488486942⟩,
  ⟨97, 22, 9, 40571903547513000413546053908⟩,
  ⟨97, 75, 9, 31014698012442837261041685666⟩,
  ⟨109, 33, 8, 355542975715965405222310497751744⟩,
  ⟨109, 76, 8, 387911963258610264923788470651458⟩,
  ⟨157, 28, 8, 50048737388294817614183442593198515292271065878⟩,
  ⟨157, 129, 8, 124261890590452669514548366519491846494010485937⟩,
  ⟨181, 19, 8, 1544667226939457698503195839408395316871161199612133602⟩,
  ⟨181, 162, 8, 60808129254669842343521512656496508911682882443510627⟩,
  ⟨193, 81, 8, 221377582233239195958522558684862802766285733752278833681⟩,
  ⟨193, 112, 8, 10254050794492852096285122029005094490823465974429605765152⟩,
  ⟨229, 107, 7, 438218589104691494037500466884086533273391240267673712778909283587092⟩,
  ⟨229, 122, 7, 598173817294769150589913994626835989183169840910447603827186570953307⟩,
  ⟨241, 64, 7, 135429386190967838450044016715077394593051533994004204816184349803340072⟩]

def l18_13 : List (Nat × Nat) := []

theorem a18_13 : (g18_13).all (G33.approved 18 13 11) = true := by decide +kernel

theorem s18_13_0 : G33.spanB (G33.checked g18_13 l18_13) 0 128 = true := by decide +kernel

theorem s18_13_128 : G33.spanB (G33.checked g18_13 l18_13) 128 128 = true := by decide +kernel

theorem s18_13_256 : G33.spanB (G33.checked g18_13 l18_13) 256 128 = true := by decide +kernel

theorem s18_13_384 : G33.spanB (G33.checked g18_13 l18_13) 384 128 = true := by decide +kernel

theorem s18_13_512 : G33.spanB (G33.checked g18_13 l18_13) 512 128 = true := by decide +kernel

theorem s18_13_640 : G33.spanB (G33.checked g18_13 l18_13) 640 128 = true := by decide +kernel

theorem s18_13_768 : G33.spanB (G33.checked g18_13 l18_13) 768 128 = true := by decide +kernel

theorem s18_13_896 : G33.spanB (G33.checked g18_13 l18_13) 896 128 = true := by decide +kernel

theorem s18_13_1024 : G33.spanB (G33.checked g18_13 l18_13) 1024 128 = true := by decide +kernel

theorem s18_13_1152 : G33.spanB (G33.checked g18_13 l18_13) 1152 128 = true := by decide +kernel

theorem s18_13_1280 : G33.spanB (G33.checked g18_13 l18_13) 1280 128 = true := by decide +kernel

theorem s18_13_1408 : G33.spanB (G33.checked g18_13 l18_13) 1408 128 = true := by decide +kernel

theorem s18_13_1536 : G33.spanB (G33.checked g18_13 l18_13) 1536 128 = true := by decide +kernel

theorem e18_13 : ∀ j, j < 1664 → G33.checked g18_13 l18_13 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s18_13_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s18_13_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s18_13_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s18_13_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s18_13_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s18_13_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s18_13_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s18_13_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s18_13_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s18_13_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s18_13_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s18_13_1408 (by omega) (by omega)
  exact G33.readSpan s18_13_1536 (by omega) (by omega)

theorem shut18_13 : G33.Shut 11 (18, 13) :=
  G33.finish (G33.packCert g18_13 a18_13 e18_13) (by
    intro t ht
    simp [l18_13] at ht)

def g18_14 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 92646592514⟩,
  ⟨37, 31, 10, 6189514833⟩,
  ⟨61, 11, 9, 951009107527985⟩,
  ⟨61, 50, 9, 229108037791757344⟩,
  ⟨73, 27, 9, 1921965336199653982274⟩,
  ⟨73, 46, 9, 2704211633350644011086⟩,
  ⟨97, 22, 9, 12392103946405933399121402696⟩,
  ⟨97, 75, 9, 75573892214834200191837556003⟩,
  ⟨109, 33, 8, 8659239162015379701595123092510⟩,
  ⟨109, 76, 8, 155099816367266060234367385600265⟩,
  ⟨157, 28, 8, 29640512005498096571859009953190306038293761034⟩,
  ⟨157, 129, 8, 47546601979283158576221620361872195378455954166⟩,
  ⟨181, 19, 8, 431507125514672134076520193170112223949184272864396598⟩,
  ⟨181, 162, 8, 1565468859365490920407620876496074161536594313602553989⟩,
  ⟨193, 81, 8, 6510299407303118122357612304660779763599682284988173392976⟩,
  ⟨193, 112, 8, 1572411075061236609929733384720221613354752440818861654627⟩,
  ⟨229, 107, 7, 128535713971733737645857780730585145917659509189864086148292921311328⟩,
  ⟨229, 122, 7, 221159386965475402983039845055376383985224576735831243567617072989543⟩]

def l18_14 : List (Nat × Nat) := []

theorem a18_14 : (g18_14).all (G33.approved 18 14 11) = true := by decide +kernel

theorem s18_14_0 : G33.spanB (G33.checked g18_14 l18_14) 0 128 = true := by decide +kernel

theorem s18_14_128 : G33.spanB (G33.checked g18_14 l18_14) 128 128 = true := by decide +kernel

theorem s18_14_256 : G33.spanB (G33.checked g18_14 l18_14) 256 128 = true := by decide +kernel

theorem s18_14_384 : G33.spanB (G33.checked g18_14 l18_14) 384 128 = true := by decide +kernel

theorem s18_14_512 : G33.spanB (G33.checked g18_14 l18_14) 512 128 = true := by decide +kernel

theorem s18_14_640 : G33.spanB (G33.checked g18_14 l18_14) 640 128 = true := by decide +kernel

theorem s18_14_768 : G33.spanB (G33.checked g18_14 l18_14) 768 128 = true := by decide +kernel

theorem s18_14_896 : G33.spanB (G33.checked g18_14 l18_14) 896 128 = true := by decide +kernel

theorem s18_14_1024 : G33.spanB (G33.checked g18_14 l18_14) 1024 128 = true := by decide +kernel

theorem s18_14_1152 : G33.spanB (G33.checked g18_14 l18_14) 1152 128 = true := by decide +kernel

theorem s18_14_1280 : G33.spanB (G33.checked g18_14 l18_14) 1280 128 = true := by decide +kernel

theorem s18_14_1408 : G33.spanB (G33.checked g18_14 l18_14) 1408 128 = true := by decide +kernel

theorem s18_14_1536 : G33.spanB (G33.checked g18_14 l18_14) 1536 128 = true := by decide +kernel

theorem e18_14 : ∀ j, j < 1664 → G33.checked g18_14 l18_14 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s18_14_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s18_14_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s18_14_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s18_14_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s18_14_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s18_14_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s18_14_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s18_14_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s18_14_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s18_14_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s18_14_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s18_14_1408 (by omega) (by omega)
  exact G33.readSpan s18_14_1536 (by omega) (by omega)

theorem shut18_14 : G33.Shut 11 (18, 14) :=
  G33.finish (G33.packCert g18_14 a18_14 e18_14) (by
    intro t ht
    simp [l18_14] at ht)

def g18_15 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 73358778790⟩,
  ⟨37, 31, 10, 112495597832⟩,
  ⟨61, 11, 9, 1455791217086302987⟩,
  ⟨61, 50, 9, 563468302961936⟩,
  ⟨73, 27, 9, 2808880319038849756872⟩,
  ⟨73, 46, 9, 120606546741086521527⟩,
  ⟨97, 22, 9, 79800046049467778137407386132⟩,
  ⟨97, 75, 9, 20631850488791403607442564644⟩,
  ⟨109, 33, 8, 310666085778756597465528624240059⟩,
  ⟨109, 76, 8, 81290585001997024088047758150985⟩,
  ⟨157, 28, 8, 86672544322805049545506290753727260758884246066⟩,
  ⟨157, 129, 8, 418149559493080136083926237945378691818199680⟩,
  ⟨181, 19, 8, 769251888576280607373766043299348430727568924023636001⟩,
  ⟨181, 162, 8, 964147163972607382523551841860551337029334153500308649⟩,
  ⟨193, 81, 8, 3141898553476556515127198247949534283623563914411191968104⟩,
  ⟨193, 112, 8, 279012972286883631094957169053542765567984353284623704645⟩,
  ⟨229, 107, 7, 647293804205830171850567755340599949339308964717812838967619217344512⟩]

def l18_15 : List (Nat × Nat) := []

theorem a18_15 : (g18_15).all (G33.approved 18 15 11) = true := by decide +kernel

theorem s18_15_0 : G33.spanB (G33.checked g18_15 l18_15) 0 128 = true := by decide +kernel

theorem s18_15_128 : G33.spanB (G33.checked g18_15 l18_15) 128 128 = true := by decide +kernel

theorem s18_15_256 : G33.spanB (G33.checked g18_15 l18_15) 256 128 = true := by decide +kernel

theorem s18_15_384 : G33.spanB (G33.checked g18_15 l18_15) 384 128 = true := by decide +kernel

theorem s18_15_512 : G33.spanB (G33.checked g18_15 l18_15) 512 128 = true := by decide +kernel

theorem s18_15_640 : G33.spanB (G33.checked g18_15 l18_15) 640 128 = true := by decide +kernel

theorem s18_15_768 : G33.spanB (G33.checked g18_15 l18_15) 768 128 = true := by decide +kernel

theorem s18_15_896 : G33.spanB (G33.checked g18_15 l18_15) 896 128 = true := by decide +kernel

theorem s18_15_1024 : G33.spanB (G33.checked g18_15 l18_15) 1024 128 = true := by decide +kernel

theorem s18_15_1152 : G33.spanB (G33.checked g18_15 l18_15) 1152 128 = true := by decide +kernel

theorem s18_15_1280 : G33.spanB (G33.checked g18_15 l18_15) 1280 128 = true := by decide +kernel

theorem s18_15_1408 : G33.spanB (G33.checked g18_15 l18_15) 1408 128 = true := by decide +kernel

theorem s18_15_1536 : G33.spanB (G33.checked g18_15 l18_15) 1536 128 = true := by decide +kernel

theorem e18_15 : ∀ j, j < 1664 → G33.checked g18_15 l18_15 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s18_15_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s18_15_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s18_15_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s18_15_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s18_15_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s18_15_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s18_15_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s18_15_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s18_15_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s18_15_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s18_15_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s18_15_1408 (by omega) (by omega)
  exact G33.readSpan s18_15_1536 (by omega) (by omega)

theorem shut18_15 : G33.Shut 11 (18, 15) :=
  G33.finish (G33.packCert g18_15 a18_15 e18_15) (by
    intro t ht
    simp [l18_15] at ht)

def g18_16 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 109003164194⟩,
  ⟨37, 31, 10, 51666259040⟩,
  ⟨61, 11, 9, 226451025463193601⟩,
  ⟨61, 50, 9, 156662828856512512⟩,
  ⟨73, 27, 9, 609089407597419709724⟩,
  ⟨73, 46, 9, 2071387388616267469833⟩,
  ⟨97, 22, 9, 7740642303652554564063759637⟩,
  ⟨97, 75, 9, 95143076018432509207541579824⟩,
  ⟨109, 33, 8, 496981439532638650077817075168259⟩,
  ⟨109, 76, 8, 96351449870478498583225934587464⟩,
  ⟨157, 28, 8, 17171760983789924414197347742219294884913602590⟩,
  ⟨157, 129, 8, 6035187755523084791321832058165895662304514521⟩,
  ⟨181, 19, 8, 205805920331595352734530302209281873043354504688674377⟩,
  ⟨181, 162, 8, 791703236163664543256656357486876113395961156621305860⟩,
  ⟨193, 81, 8, 6338912787600592972544766439704584156109605215977970110988⟩,
  ⟨193, 112, 8, 768272828934573505858145617370652124589276702792607190566⟩,
  ⟨229, 107, 7, 489105030967362260707970080881089827363918187048278014314130549921568⟩,
  ⟨229, 122, 7, 35889106836388635711018563966705903900062203699857550230118727458896⟩]

def l18_16 : List (Nat × Nat) := []

theorem a18_16 : (g18_16).all (G33.approved 18 16 11) = true := by decide +kernel

theorem s18_16_0 : G33.spanB (G33.checked g18_16 l18_16) 0 128 = true := by decide +kernel

theorem s18_16_128 : G33.spanB (G33.checked g18_16 l18_16) 128 128 = true := by decide +kernel

theorem s18_16_256 : G33.spanB (G33.checked g18_16 l18_16) 256 128 = true := by decide +kernel

theorem s18_16_384 : G33.spanB (G33.checked g18_16 l18_16) 384 128 = true := by decide +kernel

theorem s18_16_512 : G33.spanB (G33.checked g18_16 l18_16) 512 128 = true := by decide +kernel

theorem s18_16_640 : G33.spanB (G33.checked g18_16 l18_16) 640 128 = true := by decide +kernel

theorem s18_16_768 : G33.spanB (G33.checked g18_16 l18_16) 768 128 = true := by decide +kernel

theorem s18_16_896 : G33.spanB (G33.checked g18_16 l18_16) 896 128 = true := by decide +kernel

theorem s18_16_1024 : G33.spanB (G33.checked g18_16 l18_16) 1024 128 = true := by decide +kernel

theorem s18_16_1152 : G33.spanB (G33.checked g18_16 l18_16) 1152 128 = true := by decide +kernel

theorem s18_16_1280 : G33.spanB (G33.checked g18_16 l18_16) 1280 128 = true := by decide +kernel

theorem s18_16_1408 : G33.spanB (G33.checked g18_16 l18_16) 1408 128 = true := by decide +kernel

theorem s18_16_1536 : G33.spanB (G33.checked g18_16 l18_16) 1536 128 = true := by decide +kernel

theorem e18_16 : ∀ j, j < 1664 → G33.checked g18_16 l18_16 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s18_16_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s18_16_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s18_16_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s18_16_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s18_16_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s18_16_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s18_16_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s18_16_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s18_16_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s18_16_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s18_16_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s18_16_1408 (by omega) (by omega)
  exact G33.readSpan s18_16_1536 (by omega) (by omega)

theorem shut18_16 : G33.Shut 11 (18, 16) :=
  G33.finish (G33.packCert g18_16 a18_16 e18_16) (by
    intro t ht
    simp [l18_16] at ht)

def g18_17 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 68766995050⟩,
  ⟨37, 31, 10, 43420090939⟩,
  ⟨61, 11, 9, 298751078958105122⟩,
  ⟨61, 50, 9, 75278037629529392⟩,
  ⟨73, 27, 9, 4983071160895038410896⟩,
  ⟨73, 46, 9, 2658639180022775181469⟩,
  ⟨97, 22, 9, 16540569887190709953213047124⟩,
  ⟨97, 75, 9, 56964747322276977756544207374⟩,
  ⟨109, 33, 8, 292595148110175388870228618290193⟩,
  ⟨109, 76, 8, 88990250625258916038749604761621⟩,
  ⟨157, 28, 8, 69138146639136521150107590202821269607917376525⟩,
  ⟨157, 129, 8, 7144806690456148772326990073539263760498848264⟩,
  ⟨181, 19, 8, 2423710967019794327378733053950065675967141739105583616⟩,
  ⟨181, 162, 8, 384456957443903258405822388134468997973234874999180854⟩,
  ⟨193, 81, 8, 4660031997586570448239803460767579618078884057451796530448⟩,
  ⟨193, 112, 8, 5308661196942310149702319988624384299591587488759710223011⟩,
  ⟨229, 107, 7, 1283589971412933163837739706056981799276150361632803215430485942478⟩,
  ⟨229, 122, 7, 541736484016901904151273000914484704592097320753747232434941666525840⟩]

def l18_17 : List (Nat × Nat) := []

theorem a18_17 : (g18_17).all (G33.approved 18 17 11) = true := by decide +kernel

theorem s18_17_0 : G33.spanB (G33.checked g18_17 l18_17) 0 128 = true := by decide +kernel

theorem s18_17_128 : G33.spanB (G33.checked g18_17 l18_17) 128 128 = true := by decide +kernel

theorem s18_17_256 : G33.spanB (G33.checked g18_17 l18_17) 256 128 = true := by decide +kernel

theorem s18_17_384 : G33.spanB (G33.checked g18_17 l18_17) 384 128 = true := by decide +kernel

theorem s18_17_512 : G33.spanB (G33.checked g18_17 l18_17) 512 128 = true := by decide +kernel

theorem s18_17_640 : G33.spanB (G33.checked g18_17 l18_17) 640 128 = true := by decide +kernel

theorem s18_17_768 : G33.spanB (G33.checked g18_17 l18_17) 768 128 = true := by decide +kernel

theorem s18_17_896 : G33.spanB (G33.checked g18_17 l18_17) 896 128 = true := by decide +kernel

theorem s18_17_1024 : G33.spanB (G33.checked g18_17 l18_17) 1024 128 = true := by decide +kernel

theorem s18_17_1152 : G33.spanB (G33.checked g18_17 l18_17) 1152 128 = true := by decide +kernel

theorem s18_17_1280 : G33.spanB (G33.checked g18_17 l18_17) 1280 128 = true := by decide +kernel

theorem s18_17_1408 : G33.spanB (G33.checked g18_17 l18_17) 1408 128 = true := by decide +kernel

theorem s18_17_1536 : G33.spanB (G33.checked g18_17 l18_17) 1536 128 = true := by decide +kernel

theorem e18_17 : ∀ j, j < 1664 → G33.checked g18_17 l18_17 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s18_17_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s18_17_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s18_17_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s18_17_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s18_17_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s18_17_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s18_17_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s18_17_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s18_17_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s18_17_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s18_17_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s18_17_1408 (by omega) (by omega)
  exact G33.readSpan s18_17_1536 (by omega) (by omega)

theorem shut18_17 : G33.Shut 11 (18, 17) :=
  G33.finish (G33.packCert g18_17 a18_17 e18_17) (by
    intro t ht
    simp [l18_17] at ht)

def g18_18 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 38836324496⟩,
  ⟨37, 31, 10, 996165284⟩,
  ⟨61, 11, 9, 883277358914093651⟩,
  ⟨61, 50, 9, 2657387869636897⟩,
  ⟨73, 27, 9, 5017531991240971229513⟩,
  ⟨73, 46, 9, 1411248103568632422181⟩,
  ⟨97, 22, 9, 124032571703676795661244776500⟩,
  ⟨97, 75, 9, 333780288764204729065763844⟩,
  ⟨109, 33, 8, 103005873014161969412406165913864⟩,
  ⟨109, 76, 8, 507863664736394783188921520016944⟩,
  ⟨157, 28, 8, 60594959039757944029283750801999348676381721154⟩,
  ⟨157, 129, 8, 23137050940460325282018507298678830075119675592⟩,
  ⟨181, 19, 8, 2733150253202620955920103674914141116207831041890731408⟩,
  ⟨181, 162, 8, 1061875330676870294448436695884624042578778707894286988⟩,
  ⟨193, 81, 8, 5153803457675287447737321137112176257509481340622493240729⟩,
  ⟨193, 112, 8, 8003252616260083938437277996488516459415358028175700754437⟩,
  ⟨229, 107, 7, 377860556662503836493177706857140453845019171646274428684230176407584⟩,
  ⟨229, 122, 7, 96847946694670317710575256739340160267867982257023054997726943877504⟩,
  ⟨241, 64, 7, 58725675280886533169081068969964197118214764385067579568865903190474772⟩]

def l18_18 : List (Nat × Nat) := []

theorem a18_18 : (g18_18).all (G33.approved 18 18 11) = true := by decide +kernel

theorem s18_18_0 : G33.spanB (G33.checked g18_18 l18_18) 0 128 = true := by decide +kernel

theorem s18_18_128 : G33.spanB (G33.checked g18_18 l18_18) 128 128 = true := by decide +kernel

theorem s18_18_256 : G33.spanB (G33.checked g18_18 l18_18) 256 128 = true := by decide +kernel

theorem s18_18_384 : G33.spanB (G33.checked g18_18 l18_18) 384 128 = true := by decide +kernel

theorem s18_18_512 : G33.spanB (G33.checked g18_18 l18_18) 512 128 = true := by decide +kernel

theorem s18_18_640 : G33.spanB (G33.checked g18_18 l18_18) 640 128 = true := by decide +kernel

theorem s18_18_768 : G33.spanB (G33.checked g18_18 l18_18) 768 128 = true := by decide +kernel

theorem s18_18_896 : G33.spanB (G33.checked g18_18 l18_18) 896 128 = true := by decide +kernel

theorem s18_18_1024 : G33.spanB (G33.checked g18_18 l18_18) 1024 128 = true := by decide +kernel

theorem s18_18_1152 : G33.spanB (G33.checked g18_18 l18_18) 1152 128 = true := by decide +kernel

theorem s18_18_1280 : G33.spanB (G33.checked g18_18 l18_18) 1280 128 = true := by decide +kernel

theorem s18_18_1408 : G33.spanB (G33.checked g18_18 l18_18) 1408 128 = true := by decide +kernel

theorem s18_18_1536 : G33.spanB (G33.checked g18_18 l18_18) 1536 128 = true := by decide +kernel

theorem e18_18 : ∀ j, j < 1664 → G33.checked g18_18 l18_18 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s18_18_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s18_18_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s18_18_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s18_18_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s18_18_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s18_18_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s18_18_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s18_18_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s18_18_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s18_18_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s18_18_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s18_18_1408 (by omega) (by omega)
  exact G33.readSpan s18_18_1536 (by omega) (by omega)

theorem shut18_18 : G33.Shut 11 (18, 18) :=
  G33.finish (G33.packCert g18_18 a18_18 e18_18) (by
    intro t ht
    simp [l18_18] at ht)

def g19_0 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 16743794376⟩,
  ⟨37, 31, 10, 16743794376⟩,
  ⟨61, 11, 9, 373253923845827346⟩,
  ⟨61, 50, 9, 373253923845827346⟩,
  ⟨73, 27, 9, 537558683001046698596⟩,
  ⟨73, 46, 9, 537558683001046698596⟩,
  ⟨97, 22, 9, 7583064110334916469439283667⟩,
  ⟨97, 75, 9, 7583064110334916469439283667⟩,
  ⟨109, 33, 8, 548204495640257580901981669031973⟩,
  ⟨109, 76, 8, 548204495640257580901981669031973⟩,
  ⟨157, 28, 8, 2677516908446715109978901400375893145193358808⟩,
  ⟨157, 129, 8, 2677516908446715109978901400375893145193358808⟩,
  ⟨181, 19, 8, 143704887524031969295313018832700063066410783286003109⟩,
  ⟨181, 162, 8, 143704887524031969295313018832700063066410783286003109⟩,
  ⟨193, 81, 8, 5232823652585093364371265604761155913190632262439113232386⟩,
  ⟨193, 112, 8, 5232823652585093364371265604761155913190632262439113232386⟩,
  ⟨229, 107, 7, 216963140889538742595362319382874328292536830729922900116202108195360⟩,
  ⟨229, 122, 7, 216963140889538742595362319382874328292536830729922900116202108195360⟩]

def l19_0 : List (Nat × Nat) := []

theorem a19_0 : (g19_0).all (G33.approved 19 0 11) = true := by decide +kernel

theorem s19_0_0 : G33.spanB (G33.checked g19_0 l19_0) 0 128 = true := by decide +kernel

theorem s19_0_128 : G33.spanB (G33.checked g19_0 l19_0) 128 128 = true := by decide +kernel

theorem s19_0_256 : G33.spanB (G33.checked g19_0 l19_0) 256 128 = true := by decide +kernel

theorem s19_0_384 : G33.spanB (G33.checked g19_0 l19_0) 384 128 = true := by decide +kernel

theorem s19_0_512 : G33.spanB (G33.checked g19_0 l19_0) 512 128 = true := by decide +kernel

theorem s19_0_640 : G33.spanB (G33.checked g19_0 l19_0) 640 128 = true := by decide +kernel

theorem s19_0_768 : G33.spanB (G33.checked g19_0 l19_0) 768 128 = true := by decide +kernel

theorem s19_0_896 : G33.spanB (G33.checked g19_0 l19_0) 896 128 = true := by decide +kernel

theorem s19_0_1024 : G33.spanB (G33.checked g19_0 l19_0) 1024 128 = true := by decide +kernel

theorem s19_0_1152 : G33.spanB (G33.checked g19_0 l19_0) 1152 128 = true := by decide +kernel

theorem s19_0_1280 : G33.spanB (G33.checked g19_0 l19_0) 1280 128 = true := by decide +kernel

theorem s19_0_1408 : G33.spanB (G33.checked g19_0 l19_0) 1408 128 = true := by decide +kernel

theorem s19_0_1536 : G33.spanB (G33.checked g19_0 l19_0) 1536 128 = true := by decide +kernel

theorem e19_0 : ∀ j, j < 1664 → G33.checked g19_0 l19_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s19_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s19_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s19_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s19_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s19_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s19_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s19_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s19_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s19_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s19_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s19_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s19_0_1408 (by omega) (by omega)
  exact G33.readSpan s19_0_1536 (by omega) (by omega)

theorem shut19_0 : G33.Shut 11 (19, 0) :=
  G33.finish (G33.packCert g19_0 a19_0 e19_0) (by
    intro t ht
    simp [l19_0] at ht)

def g19_1 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 46006609920⟩,
  ⟨37, 31, 10, 52078859674⟩,
  ⟨61, 11, 9, 432490754021135874⟩,
  ⟨61, 50, 9, 892847448017338947⟩,
  ⟨73, 27, 9, 1337727298461317206153⟩,
  ⟨73, 46, 9, 4792717408779564237459⟩,
  ⟨97, 22, 9, 69614881227398585202097788232⟩,
  ⟨97, 75, 9, 1245755740652270699663333040⟩,
  ⟨109, 33, 8, 20653804141633892945455143798940⟩,
  ⟨109, 76, 8, 332293011063157393407025756703258⟩,
  ⟨157, 28, 8, 9038510245344620851761653413970217874957164842⟩,
  ⟨157, 129, 8, 12335908458045321267815582980605774743510452242⟩,
  ⟨181, 19, 8, 1061875330676870294448436695884624042578778707894286988⟩,
  ⟨181, 162, 8, 1712091608798303891525049635445134136024765850412646883⟩,
  ⟨193, 81, 8, 198460160230098384491853512105580275451547989475601853826⟩,
  ⟨193, 112, 8, 332585480859667782587200886657650396281003204464527810672⟩,
  ⟨229, 107, 7, 168927634908834341071323425342505266262094254577017918235436613635078⟩,
  ⟨229, 122, 7, 1900786009329024676837785161249083544471451960201213553150319926629⟩]

def l19_1 : List (Nat × Nat) := []

theorem a19_1 : (g19_1).all (G33.approved 19 1 11) = true := by decide +kernel

theorem s19_1_0 : G33.spanB (G33.checked g19_1 l19_1) 0 128 = true := by decide +kernel

theorem s19_1_128 : G33.spanB (G33.checked g19_1 l19_1) 128 128 = true := by decide +kernel

theorem s19_1_256 : G33.spanB (G33.checked g19_1 l19_1) 256 128 = true := by decide +kernel

theorem s19_1_384 : G33.spanB (G33.checked g19_1 l19_1) 384 128 = true := by decide +kernel

theorem s19_1_512 : G33.spanB (G33.checked g19_1 l19_1) 512 128 = true := by decide +kernel

theorem s19_1_640 : G33.spanB (G33.checked g19_1 l19_1) 640 128 = true := by decide +kernel

theorem s19_1_768 : G33.spanB (G33.checked g19_1 l19_1) 768 128 = true := by decide +kernel

theorem s19_1_896 : G33.spanB (G33.checked g19_1 l19_1) 896 128 = true := by decide +kernel

theorem s19_1_1024 : G33.spanB (G33.checked g19_1 l19_1) 1024 128 = true := by decide +kernel

theorem s19_1_1152 : G33.spanB (G33.checked g19_1 l19_1) 1152 128 = true := by decide +kernel

theorem s19_1_1280 : G33.spanB (G33.checked g19_1 l19_1) 1280 128 = true := by decide +kernel

theorem s19_1_1408 : G33.spanB (G33.checked g19_1 l19_1) 1408 128 = true := by decide +kernel

theorem s19_1_1536 : G33.spanB (G33.checked g19_1 l19_1) 1536 128 = true := by decide +kernel

theorem e19_1 : ∀ j, j < 1664 → G33.checked g19_1 l19_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s19_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s19_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s19_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s19_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s19_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s19_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s19_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s19_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s19_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s19_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s19_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s19_1_1408 (by omega) (by omega)
  exact G33.readSpan s19_1_1536 (by omega) (by omega)

theorem shut19_1 : G33.Shut 11 (19, 1) :=
  G33.finish (G33.packCert g19_1 a19_1 e19_1) (by
    intro t ht
    simp [l19_1] at ht)

end QEG

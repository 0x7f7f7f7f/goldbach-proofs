import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 25+17i, 25+18i, 25+19i, 25+20i, 25+21i, 25+22i, 25+23i, 25+24i, 25+25i, 26+0i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g25_17 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 40139601664⟩,
  ⟨37, 31, 10, 73358778790⟩,
  ⟨61, 11, 9, 1935033886583836892⟩,
  ⟨61, 50, 9, 1790210581310342348⟩,
  ⟨73, 27, 9, 1337727298461317206153⟩,
  ⟨73, 46, 9, 4780626548345253554920⟩,
  ⟨97, 22, 9, 154123879919147898556244495052⟩,
  ⟨97, 75, 9, 80653543111842362554224910376⟩,
  ⟨109, 33, 8, 94768049934157039347237984145417⟩,
  ⟨109, 76, 8, 1473192199461777888997328066188⟩,
  ⟨157, 28, 8, 18592810757260305444886592994398907786356660040⟩,
  ⟨157, 129, 8, 3573827643495117860589795175948182314311290452⟩,
  ⟨181, 19, 8, 12092844741756913115213456356567457679268430352534754⟩,
  ⟨181, 162, 8, 982690876399121033385451629438339533814740245161517579⟩,
  ⟨193, 81, 8, 3191467609915316690725336060831179122674188331918928257696⟩,
  ⟨193, 112, 8, 6333426932836344403005790149735012575068016990735764489749⟩,
  ⟨229, 107, 7, 539206959761779546438804539769601890458930792786330111612141692322002⟩,
  ⟨229, 122, 7, 14640117122704073064745479330707829635208345731722198842297004755464⟩]

def l25_17 : List (Nat × Nat) := []

theorem a25_17 : (g25_17).all (G33.approved 25 17 11) = true := by decide +kernel

theorem s25_17_0 : G33.spanB (G33.checked g25_17 l25_17) 0 128 = true := by decide +kernel

theorem s25_17_128 : G33.spanB (G33.checked g25_17 l25_17) 128 128 = true := by decide +kernel

theorem s25_17_256 : G33.spanB (G33.checked g25_17 l25_17) 256 128 = true := by decide +kernel

theorem s25_17_384 : G33.spanB (G33.checked g25_17 l25_17) 384 128 = true := by decide +kernel

theorem s25_17_512 : G33.spanB (G33.checked g25_17 l25_17) 512 128 = true := by decide +kernel

theorem s25_17_640 : G33.spanB (G33.checked g25_17 l25_17) 640 128 = true := by decide +kernel

theorem s25_17_768 : G33.spanB (G33.checked g25_17 l25_17) 768 128 = true := by decide +kernel

theorem s25_17_896 : G33.spanB (G33.checked g25_17 l25_17) 896 128 = true := by decide +kernel

theorem s25_17_1024 : G33.spanB (G33.checked g25_17 l25_17) 1024 128 = true := by decide +kernel

theorem s25_17_1152 : G33.spanB (G33.checked g25_17 l25_17) 1152 128 = true := by decide +kernel

theorem s25_17_1280 : G33.spanB (G33.checked g25_17 l25_17) 1280 128 = true := by decide +kernel

theorem s25_17_1408 : G33.spanB (G33.checked g25_17 l25_17) 1408 128 = true := by decide +kernel

theorem s25_17_1536 : G33.spanB (G33.checked g25_17 l25_17) 1536 128 = true := by decide +kernel

theorem e25_17 : ∀ j, j < 1664 → G33.checked g25_17 l25_17 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s25_17_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s25_17_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s25_17_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s25_17_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s25_17_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s25_17_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s25_17_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s25_17_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s25_17_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s25_17_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s25_17_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s25_17_1408 (by omega) (by omega)
  exact G33.readSpan s25_17_1536 (by omega) (by omega)

theorem shut25_17 : G33.Shut 11 (25, 17) :=
  G33.finish (G33.packCert g25_17 a25_17 e25_17) (by
    intro t ht
    simp [l25_17] at ht)

def g25_18 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 9742504996⟩,
  ⟨37, 31, 10, 92646592514⟩,
  ⟨61, 11, 9, 921013671251281606⟩,
  ⟨61, 50, 9, 594483983952249920⟩,
  ⟨73, 27, 9, 6041388139249378920331⟩,
  ⟨73, 46, 9, 8339802586311690293848⟩,
  ⟨97, 22, 9, 61976545553843485344011956227⟩,
  ⟨97, 75, 9, 41554334370764415599890547904⟩,
  ⟨109, 33, 8, 93274004336369293244742506709192⟩,
  ⟨109, 76, 8, 185881820950257193734588691678728⟩,
  ⟨157, 28, 8, 21766796057116226870033928946267383021224100441⟩,
  ⟨157, 129, 8, 94223858736210832302234038351833786870132726641⟩,
  ⟨181, 19, 8, 48662501067352160436090355212018296692052883270864641⟩,
  ⟨181, 162, 8, 2183887601488727041071820033794612577819443071008516536⟩,
  ⟨193, 81, 8, 3534618845606636358367404294962689549844913594803430703456⟩,
  ⟨193, 112, 8, 9145951794389680257493343372751961705489520105501277328288⟩,
  ⟨229, 107, 7, 338054414611422788311890752505170416447840760219001028415649354224604⟩,
  ⟨229, 122, 7, 11511629709801915896299611495351882069045437443488961653808165438274⟩,
  ⟨241, 64, 7, 401941532119517981307461823187758863301202121296106524419678404813685249⟩]

def l25_18 : List (Nat × Nat) := []

theorem a25_18 : (g25_18).all (G33.approved 25 18 11) = true := by decide +kernel

theorem s25_18_0 : G33.spanB (G33.checked g25_18 l25_18) 0 128 = true := by decide +kernel

theorem s25_18_128 : G33.spanB (G33.checked g25_18 l25_18) 128 128 = true := by decide +kernel

theorem s25_18_256 : G33.spanB (G33.checked g25_18 l25_18) 256 128 = true := by decide +kernel

theorem s25_18_384 : G33.spanB (G33.checked g25_18 l25_18) 384 128 = true := by decide +kernel

theorem s25_18_512 : G33.spanB (G33.checked g25_18 l25_18) 512 128 = true := by decide +kernel

theorem s25_18_640 : G33.spanB (G33.checked g25_18 l25_18) 640 128 = true := by decide +kernel

theorem s25_18_768 : G33.spanB (G33.checked g25_18 l25_18) 768 128 = true := by decide +kernel

theorem s25_18_896 : G33.spanB (G33.checked g25_18 l25_18) 896 128 = true := by decide +kernel

theorem s25_18_1024 : G33.spanB (G33.checked g25_18 l25_18) 1024 128 = true := by decide +kernel

theorem s25_18_1152 : G33.spanB (G33.checked g25_18 l25_18) 1152 128 = true := by decide +kernel

theorem s25_18_1280 : G33.spanB (G33.checked g25_18 l25_18) 1280 128 = true := by decide +kernel

theorem s25_18_1408 : G33.spanB (G33.checked g25_18 l25_18) 1408 128 = true := by decide +kernel

theorem s25_18_1536 : G33.spanB (G33.checked g25_18 l25_18) 1536 128 = true := by decide +kernel

theorem e25_18 : ∀ j, j < 1664 → G33.checked g25_18 l25_18 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s25_18_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s25_18_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s25_18_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s25_18_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s25_18_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s25_18_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s25_18_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s25_18_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s25_18_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s25_18_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s25_18_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s25_18_1408 (by omega) (by omega)
  exact G33.readSpan s25_18_1536 (by omega) (by omega)

theorem shut25_18 : G33.Shut 11 (25, 18) :=
  G33.finish (G33.packCert g25_18 a25_18 e25_18) (by
    intro t ht
    simp [l25_18] at ht)

def g25_19 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 92646592514⟩,
  ⟨37, 31, 10, 9742504996⟩,
  ⟨61, 11, 9, 38299293966401668⟩,
  ⟨61, 50, 9, 1195726597358092429⟩,
  ⟨73, 27, 9, 1256724517122068481097⟩,
  ⟨73, 46, 9, 1939225320601191276686⟩,
  ⟨97, 22, 9, 2359979832649184347942887687⟩,
  ⟨97, 75, 9, 108479940831253760641556534928⟩,
  ⟨109, 33, 8, 203040119791100419818609037750665⟩,
  ⟨109, 76, 8, 20653804141633892945455143798940⟩,
  ⟨157, 28, 8, 14831407133415125868589184956769871822154898048⟩,
  ⟨157, 129, 8, 48659545729127077580830555680716880219604009088⟩,
  ⟨181, 19, 8, 289612817228668217978422486522393428274382363141940874⟩,
  ⟨181, 162, 8, 1608079451710666112026880558041226705692837672785218311⟩,
  ⟨193, 81, 8, 3433288755310700582451327878940558926126939936247639187977⟩,
  ⟨193, 112, 8, 883607526778122313092264319328957992630698328776717128344⟩,
  ⟨229, 107, 7, 58412019963438138701831449843478078229036172150286995365644302263360⟩]

def l25_19 : List (Nat × Nat) := []

theorem a25_19 : (g25_19).all (G33.approved 25 19 11) = true := by decide +kernel

theorem s25_19_0 : G33.spanB (G33.checked g25_19 l25_19) 0 128 = true := by decide +kernel

theorem s25_19_128 : G33.spanB (G33.checked g25_19 l25_19) 128 128 = true := by decide +kernel

theorem s25_19_256 : G33.spanB (G33.checked g25_19 l25_19) 256 128 = true := by decide +kernel

theorem s25_19_384 : G33.spanB (G33.checked g25_19 l25_19) 384 128 = true := by decide +kernel

theorem s25_19_512 : G33.spanB (G33.checked g25_19 l25_19) 512 128 = true := by decide +kernel

theorem s25_19_640 : G33.spanB (G33.checked g25_19 l25_19) 640 128 = true := by decide +kernel

theorem s25_19_768 : G33.spanB (G33.checked g25_19 l25_19) 768 128 = true := by decide +kernel

theorem s25_19_896 : G33.spanB (G33.checked g25_19 l25_19) 896 128 = true := by decide +kernel

theorem s25_19_1024 : G33.spanB (G33.checked g25_19 l25_19) 1024 128 = true := by decide +kernel

theorem s25_19_1152 : G33.spanB (G33.checked g25_19 l25_19) 1152 128 = true := by decide +kernel

theorem s25_19_1280 : G33.spanB (G33.checked g25_19 l25_19) 1280 128 = true := by decide +kernel

theorem s25_19_1408 : G33.spanB (G33.checked g25_19 l25_19) 1408 128 = true := by decide +kernel

theorem s25_19_1536 : G33.spanB (G33.checked g25_19 l25_19) 1536 128 = true := by decide +kernel

theorem e25_19 : ∀ j, j < 1664 → G33.checked g25_19 l25_19 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s25_19_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s25_19_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s25_19_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s25_19_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s25_19_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s25_19_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s25_19_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s25_19_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s25_19_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s25_19_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s25_19_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s25_19_1408 (by omega) (by omega)
  exact G33.readSpan s25_19_1536 (by omega) (by omega)

theorem shut25_19 : G33.Shut 11 (25, 19) :=
  G33.finish (G33.packCert g25_19 a25_19 e25_19) (by
    intro t ht
    simp [l25_19] at ht)

def g25_20 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 73358778790⟩,
  ⟨37, 31, 10, 40139601664⟩,
  ⟨61, 11, 9, 882714377284879939⟩,
  ⟨61, 50, 9, 216317917686509568⟩,
  ⟨73, 27, 9, 2827013329070809191136⟩,
  ⟨73, 46, 9, 1721965954347017982722⟩,
  ⟨97, 22, 9, 15233665989302943319289233425⟩,
  ⟨97, 75, 9, 13661774442040416696836605057⟩,
  ⟨109, 33, 8, 63125421453005259892399314375718⟩,
  ⟨109, 76, 8, 548204495640257580901981669031973⟩,
  ⟨157, 28, 8, 12889899778167960375314899983007821988957798920⟩,
  ⟨157, 129, 8, 4109360979752849092444928892710450074568442017⟩,
  ⟨181, 19, 8, 2318270811853987115747444463242098646214987756261610564⟩,
  ⟨181, 162, 8, 1894866154930446922773647398620324873350816677954724143⟩,
  ⟨193, 81, 8, 6811176506374782928637776781975183337634960630330212155426⟩,
  ⟨193, 112, 8, 516630621819349264866632957128366949143866149329100624132⟩,
  ⟨229, 107, 7, 64510662997231620292879950488629528283803947356620009173500663687169⟩]

def l25_20 : List (Nat × Nat) := []

theorem a25_20 : (g25_20).all (G33.approved 25 20 11) = true := by decide +kernel

theorem s25_20_0 : G33.spanB (G33.checked g25_20 l25_20) 0 128 = true := by decide +kernel

theorem s25_20_128 : G33.spanB (G33.checked g25_20 l25_20) 128 128 = true := by decide +kernel

theorem s25_20_256 : G33.spanB (G33.checked g25_20 l25_20) 256 128 = true := by decide +kernel

theorem s25_20_384 : G33.spanB (G33.checked g25_20 l25_20) 384 128 = true := by decide +kernel

theorem s25_20_512 : G33.spanB (G33.checked g25_20 l25_20) 512 128 = true := by decide +kernel

theorem s25_20_640 : G33.spanB (G33.checked g25_20 l25_20) 640 128 = true := by decide +kernel

theorem s25_20_768 : G33.spanB (G33.checked g25_20 l25_20) 768 128 = true := by decide +kernel

theorem s25_20_896 : G33.spanB (G33.checked g25_20 l25_20) 896 128 = true := by decide +kernel

theorem s25_20_1024 : G33.spanB (G33.checked g25_20 l25_20) 1024 128 = true := by decide +kernel

theorem s25_20_1152 : G33.spanB (G33.checked g25_20 l25_20) 1152 128 = true := by decide +kernel

theorem s25_20_1280 : G33.spanB (G33.checked g25_20 l25_20) 1280 128 = true := by decide +kernel

theorem s25_20_1408 : G33.spanB (G33.checked g25_20 l25_20) 1408 128 = true := by decide +kernel

theorem s25_20_1536 : G33.spanB (G33.checked g25_20 l25_20) 1536 128 = true := by decide +kernel

theorem e25_20 : ∀ j, j < 1664 → G33.checked g25_20 l25_20 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s25_20_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s25_20_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s25_20_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s25_20_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s25_20_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s25_20_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s25_20_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s25_20_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s25_20_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s25_20_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s25_20_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s25_20_1408 (by omega) (by omega)
  exact G33.readSpan s25_20_1536 (by omega) (by omega)

theorem shut25_20 : G33.Shut 11 (25, 20) :=
  G33.finish (G33.packCert g25_20 a25_20 e25_20) (by
    intro t ht
    simp [l25_20] at ht)

def g25_21 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 109003164194⟩,
  ⟨37, 31, 10, 99053997589⟩,
  ⟨61, 11, 9, 950596522229808⟩,
  ⟨61, 50, 9, 1276035479590248621⟩,
  ⟨73, 27, 9, 5405527654548002844419⟩,
  ⟨73, 46, 9, 4870491368889959854168⟩,
  ⟨97, 22, 9, 81817274408584801207200017408⟩,
  ⟨97, 75, 9, 90759506429972815969912382660⟩,
  ⟨109, 33, 8, 83072026981828461281936474768931⟩,
  ⟨109, 76, 8, 332293011063157393407025756703258⟩,
  ⟨157, 28, 8, 23137050940460325282018507298678830075119675592⟩,
  ⟨157, 129, 8, 286969738518145824185845020107450112542842883⟩,
  ⟨181, 19, 8, 246246025593207103913848564552318578873979138553772842⟩,
  ⟨181, 162, 8, 851649317164035586777671328980552788710755550396713314⟩,
  ⟨193, 81, 8, 7169235657102846044463373358438802592960436708141817172131⟩,
  ⟨193, 112, 8, 638498871393092776601832494085686576617623554818363854884⟩,
  ⟨229, 107, 7, 297667661463054452760952140929686375124248550514049547668258669675398⟩,
  ⟨229, 122, 7, 620788097804829667170138267871890807618113853038498047764328010553875⟩]

def l25_21 : List (Nat × Nat) := []

theorem a25_21 : (g25_21).all (G33.approved 25 21 11) = true := by decide +kernel

theorem s25_21_0 : G33.spanB (G33.checked g25_21 l25_21) 0 128 = true := by decide +kernel

theorem s25_21_128 : G33.spanB (G33.checked g25_21 l25_21) 128 128 = true := by decide +kernel

theorem s25_21_256 : G33.spanB (G33.checked g25_21 l25_21) 256 128 = true := by decide +kernel

theorem s25_21_384 : G33.spanB (G33.checked g25_21 l25_21) 384 128 = true := by decide +kernel

theorem s25_21_512 : G33.spanB (G33.checked g25_21 l25_21) 512 128 = true := by decide +kernel

theorem s25_21_640 : G33.spanB (G33.checked g25_21 l25_21) 640 128 = true := by decide +kernel

theorem s25_21_768 : G33.spanB (G33.checked g25_21 l25_21) 768 128 = true := by decide +kernel

theorem s25_21_896 : G33.spanB (G33.checked g25_21 l25_21) 896 128 = true := by decide +kernel

theorem s25_21_1024 : G33.spanB (G33.checked g25_21 l25_21) 1024 128 = true := by decide +kernel

theorem s25_21_1152 : G33.spanB (G33.checked g25_21 l25_21) 1152 128 = true := by decide +kernel

theorem s25_21_1280 : G33.spanB (G33.checked g25_21 l25_21) 1280 128 = true := by decide +kernel

theorem s25_21_1408 : G33.spanB (G33.checked g25_21 l25_21) 1408 128 = true := by decide +kernel

theorem s25_21_1536 : G33.spanB (G33.checked g25_21 l25_21) 1536 128 = true := by decide +kernel

theorem e25_21 : ∀ j, j < 1664 → G33.checked g25_21 l25_21 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s25_21_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s25_21_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s25_21_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s25_21_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s25_21_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s25_21_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s25_21_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s25_21_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s25_21_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s25_21_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s25_21_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s25_21_1408 (by omega) (by omega)
  exact G33.readSpan s25_21_1536 (by omega) (by omega)

theorem shut25_21 : G33.Shut 11 (25, 21) :=
  G33.finish (G33.packCert g25_21 a25_21 e25_21) (by
    intro t ht
    simp [l25_21] at ht)

def g25_22 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 68766995050⟩,
  ⟨37, 31, 10, 6648789004⟩,
  ⟨61, 11, 9, 955159924716972899⟩,
  ⟨61, 50, 9, 1239618005210603529⟩,
  ⟨73, 27, 9, 6826606703815942367232⟩,
  ⟨73, 46, 9, 1435640605801000896612⟩,
  ⟨97, 22, 9, 4048090183411913345354361820⟩,
  ⟨97, 75, 9, 124032571703676795661244776500⟩,
  ⟨109, 33, 8, 49557337521901917381752095116168⟩,
  ⟨109, 76, 8, 1592051782192587488153697042544⟩,
  ⟨157, 28, 8, 7144806690456148772326990073539263760498848264⟩,
  ⟨157, 129, 8, 17737507640275085443154918531622904214325862664⟩,
  ⟨181, 19, 8, 1797401528421415455153887561665167144537155215168659720⟩,
  ⟨181, 162, 8, 223041226405414997767700491542988542748794115550408719⟩,
  ⟨193, 81, 8, 394120182721641693261075600677018428623534076619035128086⟩,
  ⟨193, 112, 8, 1595375759586535173803913716530733326916549334536721432773⟩,
  ⟨229, 107, 7, 539463046919940341877736909236024145852756375453152102450956021269192⟩]

def l25_22 : List (Nat × Nat) := []

theorem a25_22 : (g25_22).all (G33.approved 25 22 11) = true := by decide +kernel

theorem s25_22_0 : G33.spanB (G33.checked g25_22 l25_22) 0 128 = true := by decide +kernel

theorem s25_22_128 : G33.spanB (G33.checked g25_22 l25_22) 128 128 = true := by decide +kernel

theorem s25_22_256 : G33.spanB (G33.checked g25_22 l25_22) 256 128 = true := by decide +kernel

theorem s25_22_384 : G33.spanB (G33.checked g25_22 l25_22) 384 128 = true := by decide +kernel

theorem s25_22_512 : G33.spanB (G33.checked g25_22 l25_22) 512 128 = true := by decide +kernel

theorem s25_22_640 : G33.spanB (G33.checked g25_22 l25_22) 640 128 = true := by decide +kernel

theorem s25_22_768 : G33.spanB (G33.checked g25_22 l25_22) 768 128 = true := by decide +kernel

theorem s25_22_896 : G33.spanB (G33.checked g25_22 l25_22) 896 128 = true := by decide +kernel

theorem s25_22_1024 : G33.spanB (G33.checked g25_22 l25_22) 1024 128 = true := by decide +kernel

theorem s25_22_1152 : G33.spanB (G33.checked g25_22 l25_22) 1152 128 = true := by decide +kernel

theorem s25_22_1280 : G33.spanB (G33.checked g25_22 l25_22) 1280 128 = true := by decide +kernel

theorem s25_22_1408 : G33.spanB (G33.checked g25_22 l25_22) 1408 128 = true := by decide +kernel

theorem s25_22_1536 : G33.spanB (G33.checked g25_22 l25_22) 1536 128 = true := by decide +kernel

theorem e25_22 : ∀ j, j < 1664 → G33.checked g25_22 l25_22 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s25_22_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s25_22_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s25_22_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s25_22_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s25_22_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s25_22_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s25_22_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s25_22_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s25_22_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s25_22_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s25_22_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s25_22_1408 (by omega) (by omega)
  exact G33.readSpan s25_22_1536 (by omega) (by omega)

theorem shut25_22 : G33.Shut 11 (25, 22) :=
  G33.finish (G33.packCert g25_22 a25_22 e25_22) (by
    intro t ht
    simp [l25_22] at ht)

def g25_23 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 38836324496⟩,
  ⟨37, 31, 10, 17822688022⟩,
  ⟨61, 11, 9, 288618383766719267⟩,
  ⟨61, 50, 9, 289180989854859826⟩,
  ⟨73, 27, 9, 1296701423000696435908⟩,
  ⟨73, 46, 9, 4178775910927485927952⟩,
  ⟨97, 22, 9, 60780976050897307662650967095⟩,
  ⟨97, 75, 9, 16540569887190709953213047124⟩,
  ⟨109, 33, 8, 409055011240080379586510135369760⟩,
  ⟨109, 76, 8, 630657412181985197278546755240300⟩,
  ⟨157, 28, 8, 6035187755523084791321832058165895662304514521⟩,
  ⟨157, 129, 8, 102851521791614191776200667606446033834162332944⟩,
  ⟨181, 19, 8, 395657909170431588809173223572044970816381333820147922⟩,
  ⟨181, 162, 8, 1569163646467588354322701462828113542158809339175436896⟩,
  ⟨193, 81, 8, 6891280263122027524609778384270328079231314425802434809865⟩,
  ⟨193, 112, 8, 6669732477125460657635336568179160969193887575923140611746⟩,
  ⟨229, 107, 7, 249460586564370602997122988851978875685660950350276676724521268421528⟩,
  ⟨229, 122, 7, 674529768748190691736394670789129769730270450786156598348732593341504⟩,
  ⟨241, 64, 7, 573839765483098202281159166413172659719060552634131365113561836985291040⟩,
  ⟨241, 177, 7, 2236311780540700725271093744342379359538183608637154474375934260235233813⟩]

def l25_23 : List (Nat × Nat) := []

theorem a25_23 : (g25_23).all (G33.approved 25 23 11) = true := by decide +kernel

theorem s25_23_0 : G33.spanB (G33.checked g25_23 l25_23) 0 128 = true := by decide +kernel

theorem s25_23_128 : G33.spanB (G33.checked g25_23 l25_23) 128 128 = true := by decide +kernel

theorem s25_23_256 : G33.spanB (G33.checked g25_23 l25_23) 256 128 = true := by decide +kernel

theorem s25_23_384 : G33.spanB (G33.checked g25_23 l25_23) 384 128 = true := by decide +kernel

theorem s25_23_512 : G33.spanB (G33.checked g25_23 l25_23) 512 128 = true := by decide +kernel

theorem s25_23_640 : G33.spanB (G33.checked g25_23 l25_23) 640 128 = true := by decide +kernel

theorem s25_23_768 : G33.spanB (G33.checked g25_23 l25_23) 768 128 = true := by decide +kernel

theorem s25_23_896 : G33.spanB (G33.checked g25_23 l25_23) 896 128 = true := by decide +kernel

theorem s25_23_1024 : G33.spanB (G33.checked g25_23 l25_23) 1024 128 = true := by decide +kernel

theorem s25_23_1152 : G33.spanB (G33.checked g25_23 l25_23) 1152 128 = true := by decide +kernel

theorem s25_23_1280 : G33.spanB (G33.checked g25_23 l25_23) 1280 128 = true := by decide +kernel

theorem s25_23_1408 : G33.spanB (G33.checked g25_23 l25_23) 1408 128 = true := by decide +kernel

theorem s25_23_1536 : G33.spanB (G33.checked g25_23 l25_23) 1536 128 = true := by decide +kernel

theorem e25_23 : ∀ j, j < 1664 → G33.checked g25_23 l25_23 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s25_23_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s25_23_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s25_23_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s25_23_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s25_23_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s25_23_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s25_23_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s25_23_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s25_23_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s25_23_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s25_23_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s25_23_1408 (by omega) (by omega)
  exact G33.readSpan s25_23_1536 (by omega) (by omega)

theorem shut25_23 : G33.Shut 11 (25, 23) :=
  G33.finish (G33.packCert g25_23 a25_23 e25_23) (by
    intro t ht
    simp [l25_23] at ht)

def g25_24 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 996165284⟩,
  ⟨37, 31, 10, 10742514593⟩,
  ⟨61, 11, 9, 1373745221078200328⟩,
  ⟨61, 50, 9, 468520613507764870⟩,
  ⟨73, 27, 9, 11309735114307971424⟩,
  ⟨73, 46, 9, 667438373662504325570⟩,
  ⟨97, 22, 9, 2561500789462583126999014944⟩,
  ⟨97, 75, 9, 7740642303652554564063759637⟩,
  ⟨109, 33, 8, 21391924433254921290867094802593⟩,
  ⟨109, 76, 8, 406561044132988341075257007825429⟩,
  ⟨157, 28, 8, 418149559493080136083926237945378691818199680⟩,
  ⟨157, 129, 8, 39452893448190953179229805500480066347646191488⟩,
  ⟨181, 19, 8, 2032213830686732935622787376674034001235587488203215440⟩,
  ⟨181, 162, 8, 15180803062035735668481170667796272001950285958663394⟩,
  ⟨193, 81, 8, 3360798639498861229389052622210197221800860386018638043969⟩,
  ⟨193, 112, 8, 6770974384158542211375110861369720573971564269077258639507⟩,
  ⟨229, 107, 7, 757783491324464741759469988947957758644841151562995046623859443218370⟩]

def l25_24 : List (Nat × Nat) := []

theorem a25_24 : (g25_24).all (G33.approved 25 24 11) = true := by decide +kernel

theorem s25_24_0 : G33.spanB (G33.checked g25_24 l25_24) 0 128 = true := by decide +kernel

theorem s25_24_128 : G33.spanB (G33.checked g25_24 l25_24) 128 128 = true := by decide +kernel

theorem s25_24_256 : G33.spanB (G33.checked g25_24 l25_24) 256 128 = true := by decide +kernel

theorem s25_24_384 : G33.spanB (G33.checked g25_24 l25_24) 384 128 = true := by decide +kernel

theorem s25_24_512 : G33.spanB (G33.checked g25_24 l25_24) 512 128 = true := by decide +kernel

theorem s25_24_640 : G33.spanB (G33.checked g25_24 l25_24) 640 128 = true := by decide +kernel

theorem s25_24_768 : G33.spanB (G33.checked g25_24 l25_24) 768 128 = true := by decide +kernel

theorem s25_24_896 : G33.spanB (G33.checked g25_24 l25_24) 896 128 = true := by decide +kernel

theorem s25_24_1024 : G33.spanB (G33.checked g25_24 l25_24) 1024 128 = true := by decide +kernel

theorem s25_24_1152 : G33.spanB (G33.checked g25_24 l25_24) 1152 128 = true := by decide +kernel

theorem s25_24_1280 : G33.spanB (G33.checked g25_24 l25_24) 1280 128 = true := by decide +kernel

theorem s25_24_1408 : G33.spanB (G33.checked g25_24 l25_24) 1408 128 = true := by decide +kernel

theorem s25_24_1536 : G33.spanB (G33.checked g25_24 l25_24) 1536 128 = true := by decide +kernel

theorem e25_24 : ∀ j, j < 1664 → G33.checked g25_24 l25_24 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s25_24_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s25_24_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s25_24_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s25_24_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s25_24_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s25_24_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s25_24_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s25_24_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s25_24_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s25_24_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s25_24_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s25_24_1408 (by omega) (by omega)
  exact G33.readSpan s25_24_1536 (by omega) (by omega)

theorem shut25_24 : G33.Shut 11 (25, 24) :=
  G33.finish (G33.packCert g25_24 a25_24 e25_24) (by
    intro t ht
    simp [l25_24] at ht)

def g25_25 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 43420090939⟩,
  ⟨37, 31, 10, 1393975625⟩,
  ⟨61, 11, 9, 1752474268973154392⟩,
  ⟨61, 50, 9, 12790083061022752⟩,
  ⟨73, 27, 9, 1411248103568632422181⟩,
  ⟨73, 46, 9, 1372442859284095565859⟩,
  ⟨97, 22, 9, 115219480978931831999397234234⟩,
  ⟨97, 75, 9, 79800046049467778137407386132⟩,
  ⟨109, 33, 8, 147124087283907972610722881629394⟩,
  ⟨109, 76, 8, 179145523669573597535401557533704⟩,
  ⟨157, 28, 8, 47546601979283158576221620361872195378455954166⟩,
  ⟨157, 129, 8, 120637292643061621030984932017296727439257152096⟩,
  ⟨181, 19, 8, 817881584254918839478076315015198320519072300111432454⟩,
  ⟨181, 162, 8, 106492322909228365795699316441324784288033326055954436⟩,
  ⟨193, 81, 8, 9852249250361331741695091817234262580356694437206512806880⟩,
  ⟨193, 112, 8, 10254050794492852096285122029005094490823465974429605765152⟩]

def l25_25 : List (Nat × Nat) := [(2607, 24007)]

theorem a25_25 : (g25_25).all (G33.approved 25 25 11) = true := by decide +kernel

theorem s25_25_0 : G33.spanB (G33.checked g25_25 l25_25) 0 128 = true := by decide +kernel

theorem s25_25_128 : G33.spanB (G33.checked g25_25 l25_25) 128 128 = true := by decide +kernel

theorem s25_25_256 : G33.spanB (G33.checked g25_25 l25_25) 256 128 = true := by decide +kernel

theorem s25_25_384 : G33.spanB (G33.checked g25_25 l25_25) 384 128 = true := by decide +kernel

theorem s25_25_512 : G33.spanB (G33.checked g25_25 l25_25) 512 128 = true := by decide +kernel

theorem s25_25_640 : G33.spanB (G33.checked g25_25 l25_25) 640 128 = true := by decide +kernel

theorem s25_25_768 : G33.spanB (G33.checked g25_25 l25_25) 768 128 = true := by decide +kernel

theorem s25_25_896 : G33.spanB (G33.checked g25_25 l25_25) 896 128 = true := by decide +kernel

theorem s25_25_1024 : G33.spanB (G33.checked g25_25 l25_25) 1024 128 = true := by decide +kernel

theorem s25_25_1152 : G33.spanB (G33.checked g25_25 l25_25) 1152 128 = true := by decide +kernel

theorem s25_25_1280 : G33.spanB (G33.checked g25_25 l25_25) 1280 128 = true := by decide +kernel

theorem s25_25_1408 : G33.spanB (G33.checked g25_25 l25_25) 1408 128 = true := by decide +kernel

theorem s25_25_1536 : G33.spanB (G33.checked g25_25 l25_25) 1536 128 = true := by decide +kernel

theorem e25_25 : ∀ j, j < 1664 → G33.checked g25_25 l25_25 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s25_25_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s25_25_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s25_25_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s25_25_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s25_25_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s25_25_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s25_25_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s25_25_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s25_25_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s25_25_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s25_25_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s25_25_1408 (by omega) (by omega)
  exact G33.readSpan s25_25_1536 (by omega) (by omega)

theorem shut25_25 : G33.Shut 11 (25, 25) :=
  G33.finish (G33.packCert g25_25 a25_25 e25_25) (by
    intro t ht
    simp only [l25_25, List.mem_cons, List.mem_nil_iff, or_false] at ht
    subst ht
    · unfold G33.Costs; exact ⟨0, 428, by norm_num, by norm_num⟩)

def g26_0 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 90415661193⟩,
  ⟨37, 31, 10, 90415661193⟩,
  ⟨61, 11, 9, 1492383756749522590⟩,
  ⟨61, 50, 9, 1492383756749522590⟩,
  ⟨73, 27, 9, 7683623140011668966528⟩,
  ⟨73, 46, 9, 7683623140011668966528⟩,
  ⟨97, 22, 9, 124032571703676795661244776500⟩,
  ⟨97, 75, 9, 124032571703676795661244776500⟩,
  ⟨109, 33, 8, 163452713362502187848955859767878⟩,
  ⟨109, 76, 8, 163452713362502187848955859767878⟩,
  ⟨157, 28, 8, 44075218538486492831127608421144692735441373060⟩,
  ⟨157, 129, 8, 44075218538486492831127608421144692735441373060⟩,
  ⟨181, 19, 8, 1608079451710666112026880558041226705692837672785218311⟩,
  ⟨181, 162, 8, 1608079451710666112026880558041226705692837672785218311⟩,
  ⟨193, 81, 8, 5106660620221257237799452669156556293884470431333336933416⟩,
  ⟨193, 112, 8, 5106660620221257237799452669156556293884470431333336933416⟩,
  ⟨229, 107, 7, 431367157670672127159841024197262631422430551363432665449898494670869⟩,
  ⟨229, 122, 7, 431367157670672127159841024197262631422430551363432665449898494670869⟩]

def l26_0 : List (Nat × Nat) := []

theorem a26_0 : (g26_0).all (G33.approved 26 0 11) = true := by decide +kernel

theorem s26_0_0 : G33.spanB (G33.checked g26_0 l26_0) 0 128 = true := by decide +kernel

theorem s26_0_128 : G33.spanB (G33.checked g26_0 l26_0) 128 128 = true := by decide +kernel

theorem s26_0_256 : G33.spanB (G33.checked g26_0 l26_0) 256 128 = true := by decide +kernel

theorem s26_0_384 : G33.spanB (G33.checked g26_0 l26_0) 384 128 = true := by decide +kernel

theorem s26_0_512 : G33.spanB (G33.checked g26_0 l26_0) 512 128 = true := by decide +kernel

theorem s26_0_640 : G33.spanB (G33.checked g26_0 l26_0) 640 128 = true := by decide +kernel

theorem s26_0_768 : G33.spanB (G33.checked g26_0 l26_0) 768 128 = true := by decide +kernel

theorem s26_0_896 : G33.spanB (G33.checked g26_0 l26_0) 896 128 = true := by decide +kernel

theorem s26_0_1024 : G33.spanB (G33.checked g26_0 l26_0) 1024 128 = true := by decide +kernel

theorem s26_0_1152 : G33.spanB (G33.checked g26_0 l26_0) 1152 128 = true := by decide +kernel

theorem s26_0_1280 : G33.spanB (G33.checked g26_0 l26_0) 1280 128 = true := by decide +kernel

theorem s26_0_1408 : G33.spanB (G33.checked g26_0 l26_0) 1408 128 = true := by decide +kernel

theorem s26_0_1536 : G33.spanB (G33.checked g26_0 l26_0) 1536 128 = true := by decide +kernel

theorem e26_0 : ∀ j, j < 1664 → G33.checked g26_0 l26_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s26_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s26_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s26_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s26_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s26_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s26_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s26_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s26_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s26_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s26_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s26_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s26_0_1408 (by omega) (by omega)
  exact G33.readSpan s26_0_1536 (by omega) (by omega)

theorem shut26_0 : G33.Shut 11 (26, 0) :=
  G33.finish (G33.packCert g26_0 a26_0 e26_0) (by
    intro t ht
    simp [l26_0] at ht)

end QEG

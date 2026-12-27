import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 10+7i, 10+8i, 10+9i, 10+10i, 11+0i, 11+1i, 11+2i, 11+3i, 11+4i, 11+5i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g10_7 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 38836324496⟩,
  ⟨37, 31, 10, 29356015634⟩,
  ⟨61, 11, 9, 1492383756749522590⟩,
  ⟨61, 50, 9, 12790083061022752⟩,
  ⟨73, 27, 9, 907479021627943821580⟩,
  ⟨73, 46, 9, 526495861070182812448⟩,
  ⟨97, 22, 9, 82703222778294630267965083657⟩,
  ⟨97, 75, 9, 45187490644878707223118759939⟩,
  ⟨109, 33, 8, 412522483768480279127951012797665⟩,
  ⟨109, 76, 8, 7731163579137463670203572158854⟩,
  ⟨157, 28, 8, 140574293957344065062580285532957594383249622793⟩,
  ⟨157, 129, 8, 117080722651824928168735947856846338473521750077⟩,
  ⟨181, 19, 8, 1181968988600877976559224135538290773363286860607593012⟩,
  ⟨181, 162, 8, 288109973656052596503399839765753092916960432958286476⟩,
  ⟨193, 81, 8, 8294680119785103068956489649290137098925028446906723801350⟩,
  ⟨193, 112, 8, 393157335111704125278494496944730969740655880252040472138⟩,
  ⟨229, 107, 7, 27829817685614744970089909318431130526695148833343054646919893033856⟩,
  ⟨229, 122, 7, 88426153906322296035524366084510376846969192808546273061510491410459⟩]

def l10_7 : List (Nat × Nat) := []

theorem a10_7 : (g10_7).all (G33.approved 10 7 11) = true := by decide +kernel

theorem s10_7_0 : G33.spanB (G33.checked g10_7 l10_7) 0 128 = true := by decide +kernel

theorem s10_7_128 : G33.spanB (G33.checked g10_7 l10_7) 128 128 = true := by decide +kernel

theorem s10_7_256 : G33.spanB (G33.checked g10_7 l10_7) 256 128 = true := by decide +kernel

theorem s10_7_384 : G33.spanB (G33.checked g10_7 l10_7) 384 128 = true := by decide +kernel

theorem s10_7_512 : G33.spanB (G33.checked g10_7 l10_7) 512 128 = true := by decide +kernel

theorem s10_7_640 : G33.spanB (G33.checked g10_7 l10_7) 640 128 = true := by decide +kernel

theorem s10_7_768 : G33.spanB (G33.checked g10_7 l10_7) 768 128 = true := by decide +kernel

theorem s10_7_896 : G33.spanB (G33.checked g10_7 l10_7) 896 128 = true := by decide +kernel

theorem s10_7_1024 : G33.spanB (G33.checked g10_7 l10_7) 1024 128 = true := by decide +kernel

theorem s10_7_1152 : G33.spanB (G33.checked g10_7 l10_7) 1152 128 = true := by decide +kernel

theorem s10_7_1280 : G33.spanB (G33.checked g10_7 l10_7) 1280 128 = true := by decide +kernel

theorem s10_7_1408 : G33.spanB (G33.checked g10_7 l10_7) 1408 128 = true := by decide +kernel

theorem s10_7_1536 : G33.spanB (G33.checked g10_7 l10_7) 1536 128 = true := by decide +kernel

theorem e10_7 : ∀ j, j < 1664 → G33.checked g10_7 l10_7 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s10_7_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s10_7_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s10_7_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s10_7_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s10_7_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s10_7_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s10_7_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s10_7_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s10_7_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s10_7_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s10_7_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s10_7_1408 (by omega) (by omega)
  exact G33.readSpan s10_7_1536 (by omega) (by omega)

theorem shut10_7 : G33.Shut 11 (10, 7) :=
  G33.finish (G33.packCert g10_7 a10_7 e10_7) (by
    intro t ht
    simp [l10_7] at ht)

def g10_8 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 996165284⟩,
  ⟨37, 31, 10, 104258352273⟩,
  ⟨61, 11, 9, 541141263267657367⟩,
  ⟨61, 50, 9, 669198516234592352⟩,
  ⟨73, 27, 9, 1372442859284095565859⟩,
  ⟨73, 46, 9, 1125416351094983473172⟩,
  ⟨97, 22, 9, 79385334689752081963403720601⟩,
  ⟨97, 75, 9, 99170617689733078878650162567⟩,
  ⟨109, 33, 8, 418649968486022692532834208370786⟩,
  ⟨109, 76, 8, 387026203330745492358455927798⟩,
  ⟨157, 28, 8, 54336119923456775618721436165909693437307404390⟩,
  ⟨157, 129, 8, 148837118838990163529424955224296534006054258690⟩,
  ⟨181, 19, 8, 901034879407239590086979665993215722649419920197681249⟩,
  ⟨181, 162, 8, 1916944110017549651368249934533729104789167819272340144⟩,
  ⟨193, 81, 8, 7312752382738812707783086532245837719235098453054689671328⟩,
  ⟨193, 112, 8, 1572496770836199929777184735059903921371170784895684929614⟩,
  ⟨229, 107, 7, 94874451887534896728832078525830305603523419130845694404889598431770⟩,
  ⟨229, 122, 7, 220774261992078465547643152572924666202818778563517462509503322096768⟩,
  ⟨241, 64, 7, 1043896783547514863966200819338094080453291280362519978132989831740747395⟩]

def l10_8 : List (Nat × Nat) := []

theorem a10_8 : (g10_8).all (G33.approved 10 8 11) = true := by decide +kernel

theorem s10_8_0 : G33.spanB (G33.checked g10_8 l10_8) 0 128 = true := by decide +kernel

theorem s10_8_128 : G33.spanB (G33.checked g10_8 l10_8) 128 128 = true := by decide +kernel

theorem s10_8_256 : G33.spanB (G33.checked g10_8 l10_8) 256 128 = true := by decide +kernel

theorem s10_8_384 : G33.spanB (G33.checked g10_8 l10_8) 384 128 = true := by decide +kernel

theorem s10_8_512 : G33.spanB (G33.checked g10_8 l10_8) 512 128 = true := by decide +kernel

theorem s10_8_640 : G33.spanB (G33.checked g10_8 l10_8) 640 128 = true := by decide +kernel

theorem s10_8_768 : G33.spanB (G33.checked g10_8 l10_8) 768 128 = true := by decide +kernel

theorem s10_8_896 : G33.spanB (G33.checked g10_8 l10_8) 896 128 = true := by decide +kernel

theorem s10_8_1024 : G33.spanB (G33.checked g10_8 l10_8) 1024 128 = true := by decide +kernel

theorem s10_8_1152 : G33.spanB (G33.checked g10_8 l10_8) 1152 128 = true := by decide +kernel

theorem s10_8_1280 : G33.spanB (G33.checked g10_8 l10_8) 1280 128 = true := by decide +kernel

theorem s10_8_1408 : G33.spanB (G33.checked g10_8 l10_8) 1408 128 = true := by decide +kernel

theorem s10_8_1536 : G33.spanB (G33.checked g10_8 l10_8) 1536 128 = true := by decide +kernel

theorem e10_8 : ∀ j, j < 1664 → G33.checked g10_8 l10_8 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s10_8_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s10_8_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s10_8_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s10_8_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s10_8_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s10_8_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s10_8_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s10_8_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s10_8_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s10_8_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s10_8_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s10_8_1408 (by omega) (by omega)
  exact G33.readSpan s10_8_1536 (by omega) (by omega)

theorem shut10_8 : G33.Shut 11 (10, 8) :=
  G33.finish (G33.packCert g10_8 a10_8 e10_8) (by
    intro t ht
    simp [l10_8] at ht)

def g10_9 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 43420090939⟩,
  ⟨37, 31, 10, 71555327024⟩,
  ⟨61, 11, 9, 217268926794037552⟩,
  ⟨61, 50, 9, 883277358914093651⟩,
  ⟨73, 27, 9, 667438373662504325570⟩,
  ⟨73, 46, 9, 2836197050213879858262⟩,
  ⟨97, 22, 9, 20440678486120149003908060548⟩,
  ⟨97, 75, 9, 22903857121004596615316605584⟩,
  ⟨109, 33, 8, 123608119730747906220096810254536⟩,
  ⟨109, 76, 8, 46220039428172553364249499969042⟩,
  ⟨157, 28, 8, 161828368952207117777248865154734591293585371138⟩,
  ⟨157, 129, 8, 74261572717700865581061119375073322030776751168⟩,
  ⟨181, 19, 8, 1712091608798303891525049635445134136024765850412646883⟩,
  ⟨181, 162, 8, 660458484692645411163809668856069966826165820250415580⟩,
  ⟨193, 81, 8, 883349053876602583646793227288405675150306135932491409969⟩,
  ⟨193, 112, 8, 2835572833062584309435180868051715023206695026813871403146⟩,
  ⟨229, 107, 7, 445300736412510206880743903107030139406681775611597699071257358314849⟩]

def l10_9 : List (Nat × Nat) := []

theorem a10_9 : (g10_9).all (G33.approved 10 9 11) = true := by decide +kernel

theorem s10_9_0 : G33.spanB (G33.checked g10_9 l10_9) 0 128 = true := by decide +kernel

theorem s10_9_128 : G33.spanB (G33.checked g10_9 l10_9) 128 128 = true := by decide +kernel

theorem s10_9_256 : G33.spanB (G33.checked g10_9 l10_9) 256 128 = true := by decide +kernel

theorem s10_9_384 : G33.spanB (G33.checked g10_9 l10_9) 384 128 = true := by decide +kernel

theorem s10_9_512 : G33.spanB (G33.checked g10_9 l10_9) 512 128 = true := by decide +kernel

theorem s10_9_640 : G33.spanB (G33.checked g10_9 l10_9) 640 128 = true := by decide +kernel

theorem s10_9_768 : G33.spanB (G33.checked g10_9 l10_9) 768 128 = true := by decide +kernel

theorem s10_9_896 : G33.spanB (G33.checked g10_9 l10_9) 896 128 = true := by decide +kernel

theorem s10_9_1024 : G33.spanB (G33.checked g10_9 l10_9) 1024 128 = true := by decide +kernel

theorem s10_9_1152 : G33.spanB (G33.checked g10_9 l10_9) 1152 128 = true := by decide +kernel

theorem s10_9_1280 : G33.spanB (G33.checked g10_9 l10_9) 1280 128 = true := by decide +kernel

theorem s10_9_1408 : G33.spanB (G33.checked g10_9 l10_9) 1408 128 = true := by decide +kernel

theorem s10_9_1536 : G33.spanB (G33.checked g10_9 l10_9) 1536 128 = true := by decide +kernel

theorem e10_9 : ∀ j, j < 1664 → G33.checked g10_9 l10_9 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s10_9_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s10_9_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s10_9_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s10_9_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s10_9_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s10_9_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s10_9_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s10_9_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s10_9_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s10_9_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s10_9_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s10_9_1408 (by omega) (by omega)
  exact G33.readSpan s10_9_1536 (by omega) (by omega)

theorem shut10_9 : G33.Shut 11 (10, 9) :=
  G33.finish (G33.packCert g10_9 a10_9 e10_9) (by
    intro t ht
    simp [l10_9] at ht)

def g10_10 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 51666259040⟩,
  ⟨37, 31, 10, 96276644108⟩,
  ⟨61, 11, 9, 1762044358076399688⟩,
  ⟨61, 50, 9, 298751078958105122⟩,
  ⟨73, 27, 9, 4178775910927485927952⟩,
  ⟨73, 46, 9, 4769709749097488486942⟩,
  ⟨97, 22, 9, 91803207086048836858889118804⟩,
  ⟨97, 75, 9, 28359098631189663360118506112⟩,
  ⟨109, 33, 8, 507080199585290615445975003562138⟩,
  ⟨109, 76, 8, 21234563475427803035440133499762⟩,
  ⟨157, 28, 8, 105508707492464279575094680499621129011051749446⟩,
  ⟨157, 129, 8, 11646630217080461157990919617943658361929604244⟩,
  ⟨181, 19, 8, 143704887524031969295313018832700063066410783286003109⟩,
  ⟨181, 162, 8, 180536543744806519700983700520703367714032230401641415⟩,
  ⟨193, 81, 8, 5957085549353350051637729943252402521389494722635526982416⟩,
  ⟨193, 112, 8, 296386081035412344909184935864035571621544139273053495842⟩,
  ⟨229, 107, 7, 257594200530695208043948206990096373663019219224465129464758140190948⟩]

def l10_10 : List (Nat × Nat) := []

theorem a10_10 : (g10_10).all (G33.approved 10 10 11) = true := by decide +kernel

theorem s10_10_0 : G33.spanB (G33.checked g10_10 l10_10) 0 128 = true := by decide +kernel

theorem s10_10_128 : G33.spanB (G33.checked g10_10 l10_10) 128 128 = true := by decide +kernel

theorem s10_10_256 : G33.spanB (G33.checked g10_10 l10_10) 256 128 = true := by decide +kernel

theorem s10_10_384 : G33.spanB (G33.checked g10_10 l10_10) 384 128 = true := by decide +kernel

theorem s10_10_512 : G33.spanB (G33.checked g10_10 l10_10) 512 128 = true := by decide +kernel

theorem s10_10_640 : G33.spanB (G33.checked g10_10 l10_10) 640 128 = true := by decide +kernel

theorem s10_10_768 : G33.spanB (G33.checked g10_10 l10_10) 768 128 = true := by decide +kernel

theorem s10_10_896 : G33.spanB (G33.checked g10_10 l10_10) 896 128 = true := by decide +kernel

theorem s10_10_1024 : G33.spanB (G33.checked g10_10 l10_10) 1024 128 = true := by decide +kernel

theorem s10_10_1152 : G33.spanB (G33.checked g10_10 l10_10) 1152 128 = true := by decide +kernel

theorem s10_10_1280 : G33.spanB (G33.checked g10_10 l10_10) 1280 128 = true := by decide +kernel

theorem s10_10_1408 : G33.spanB (G33.checked g10_10 l10_10) 1408 128 = true := by decide +kernel

theorem s10_10_1536 : G33.spanB (G33.checked g10_10 l10_10) 1536 128 = true := by decide +kernel

theorem e10_10 : ∀ j, j < 1664 → G33.checked g10_10 l10_10 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s10_10_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s10_10_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s10_10_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s10_10_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s10_10_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s10_10_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s10_10_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s10_10_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s10_10_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s10_10_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s10_10_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s10_10_1408 (by omega) (by omega)
  exact G33.readSpan s10_10_1536 (by omega) (by omega)

theorem shut10_10 : G33.Shut 11 (10, 10) :=
  G33.finish (G33.packCert g10_10 a10_10 e10_10) (by
    intro t ht
    simp [l10_10] at ht)

def g11_0 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 18260110379⟩,
  ⟨37, 31, 10, 18260110379⟩,
  ⟨61, 11, 9, 226451025463193601⟩,
  ⟨61, 50, 9, 226451025463193601⟩,
  ⟨73, 27, 9, 2595568738776138860936⟩,
  ⟨73, 46, 9, 2595568738776138860936⟩,
  ⟨97, 22, 9, 154123879919147898556244495052⟩,
  ⟨97, 75, 9, 154123879919147898556244495052⟩,
  ⟨109, 33, 8, 355542975715965405222310497751744⟩,
  ⟨109, 76, 8, 355542975715965405222310497751744⟩,
  ⟨157, 28, 8, 12178625989780362815100609275566819750548549664⟩,
  ⟨157, 129, 8, 12178625989780362815100609275566819750548549664⟩,
  ⟨181, 19, 8, 404044117441105159550142592658573946921276761942905456⟩,
  ⟨181, 162, 8, 404044117441105159550142592658573946921276761942905456⟩,
  ⟨193, 81, 8, 6770974384158542211375110861369720573971564269077258639507⟩,
  ⟨193, 112, 8, 6770974384158542211375110861369720573971564269077258639507⟩,
  ⟨229, 107, 7, 107955029854794546534065836838454139780663947108693898516925368744977⟩,
  ⟨229, 122, 7, 107955029854794546534065836838454139780663947108693898516925368744977⟩]

def l11_0 : List (Nat × Nat) := [(14011, 13307)]

theorem a11_0 : (g11_0).all (G33.approved 11 0 11) = true := by decide +kernel

theorem s11_0_0 : G33.spanB (G33.checked g11_0 l11_0) 0 128 = true := by decide +kernel

theorem s11_0_128 : G33.spanB (G33.checked g11_0 l11_0) 128 128 = true := by decide +kernel

theorem s11_0_256 : G33.spanB (G33.checked g11_0 l11_0) 256 128 = true := by decide +kernel

theorem s11_0_384 : G33.spanB (G33.checked g11_0 l11_0) 384 128 = true := by decide +kernel

theorem s11_0_512 : G33.spanB (G33.checked g11_0 l11_0) 512 128 = true := by decide +kernel

theorem s11_0_640 : G33.spanB (G33.checked g11_0 l11_0) 640 128 = true := by decide +kernel

theorem s11_0_768 : G33.spanB (G33.checked g11_0 l11_0) 768 128 = true := by decide +kernel

theorem s11_0_896 : G33.spanB (G33.checked g11_0 l11_0) 896 128 = true := by decide +kernel

theorem s11_0_1024 : G33.spanB (G33.checked g11_0 l11_0) 1024 128 = true := by decide +kernel

theorem s11_0_1152 : G33.spanB (G33.checked g11_0 l11_0) 1152 128 = true := by decide +kernel

theorem s11_0_1280 : G33.spanB (G33.checked g11_0 l11_0) 1280 128 = true := by decide +kernel

theorem s11_0_1408 : G33.spanB (G33.checked g11_0 l11_0) 1408 128 = true := by decide +kernel

theorem s11_0_1536 : G33.spanB (G33.checked g11_0 l11_0) 1536 128 = true := by decide +kernel

theorem e11_0 : ∀ j, j < 1664 → G33.checked g11_0 l11_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s11_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s11_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s11_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s11_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s11_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s11_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s11_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s11_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s11_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s11_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s11_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s11_0_1408 (by omega) (by omega)
  exact G33.readSpan s11_0_1536 (by omega) (by omega)

theorem shut11_0 : G33.Shut 11 (11, 0) :=
  G33.finish (G33.packCert g11_0 a11_0 e11_0) (by
    intro t ht
    simp only [l11_0, List.mem_cons, List.mem_nil_iff, or_false] at ht
    subst ht
    · unfold G33.Costs; exact ⟨64, 0, by norm_num, by norm_num⟩)

def g11_1 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 36777329870⟩,
  ⟨37, 31, 10, 29356015634⟩,
  ⟨61, 11, 9, 298751078958105122⟩,
  ⟨61, 50, 9, 1455791217086302987⟩,
  ⟨73, 27, 9, 6450925638230548794⟩,
  ⟨73, 46, 9, 485785401994503840768⟩,
  ⟨97, 22, 9, 61976545553843485344011956227⟩,
  ⟨97, 75, 9, 63525885665597530656773505342⟩,
  ⟨109, 33, 8, 8659239162015379701595123092510⟩,
  ⟨109, 76, 8, 147124087283907972610722881629394⟩,
  ⟨157, 28, 8, 20895802516615146698940338125480190613437690565⟩,
  ⟨157, 129, 8, 115646868404830872983448166084778389853463511178⟩,
  ⟨181, 19, 8, 918216956573984823522470680811252805908180459283616547⟩,
  ⟨181, 162, 8, 1556443889799168400761379222518396904562137038983036931⟩,
  ⟨193, 81, 8, 6669732477125460657635336568179160969193887575923140611746⟩,
  ⟨193, 112, 8, 10254050794492852096285122029005094490823465974429605765152⟩,
  ⟨229, 107, 7, 59610555609756551457200371760917665067790961360725042580382378126368⟩,
  ⟨229, 122, 7, 1353019763134239742305516653357648214053503194598342960793070669068⟩]

def l11_1 : List (Nat × Nat) := []

theorem a11_1 : (g11_1).all (G33.approved 11 1 11) = true := by decide +kernel

theorem s11_1_0 : G33.spanB (G33.checked g11_1 l11_1) 0 128 = true := by decide +kernel

theorem s11_1_128 : G33.spanB (G33.checked g11_1 l11_1) 128 128 = true := by decide +kernel

theorem s11_1_256 : G33.spanB (G33.checked g11_1 l11_1) 256 128 = true := by decide +kernel

theorem s11_1_384 : G33.spanB (G33.checked g11_1 l11_1) 384 128 = true := by decide +kernel

theorem s11_1_512 : G33.spanB (G33.checked g11_1 l11_1) 512 128 = true := by decide +kernel

theorem s11_1_640 : G33.spanB (G33.checked g11_1 l11_1) 640 128 = true := by decide +kernel

theorem s11_1_768 : G33.spanB (G33.checked g11_1 l11_1) 768 128 = true := by decide +kernel

theorem s11_1_896 : G33.spanB (G33.checked g11_1 l11_1) 896 128 = true := by decide +kernel

theorem s11_1_1024 : G33.spanB (G33.checked g11_1 l11_1) 1024 128 = true := by decide +kernel

theorem s11_1_1152 : G33.spanB (G33.checked g11_1 l11_1) 1152 128 = true := by decide +kernel

theorem s11_1_1280 : G33.spanB (G33.checked g11_1 l11_1) 1280 128 = true := by decide +kernel

theorem s11_1_1408 : G33.spanB (G33.checked g11_1 l11_1) 1408 128 = true := by decide +kernel

theorem s11_1_1536 : G33.spanB (G33.checked g11_1 l11_1) 1536 128 = true := by decide +kernel

theorem e11_1 : ∀ j, j < 1664 → G33.checked g11_1 l11_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s11_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s11_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s11_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s11_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s11_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s11_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s11_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s11_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s11_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s11_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s11_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s11_1_1408 (by omega) (by omega)
  exact G33.readSpan s11_1_1536 (by omega) (by omega)

theorem shut11_1 : G33.Shut 11 (11, 1) :=
  G33.finish (G33.packCert g11_1 a11_1 e11_1) (by
    intro t ht
    simp [l11_1] at ht)

def g11_2 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 1393975625⟩,
  ⟨37, 31, 10, 104258352273⟩,
  ⟨61, 11, 9, 883277358914093651⟩,
  ⟨61, 50, 9, 951009107527985⟩,
  ⟨73, 27, 9, 4792717408779564237459⟩,
  ⟨73, 46, 9, 2728316738730371187913⟩,
  ⟨97, 22, 9, 2359979832649184347942887687⟩,
  ⟨97, 75, 9, 79291575337552059552771213389⟩,
  ⟨109, 33, 8, 310666085778756597465528624240059⟩,
  ⟨109, 76, 8, 21391924433254921290867094802593⟩,
  ⟨157, 28, 8, 25807054013310163973753292444318228801401755655⟩,
  ⟨157, 129, 8, 2751968654190298058956723124620264363826532409⟩,
  ⟨181, 19, 8, 320509511808989975121550915103258654443965393649938571⟩,
  ⟨181, 162, 8, 160251159916463348385449022725281731833345705632204099⟩,
  ⟨193, 81, 8, 1595375759586535173803913716530733326916549334536721432773⟩,
  ⟨193, 112, 8, 1572411075061236609929733384720221613354752440818861654627⟩,
  ⟨229, 107, 7, 514766957380314321760595875353974470506120277166562244714926911261345⟩,
  ⟨229, 122, 7, 431367157670672127159841024197262631422430551363432665449898494670869⟩]

def l11_2 : List (Nat × Nat) := [(13307, 13307)]

theorem a11_2 : (g11_2).all (G33.approved 11 2 11) = true := by decide +kernel

theorem s11_2_0 : G33.spanB (G33.checked g11_2 l11_2) 0 128 = true := by decide +kernel

theorem s11_2_128 : G33.spanB (G33.checked g11_2 l11_2) 128 128 = true := by decide +kernel

theorem s11_2_256 : G33.spanB (G33.checked g11_2 l11_2) 256 128 = true := by decide +kernel

theorem s11_2_384 : G33.spanB (G33.checked g11_2 l11_2) 384 128 = true := by decide +kernel

theorem s11_2_512 : G33.spanB (G33.checked g11_2 l11_2) 512 128 = true := by decide +kernel

theorem s11_2_640 : G33.spanB (G33.checked g11_2 l11_2) 640 128 = true := by decide +kernel

theorem s11_2_768 : G33.spanB (G33.checked g11_2 l11_2) 768 128 = true := by decide +kernel

theorem s11_2_896 : G33.spanB (G33.checked g11_2 l11_2) 896 128 = true := by decide +kernel

theorem s11_2_1024 : G33.spanB (G33.checked g11_2 l11_2) 1024 128 = true := by decide +kernel

theorem s11_2_1152 : G33.spanB (G33.checked g11_2 l11_2) 1152 128 = true := by decide +kernel

theorem s11_2_1280 : G33.spanB (G33.checked g11_2 l11_2) 1280 128 = true := by decide +kernel

theorem s11_2_1408 : G33.spanB (G33.checked g11_2 l11_2) 1408 128 = true := by decide +kernel

theorem s11_2_1536 : G33.spanB (G33.checked g11_2 l11_2) 1536 128 = true := by decide +kernel

theorem e11_2 : ∀ j, j < 1664 → G33.checked g11_2 l11_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s11_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s11_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s11_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s11_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s11_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s11_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s11_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s11_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s11_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s11_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s11_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s11_2_1408 (by omega) (by omega)
  exact G33.readSpan s11_2_1536 (by omega) (by omega)

theorem shut11_2 : G33.Shut 11 (11, 2) :=
  G33.finish (G33.packCert g11_2 a11_2 e11_2) (by
    intro t ht
    simp only [l11_2, List.mem_cons, List.mem_nil_iff, or_false] at ht
    subst ht
    · unfold G33.Costs; exact ⟨0, 0, by norm_num, by norm_num⟩)

def g11_3 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 10742514593⟩,
  ⟨37, 31, 10, 71555327024⟩,
  ⟨61, 11, 9, 669198516234592352⟩,
  ⟨61, 50, 9, 1229485310019217672⟩,
  ⟨73, 27, 9, 537558683001046698596⟩,
  ⟨73, 46, 9, 4209976859513008951333⟩,
  ⟨97, 22, 9, 15233665989302943319289233425⟩,
  ⟨97, 75, 9, 119483039480790704982183647105⟩,
  ⟨109, 33, 8, 496981439532638650077817075168259⟩,
  ⟨109, 76, 8, 409055011240080379586510135369760⟩,
  ⟨157, 28, 8, 4357890256886119813446073895616897110868813056⟩,
  ⟨157, 129, 8, 104708401716193878040304185780138787284675205866⟩,
  ⟨181, 19, 8, 2985581858027166127011863894755259566690784511467954779⟩,
  ⟨181, 162, 8, 3188564218646326806433703805402972849023969512523777⟩,
  ⟨193, 81, 8, 638498871393092776601832494085686576617623554818363854884⟩,
  ⟨193, 112, 8, 279012972286883631094957169053542765567984353284623704645⟩,
  ⟨229, 107, 7, 648307783464355114741448415638550939972918756465299439594877996894360⟩,
  ⟨229, 122, 7, 518174131622386156736705364285688908551040772208795694425934416331424⟩,
  ⟨241, 64, 7, 883553974938250084978054548317462358276046788076272868511295314766300164⟩]

def l11_3 : List (Nat × Nat) := []

theorem a11_3 : (g11_3).all (G33.approved 11 3 11) = true := by decide +kernel

theorem s11_3_0 : G33.spanB (G33.checked g11_3 l11_3) 0 128 = true := by decide +kernel

theorem s11_3_128 : G33.spanB (G33.checked g11_3 l11_3) 128 128 = true := by decide +kernel

theorem s11_3_256 : G33.spanB (G33.checked g11_3 l11_3) 256 128 = true := by decide +kernel

theorem s11_3_384 : G33.spanB (G33.checked g11_3 l11_3) 384 128 = true := by decide +kernel

theorem s11_3_512 : G33.spanB (G33.checked g11_3 l11_3) 512 128 = true := by decide +kernel

theorem s11_3_640 : G33.spanB (G33.checked g11_3 l11_3) 640 128 = true := by decide +kernel

theorem s11_3_768 : G33.spanB (G33.checked g11_3 l11_3) 768 128 = true := by decide +kernel

theorem s11_3_896 : G33.spanB (G33.checked g11_3 l11_3) 896 128 = true := by decide +kernel

theorem s11_3_1024 : G33.spanB (G33.checked g11_3 l11_3) 1024 128 = true := by decide +kernel

theorem s11_3_1152 : G33.spanB (G33.checked g11_3 l11_3) 1152 128 = true := by decide +kernel

theorem s11_3_1280 : G33.spanB (G33.checked g11_3 l11_3) 1280 128 = true := by decide +kernel

theorem s11_3_1408 : G33.spanB (G33.checked g11_3 l11_3) 1408 128 = true := by decide +kernel

theorem s11_3_1536 : G33.spanB (G33.checked g11_3 l11_3) 1536 128 = true := by decide +kernel

theorem e11_3 : ∀ j, j < 1664 → G33.checked g11_3 l11_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s11_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s11_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s11_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s11_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s11_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s11_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s11_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s11_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s11_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s11_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s11_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s11_3_1408 (by omega) (by omega)
  exact G33.readSpan s11_3_1536 (by omega) (by omega)

theorem shut11_3 : G33.Shut 11 (11, 3) :=
  G33.finish (G33.packCert g11_3 a11_3 e11_3) (by
    intro t ht
    simp [l11_3] at ht)

def g11_4 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 17822688022⟩,
  ⟨37, 31, 10, 96276644108⟩,
  ⟨61, 11, 9, 12790083061022752⟩,
  ⟨61, 50, 9, 1337717523566825613⟩,
  ⟨73, 27, 9, 1337727298461317206153⟩,
  ⟨73, 46, 9, 1192342709014253619257⟩,
  ⟨97, 22, 9, 81817274408584801207200017408⟩,
  ⟨97, 75, 9, 9904172331765665814202315313⟩,
  ⟨109, 33, 8, 292595148110175388870228618290193⟩,
  ⟨109, 76, 8, 49557337521901917381752095116168⟩,
  ⟨157, 28, 8, 24367251526180673866158693201215587313670773064⟩,
  ⟨157, 129, 8, 51382327640960987214045143356923483062908758537⟩,
  ⟨181, 19, 8, 17401129489689240772309244911642636185262194739102272⟩,
  ⟨181, 162, 8, 1158795421068769613125223146287120717725217186778338480⟩,
  ⟨193, 81, 8, 516630621819349264866632957128366949143866149329100624132⟩,
  ⟨193, 112, 8, 768272828934573505858145617370652124589276702792607190566⟩,
  ⟨229, 107, 7, 28901707326676171625139627027838054641217925446603807332498768333828⟩,
  ⟨229, 122, 7, 8904752790195176109998872044704979758291757530020384027633186280972⟩]

def l11_4 : List (Nat × Nat) := []

theorem a11_4 : (g11_4).all (G33.approved 11 4 11) = true := by decide +kernel

theorem s11_4_0 : G33.spanB (G33.checked g11_4 l11_4) 0 128 = true := by decide +kernel

theorem s11_4_128 : G33.spanB (G33.checked g11_4 l11_4) 128 128 = true := by decide +kernel

theorem s11_4_256 : G33.spanB (G33.checked g11_4 l11_4) 256 128 = true := by decide +kernel

theorem s11_4_384 : G33.spanB (G33.checked g11_4 l11_4) 384 128 = true := by decide +kernel

theorem s11_4_512 : G33.spanB (G33.checked g11_4 l11_4) 512 128 = true := by decide +kernel

theorem s11_4_640 : G33.spanB (G33.checked g11_4 l11_4) 640 128 = true := by decide +kernel

theorem s11_4_768 : G33.spanB (G33.checked g11_4 l11_4) 768 128 = true := by decide +kernel

theorem s11_4_896 : G33.spanB (G33.checked g11_4 l11_4) 896 128 = true := by decide +kernel

theorem s11_4_1024 : G33.spanB (G33.checked g11_4 l11_4) 1024 128 = true := by decide +kernel

theorem s11_4_1152 : G33.spanB (G33.checked g11_4 l11_4) 1152 128 = true := by decide +kernel

theorem s11_4_1280 : G33.spanB (G33.checked g11_4 l11_4) 1280 128 = true := by decide +kernel

theorem s11_4_1408 : G33.spanB (G33.checked g11_4 l11_4) 1408 128 = true := by decide +kernel

theorem s11_4_1536 : G33.spanB (G33.checked g11_4 l11_4) 1536 128 = true := by decide +kernel

theorem e11_4 : ∀ j, j < 1664 → G33.checked g11_4 l11_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s11_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s11_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s11_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s11_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s11_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s11_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s11_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s11_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s11_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s11_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s11_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s11_4_1408 (by omega) (by omega)
  exact G33.readSpan s11_4_1536 (by omega) (by omega)

theorem shut11_4 : G33.Shut 11 (11, 4) :=
  G33.finish (G33.packCert g11_4 a11_4 e11_4) (by
    intro t ht
    simp [l11_4] at ht)

def g11_5 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 6648789004⟩,
  ⟨37, 31, 10, 20804803056⟩,
  ⟨61, 11, 9, 468520613507764870⟩,
  ⟨61, 50, 9, 108475105466098852⟩,
  ⟨73, 27, 9, 6041388139249378920331⟩,
  ⟨73, 46, 9, 8047464833799917815169⟩,
  ⟨97, 22, 9, 4048090183411913345354361820⟩,
  ⟨97, 75, 9, 261142373214653776867551298⟩,
  ⟨109, 33, 8, 103005873014161969412406165913864⟩,
  ⟨109, 76, 8, 83072026981828461281936474768931⟩,
  ⟨157, 28, 8, 17182768327405006128995408948668048504837833020⟩,
  ⟨157, 129, 8, 171405937571804520844006007399288474281696502339⟩,
  ⟨181, 19, 8, 215645485649318485547193055318565085546480947496266890⟩,
  ⟨181, 162, 8, 1700130745766782979827465693898665460963234609719689474⟩,
  ⟨193, 81, 8, 883607526778122313092264319328957992630698328776717128344⟩,
  ⟨193, 112, 8, 5308661196942310149702319988624384299591587488759710223011⟩,
  ⟨229, 107, 7, 260963889465579845390558034144386674683342387180033081682812996424193⟩]

def l11_5 : List (Nat × Nat) := []

theorem a11_5 : (g11_5).all (G33.approved 11 5 11) = true := by decide +kernel

theorem s11_5_0 : G33.spanB (G33.checked g11_5 l11_5) 0 128 = true := by decide +kernel

theorem s11_5_128 : G33.spanB (G33.checked g11_5 l11_5) 128 128 = true := by decide +kernel

theorem s11_5_256 : G33.spanB (G33.checked g11_5 l11_5) 256 128 = true := by decide +kernel

theorem s11_5_384 : G33.spanB (G33.checked g11_5 l11_5) 384 128 = true := by decide +kernel

theorem s11_5_512 : G33.spanB (G33.checked g11_5 l11_5) 512 128 = true := by decide +kernel

theorem s11_5_640 : G33.spanB (G33.checked g11_5 l11_5) 640 128 = true := by decide +kernel

theorem s11_5_768 : G33.spanB (G33.checked g11_5 l11_5) 768 128 = true := by decide +kernel

theorem s11_5_896 : G33.spanB (G33.checked g11_5 l11_5) 896 128 = true := by decide +kernel

theorem s11_5_1024 : G33.spanB (G33.checked g11_5 l11_5) 1024 128 = true := by decide +kernel

theorem s11_5_1152 : G33.spanB (G33.checked g11_5 l11_5) 1152 128 = true := by decide +kernel

theorem s11_5_1280 : G33.spanB (G33.checked g11_5 l11_5) 1280 128 = true := by decide +kernel

theorem s11_5_1408 : G33.spanB (G33.checked g11_5 l11_5) 1408 128 = true := by decide +kernel

theorem s11_5_1536 : G33.spanB (G33.checked g11_5 l11_5) 1536 128 = true := by decide +kernel

theorem e11_5 : ∀ j, j < 1664 → G33.checked g11_5 l11_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s11_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s11_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s11_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s11_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s11_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s11_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s11_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s11_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s11_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s11_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s11_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s11_5_1408 (by omega) (by omega)
  exact G33.readSpan s11_5_1536 (by omega) (by omega)

theorem shut11_5 : G33.Shut 11 (11, 5) :=
  G33.finish (G33.packCert g11_5 a11_5 e11_5) (by
    intro t ht
    simp [l11_5] at ht)

end QEG

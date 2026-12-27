import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 36+6i, 36+7i, 36+8i, 36+9i, 36+10i, 37+0i, 37+1i, 37+2i, 37+3i, 37+4i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g36_6 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 17822688022⟩,
  ⟨37, 31, 10, 71613566275⟩,
  ⟨61, 11, 9, 193080340280382629⟩,
  ⟨61, 50, 9, 1160259719500677144⟩,
  ⟨73, 27, 9, 5710465953238689752233⟩,
  ⟨73, 46, 9, 3579957647053561934384⟩,
  ⟨97, 22, 9, 54481471383953123584844139558⟩,
  ⟨97, 75, 9, 75573892214834200191837556003⟩,
  ⟨109, 33, 8, 111802857565338404018058686931137⟩,
  ⟨109, 76, 8, 418649968486022692532834208370786⟩,
  ⟨157, 28, 8, 9038510245344620851761653413970217874957164842⟩,
  ⟨157, 129, 8, 127565984992402549878171801575978043229512370436⟩,
  ⟨181, 19, 8, 223041226405414997767700491542988542748794115550408719⟩,
  ⟨181, 162, 8, 431507125514672134076520193170112223949184272864396598⟩,
  ⟨193, 81, 8, 1185098216333361396935629125511706362289743739060453581722⟩,
  ⟨193, 112, 8, 654379147541578283835278772468322960160241981367716637753⟩,
  ⟨229, 107, 7, 117136613561397141654203957484361893245731338609679953767082202972296⟩,
  ⟨229, 122, 7, 35437843692042776627825716739213816131086001157692480889400163993394⟩]

def l36_6 : List (Nat × Nat) := []

theorem a36_6 : (g36_6).all (G33.approved 36 6 11) = true := by decide +kernel

theorem s36_6_0 : G33.spanB (G33.checked g36_6 l36_6) 0 128 = true := by decide +kernel

theorem s36_6_128 : G33.spanB (G33.checked g36_6 l36_6) 128 128 = true := by decide +kernel

theorem s36_6_256 : G33.spanB (G33.checked g36_6 l36_6) 256 128 = true := by decide +kernel

theorem s36_6_384 : G33.spanB (G33.checked g36_6 l36_6) 384 128 = true := by decide +kernel

theorem s36_6_512 : G33.spanB (G33.checked g36_6 l36_6) 512 128 = true := by decide +kernel

theorem s36_6_640 : G33.spanB (G33.checked g36_6 l36_6) 640 128 = true := by decide +kernel

theorem s36_6_768 : G33.spanB (G33.checked g36_6 l36_6) 768 128 = true := by decide +kernel

theorem s36_6_896 : G33.spanB (G33.checked g36_6 l36_6) 896 128 = true := by decide +kernel

theorem s36_6_1024 : G33.spanB (G33.checked g36_6 l36_6) 1024 128 = true := by decide +kernel

theorem s36_6_1152 : G33.spanB (G33.checked g36_6 l36_6) 1152 128 = true := by decide +kernel

theorem s36_6_1280 : G33.spanB (G33.checked g36_6 l36_6) 1280 128 = true := by decide +kernel

theorem s36_6_1408 : G33.spanB (G33.checked g36_6 l36_6) 1408 128 = true := by decide +kernel

theorem s36_6_1536 : G33.spanB (G33.checked g36_6 l36_6) 1536 128 = true := by decide +kernel

theorem e36_6 : ∀ j, j < 1664 → G33.checked g36_6 l36_6 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s36_6_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s36_6_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s36_6_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s36_6_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s36_6_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s36_6_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s36_6_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s36_6_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s36_6_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s36_6_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s36_6_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s36_6_1408 (by omega) (by omega)
  exact G33.readSpan s36_6_1536 (by omega) (by omega)

theorem shut36_6 : G33.Shut 11 (36, 6) :=
  G33.finish (G33.packCert g36_6 a36_6 e36_6) (by
    intro t ht
    simp [l36_6] at ht)

def g36_7 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 6648789004⟩,
  ⟨37, 31, 10, 64961474661⟩,
  ⟨61, 11, 9, 1788329137264658925⟩,
  ⟨61, 50, 9, 669374406688763217⟩,
  ⟨73, 27, 9, 8860788656999711883298⟩,
  ⟨73, 46, 9, 5017531991240971229513⟩,
  ⟨97, 22, 9, 52634241268127122303295240880⟩,
  ⟨97, 75, 9, 20631850488791403607442564644⟩,
  ⟨109, 33, 8, 334680199941382779427446386383384⟩,
  ⟨109, 76, 8, 412522483768480279127951012797665⟩,
  ⟨157, 28, 8, 52813857261836032503677703905384050680340676651⟩,
  ⟨157, 129, 8, 2991492519301274278415580819357284378662822080⟩,
  ⟨181, 19, 8, 851649317164035586777671328980552788710755550396713314⟩,
  ⟨181, 162, 8, 1544667226939457698503195839408395316871161199612133602⟩,
  ⟨193, 81, 8, 1770640437874449466716920389635380870278100174460868896519⟩,
  ⟨193, 112, 8, 5957085549353350051637729943252402521389494722635526982416⟩,
  ⟨229, 107, 7, 76904623232294359936394433412472060668071054224395060378870328514688⟩,
  ⟨229, 122, 7, 270339551695438631328287649694550652222957335426754522353341475979267⟩]

def l36_7 : List (Nat × Nat) := []

theorem a36_7 : (g36_7).all (G33.approved 36 7 11) = true := by decide +kernel

theorem s36_7_0 : G33.spanB (G33.checked g36_7 l36_7) 0 128 = true := by decide +kernel

theorem s36_7_128 : G33.spanB (G33.checked g36_7 l36_7) 128 128 = true := by decide +kernel

theorem s36_7_256 : G33.spanB (G33.checked g36_7 l36_7) 256 128 = true := by decide +kernel

theorem s36_7_384 : G33.spanB (G33.checked g36_7 l36_7) 384 128 = true := by decide +kernel

theorem s36_7_512 : G33.spanB (G33.checked g36_7 l36_7) 512 128 = true := by decide +kernel

theorem s36_7_640 : G33.spanB (G33.checked g36_7 l36_7) 640 128 = true := by decide +kernel

theorem s36_7_768 : G33.spanB (G33.checked g36_7 l36_7) 768 128 = true := by decide +kernel

theorem s36_7_896 : G33.spanB (G33.checked g36_7 l36_7) 896 128 = true := by decide +kernel

theorem s36_7_1024 : G33.spanB (G33.checked g36_7 l36_7) 1024 128 = true := by decide +kernel

theorem s36_7_1152 : G33.spanB (G33.checked g36_7 l36_7) 1152 128 = true := by decide +kernel

theorem s36_7_1280 : G33.spanB (G33.checked g36_7 l36_7) 1280 128 = true := by decide +kernel

theorem s36_7_1408 : G33.spanB (G33.checked g36_7 l36_7) 1408 128 = true := by decide +kernel

theorem s36_7_1536 : G33.spanB (G33.checked g36_7 l36_7) 1536 128 = true := by decide +kernel

theorem e36_7 : ∀ j, j < 1664 → G33.checked g36_7 l36_7 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s36_7_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s36_7_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s36_7_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s36_7_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s36_7_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s36_7_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s36_7_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s36_7_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s36_7_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s36_7_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s36_7_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s36_7_1408 (by omega) (by omega)
  exact G33.readSpan s36_7_1536 (by omega) (by omega)

theorem shut36_7 : G33.Shut 11 (36, 7) :=
  G33.finish (G33.packCert g36_7 a36_7 e36_7) (by
    intro t ht
    simp [l36_7] at ht)

def g36_8 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 99053997589⟩,
  ⟨37, 31, 10, 46006609920⟩,
  ⟨61, 11, 9, 324260702448782214⟩,
  ⟨61, 50, 9, 1000934938590421703⟩,
  ⟨73, 27, 9, 355268182360602264800⟩,
  ⟨73, 46, 9, 4983071160895038410896⟩,
  ⟨97, 22, 9, 50373750854901302928747594337⟩,
  ⟨97, 75, 9, 95143076018432509207541579824⟩,
  ⟨109, 33, 8, 238793683348706957236184988074759⟩,
  ⟨109, 76, 8, 348736702265949089667020365324992⟩,
  ⟨157, 28, 8, 171365647387128615516524860307622982867351198097⟩,
  ⟨157, 129, 8, 94222265252988750906292634897054978858224243304⟩,
  ⟨181, 19, 8, 1894866154930446922773647398620324873350816677954724143⟩,
  ⟨181, 162, 8, 315240062879009645791644426631454663392789808873154060⟩,
  ⟨193, 81, 8, 801712102682781689760498792791014462517507212690914721861⟩,
  ⟨193, 112, 8, 883349053876602583646793227288405675150306135932491409969⟩,
  ⟨229, 107, 7, 139246934473771666672151168540250592450446393649011792831213358288372⟩,
  ⟨229, 122, 7, 328170926365449331647577228589553186837722364283800674182055311363072⟩]

def l36_8 : List (Nat × Nat) := []

theorem a36_8 : (g36_8).all (G33.approved 36 8 11) = true := by decide +kernel

theorem s36_8_0 : G33.spanB (G33.checked g36_8 l36_8) 0 128 = true := by decide +kernel

theorem s36_8_128 : G33.spanB (G33.checked g36_8 l36_8) 128 128 = true := by decide +kernel

theorem s36_8_256 : G33.spanB (G33.checked g36_8 l36_8) 256 128 = true := by decide +kernel

theorem s36_8_384 : G33.spanB (G33.checked g36_8 l36_8) 384 128 = true := by decide +kernel

theorem s36_8_512 : G33.spanB (G33.checked g36_8 l36_8) 512 128 = true := by decide +kernel

theorem s36_8_640 : G33.spanB (G33.checked g36_8 l36_8) 640 128 = true := by decide +kernel

theorem s36_8_768 : G33.spanB (G33.checked g36_8 l36_8) 768 128 = true := by decide +kernel

theorem s36_8_896 : G33.spanB (G33.checked g36_8 l36_8) 896 128 = true := by decide +kernel

theorem s36_8_1024 : G33.spanB (G33.checked g36_8 l36_8) 1024 128 = true := by decide +kernel

theorem s36_8_1152 : G33.spanB (G33.checked g36_8 l36_8) 1152 128 = true := by decide +kernel

theorem s36_8_1280 : G33.spanB (G33.checked g36_8 l36_8) 1280 128 = true := by decide +kernel

theorem s36_8_1408 : G33.spanB (G33.checked g36_8 l36_8) 1408 128 = true := by decide +kernel

theorem s36_8_1536 : G33.spanB (G33.checked g36_8 l36_8) 1536 128 = true := by decide +kernel

theorem e36_8 : ∀ j, j < 1664 → G33.checked g36_8 l36_8 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s36_8_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s36_8_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s36_8_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s36_8_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s36_8_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s36_8_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s36_8_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s36_8_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s36_8_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s36_8_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s36_8_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s36_8_1408 (by omega) (by omega)
  exact G33.readSpan s36_8_1536 (by omega) (by omega)

theorem shut36_8 : G33.Shut 11 (36, 8) :=
  G33.finish (G33.packCert g36_8 a36_8 e36_8) (by
    intro t ht
    simp [l36_8] at ht)

def g36_9 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 40139601664⟩,
  ⟨37, 31, 10, 16743794376⟩,
  ⟨61, 11, 9, 227401621985423408⟩,
  ⟨61, 50, 9, 1762044358076399688⟩,
  ⟨73, 27, 9, 2960003311336788919024⟩,
  ⟨73, 46, 9, 609089407597419709724⟩,
  ⟨97, 22, 9, 49894846123303265566216842754⟩,
  ⟨97, 75, 9, 56964747322276977756544207374⟩,
  ⟨109, 33, 8, 297267572869758349733689570311794⟩,
  ⟨109, 76, 8, 20158884132999307469591362609249⟩,
  ⟨157, 28, 8, 48348716319575886385916301087668516671618385784⟩,
  ⟨157, 129, 8, 91399083060172274306631395310571152585934390785⟩,
  ⟨181, 19, 8, 1608079451710666112026880558041226705692837672785218311⟩,
  ⟨181, 162, 8, 1532031646654902593147148521239227841220269230801921⟩,
  ⟨193, 81, 8, 3475084949414115652335410206129886181291813247018971825548⟩,
  ⟨193, 112, 8, 7312752382738812707783086532245837719235098453054689671328⟩,
  ⟨229, 107, 7, 674529768748190691736394670789129769730270450786156598348732593341504⟩,
  ⟨229, 122, 7, 55548795411446567733151430744434159663800756791745150153176893497353⟩,
  ⟨241, 64, 7, 1774619139884513034542282616992435199858448941425901295931872253722026789⟩]

def l36_9 : List (Nat × Nat) := []

theorem a36_9 : (g36_9).all (G33.approved 36 9 11) = true := by decide +kernel

theorem s36_9_0 : G33.spanB (G33.checked g36_9 l36_9) 0 128 = true := by decide +kernel

theorem s36_9_128 : G33.spanB (G33.checked g36_9 l36_9) 128 128 = true := by decide +kernel

theorem s36_9_256 : G33.spanB (G33.checked g36_9 l36_9) 256 128 = true := by decide +kernel

theorem s36_9_384 : G33.spanB (G33.checked g36_9 l36_9) 384 128 = true := by decide +kernel

theorem s36_9_512 : G33.spanB (G33.checked g36_9 l36_9) 512 128 = true := by decide +kernel

theorem s36_9_640 : G33.spanB (G33.checked g36_9 l36_9) 640 128 = true := by decide +kernel

theorem s36_9_768 : G33.spanB (G33.checked g36_9 l36_9) 768 128 = true := by decide +kernel

theorem s36_9_896 : G33.spanB (G33.checked g36_9 l36_9) 896 128 = true := by decide +kernel

theorem s36_9_1024 : G33.spanB (G33.checked g36_9 l36_9) 1024 128 = true := by decide +kernel

theorem s36_9_1152 : G33.spanB (G33.checked g36_9 l36_9) 1152 128 = true := by decide +kernel

theorem s36_9_1280 : G33.spanB (G33.checked g36_9 l36_9) 1280 128 = true := by decide +kernel

theorem s36_9_1408 : G33.spanB (G33.checked g36_9 l36_9) 1408 128 = true := by decide +kernel

theorem s36_9_1536 : G33.spanB (G33.checked g36_9 l36_9) 1536 128 = true := by decide +kernel

theorem e36_9 : ∀ j, j < 1664 → G33.checked g36_9 l36_9 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s36_9_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s36_9_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s36_9_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s36_9_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s36_9_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s36_9_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s36_9_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s36_9_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s36_9_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s36_9_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s36_9_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s36_9_1408 (by omega) (by omega)
  exact G33.readSpan s36_9_1536 (by omega) (by omega)

theorem shut36_9 : G33.Shut 11 (36, 9) :=
  G33.finish (G33.packCert g36_9 a36_9 e36_9) (by
    intro t ht
    simp [l36_9] at ht)

def g36_10 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 9742504996⟩,
  ⟨37, 31, 10, 52078859674⟩,
  ⟨61, 11, 9, 1899391567901773945⟩,
  ⟨61, 50, 9, 217268926794037552⟩,
  ⟨73, 27, 9, 7831382018530307214948⟩,
  ⟨73, 46, 9, 2808880319038849756872⟩,
  ⟨97, 22, 9, 23329864984186832636912943184⟩,
  ⟨97, 75, 9, 333780288764204729065763844⟩,
  ⟨109, 33, 8, 170845938579744570213554092513964⟩,
  ⟨109, 76, 8, 578049364083911042617880516756371⟩,
  ⟨157, 28, 8, 168599651255192377810703250106842277824866993305⟩,
  ⟨157, 129, 8, 92081356032988624942651039804139593374809743760⟩,
  ⟨181, 19, 8, 2183887601488727041071820033794612577819443071008516536⟩,
  ⟨181, 162, 8, 1595386196118606507400497930032303108720876493180407137⟩,
  ⟨193, 81, 8, 708041387222308547692658965463381467818734540668987872755⟩,
  ⟨193, 112, 8, 8294680119785103068956489649290137098925028446906723801350⟩,
  ⟨229, 107, 7, 299641662466776410616359322314977555638045403846844178370317467523200⟩,
  ⟨229, 122, 7, 28381906963683236323168223688131311647715011965832448204486658497296⟩,
  ⟨241, 64, 7, 1891081098982194872741234518070931971856782234176447935776272218125988935⟩]

def l36_10 : List (Nat × Nat) := []

theorem a36_10 : (g36_10).all (G33.approved 36 10 11) = true := by decide +kernel

theorem s36_10_0 : G33.spanB (G33.checked g36_10 l36_10) 0 128 = true := by decide +kernel

theorem s36_10_128 : G33.spanB (G33.checked g36_10 l36_10) 128 128 = true := by decide +kernel

theorem s36_10_256 : G33.spanB (G33.checked g36_10 l36_10) 256 128 = true := by decide +kernel

theorem s36_10_384 : G33.spanB (G33.checked g36_10 l36_10) 384 128 = true := by decide +kernel

theorem s36_10_512 : G33.spanB (G33.checked g36_10 l36_10) 512 128 = true := by decide +kernel

theorem s36_10_640 : G33.spanB (G33.checked g36_10 l36_10) 640 128 = true := by decide +kernel

theorem s36_10_768 : G33.spanB (G33.checked g36_10 l36_10) 768 128 = true := by decide +kernel

theorem s36_10_896 : G33.spanB (G33.checked g36_10 l36_10) 896 128 = true := by decide +kernel

theorem s36_10_1024 : G33.spanB (G33.checked g36_10 l36_10) 1024 128 = true := by decide +kernel

theorem s36_10_1152 : G33.spanB (G33.checked g36_10 l36_10) 1152 128 = true := by decide +kernel

theorem s36_10_1280 : G33.spanB (G33.checked g36_10 l36_10) 1280 128 = true := by decide +kernel

theorem s36_10_1408 : G33.spanB (G33.checked g36_10 l36_10) 1408 128 = true := by decide +kernel

theorem s36_10_1536 : G33.spanB (G33.checked g36_10 l36_10) 1536 128 = true := by decide +kernel

theorem e36_10 : ∀ j, j < 1664 → G33.checked g36_10 l36_10 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s36_10_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s36_10_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s36_10_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s36_10_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s36_10_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s36_10_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s36_10_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s36_10_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s36_10_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s36_10_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s36_10_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s36_10_1408 (by omega) (by omega)
  exact G33.readSpan s36_10_1536 (by omega) (by omega)

theorem shut36_10 : G33.Shut 11 (36, 10) :=
  G33.finish (G33.packCert g36_10 a36_10 e36_10) (by
    intro t ht
    simp [l36_10] at ht)

def g37_0 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 71613566275⟩,
  ⟨37, 31, 10, 71613566275⟩,
  ⟨61, 11, 9, 541141263267657367⟩,
  ⟨61, 50, 9, 541141263267657367⟩,
  ⟨73, 27, 9, 4836514934569817429824⟩,
  ⟨73, 46, 9, 4836514934569817429824⟩,
  ⟨97, 22, 9, 2482094992818802343865876802⟩,
  ⟨97, 75, 9, 2482094992818802343865876802⟩,
  ⟨109, 33, 8, 81867544214124593263320411220676⟩,
  ⟨109, 76, 8, 81867544214124593263320411220676⟩,
  ⟨157, 28, 8, 17737507640275085443154918531622904214325862664⟩,
  ⟨157, 129, 8, 17737507640275085443154918531622904214325862664⟩,
  ⟨181, 19, 8, 428647848055086819141298695359707265553218988117465172⟩,
  ⟨181, 162, 8, 428647848055086819141298695359707265553218988117465172⟩,
  ⟨193, 81, 8, 4735803821543852518026164792083726434666470991305862972674⟩,
  ⟨193, 112, 8, 4735803821543852518026164792083726434666470991305862972674⟩,
  ⟨229, 107, 7, 838816553374552030313586276807628181236154495292307358247940542967664⟩,
  ⟨229, 122, 7, 838816553374552030313586276807628181236154495292307358247940542967664⟩]

def l37_0 : List (Nat × Nat) := []

theorem a37_0 : (g37_0).all (G33.approved 37 0 11) = true := by decide +kernel

theorem s37_0_0 : G33.spanB (G33.checked g37_0 l37_0) 0 128 = true := by decide +kernel

theorem s37_0_128 : G33.spanB (G33.checked g37_0 l37_0) 128 128 = true := by decide +kernel

theorem s37_0_256 : G33.spanB (G33.checked g37_0 l37_0) 256 128 = true := by decide +kernel

theorem s37_0_384 : G33.spanB (G33.checked g37_0 l37_0) 384 128 = true := by decide +kernel

theorem s37_0_512 : G33.spanB (G33.checked g37_0 l37_0) 512 128 = true := by decide +kernel

theorem s37_0_640 : G33.spanB (G33.checked g37_0 l37_0) 640 128 = true := by decide +kernel

theorem s37_0_768 : G33.spanB (G33.checked g37_0 l37_0) 768 128 = true := by decide +kernel

theorem s37_0_896 : G33.spanB (G33.checked g37_0 l37_0) 896 128 = true := by decide +kernel

theorem s37_0_1024 : G33.spanB (G33.checked g37_0 l37_0) 1024 128 = true := by decide +kernel

theorem s37_0_1152 : G33.spanB (G33.checked g37_0 l37_0) 1152 128 = true := by decide +kernel

theorem s37_0_1280 : G33.spanB (G33.checked g37_0 l37_0) 1280 128 = true := by decide +kernel

theorem s37_0_1408 : G33.spanB (G33.checked g37_0 l37_0) 1408 128 = true := by decide +kernel

theorem s37_0_1536 : G33.spanB (G33.checked g37_0 l37_0) 1536 128 = true := by decide +kernel

theorem e37_0 : ∀ j, j < 1664 → G33.checked g37_0 l37_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s37_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s37_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s37_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s37_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s37_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s37_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s37_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s37_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s37_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s37_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s37_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s37_0_1408 (by omega) (by omega)
  exact G33.readSpan s37_0_1536 (by omega) (by omega)

theorem shut37_0 : G33.Shut 11 (37, 0) :=
  G33.finish (G33.packCert g37_0 a37_0 e37_0) (by
    intro t ht
    simp [l37_0] at ht)

def g37_1 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 40863007037⟩,
  ⟨37, 31, 10, 64961474661⟩,
  ⟨61, 11, 9, 217268926794037552⟩,
  ⟨61, 50, 9, 1492383756749522590⟩,
  ⟨73, 27, 9, 5522498513125297529319⟩,
  ⟨73, 46, 9, 7108071833674472001593⟩,
  ⟨97, 22, 9, 61987166462953948351398789252⟩,
  ⟨97, 75, 9, 107866702104070013240786084138⟩,
  ⟨109, 33, 8, 270488834809631834163268087287172⟩,
  ⟨109, 76, 8, 204211217647823240795691923567627⟩,
  ⟨157, 28, 8, 286969738518145824185845020107450112542842883⟩,
  ⟨157, 129, 8, 102851521791614191776200667606446033834162332944⟩,
  ⟨181, 19, 8, 269430912559847375175267000478038098439732366306982313⟩,
  ⟨181, 162, 8, 694799460551652340224913043496952186951817142030311480⟩,
  ⟨193, 81, 8, 2208493821236216854274588704261555292904927079074136657924⟩,
  ⟨193, 112, 8, 846477127991241972492447079224448819082793573590184935924⟩,
  ⟨229, 107, 7, 695087519474218929574257656525004755293214947201027745232517856543634⟩,
  ⟨229, 122, 7, 7626280668543138436376631321712689842443552200961788134460961686276⟩,
  ⟨241, 64, 7, 1352862166544866925585950874449447307713452884626554524069426122791983419⟩]

def l37_1 : List (Nat × Nat) := []

theorem a37_1 : (g37_1).all (G33.approved 37 1 11) = true := by decide +kernel

theorem s37_1_0 : G33.spanB (G33.checked g37_1 l37_1) 0 128 = true := by decide +kernel

theorem s37_1_128 : G33.spanB (G33.checked g37_1 l37_1) 128 128 = true := by decide +kernel

theorem s37_1_256 : G33.spanB (G33.checked g37_1 l37_1) 256 128 = true := by decide +kernel

theorem s37_1_384 : G33.spanB (G33.checked g37_1 l37_1) 384 128 = true := by decide +kernel

theorem s37_1_512 : G33.spanB (G33.checked g37_1 l37_1) 512 128 = true := by decide +kernel

theorem s37_1_640 : G33.spanB (G33.checked g37_1 l37_1) 640 128 = true := by decide +kernel

theorem s37_1_768 : G33.spanB (G33.checked g37_1 l37_1) 768 128 = true := by decide +kernel

theorem s37_1_896 : G33.spanB (G33.checked g37_1 l37_1) 896 128 = true := by decide +kernel

theorem s37_1_1024 : G33.spanB (G33.checked g37_1 l37_1) 1024 128 = true := by decide +kernel

theorem s37_1_1152 : G33.spanB (G33.checked g37_1 l37_1) 1152 128 = true := by decide +kernel

theorem s37_1_1280 : G33.spanB (G33.checked g37_1 l37_1) 1280 128 = true := by decide +kernel

theorem s37_1_1408 : G33.spanB (G33.checked g37_1 l37_1) 1408 128 = true := by decide +kernel

theorem s37_1_1536 : G33.spanB (G33.checked g37_1 l37_1) 1536 128 = true := by decide +kernel

theorem e37_1 : ∀ j, j < 1664 → G33.checked g37_1 l37_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s37_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s37_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s37_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s37_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s37_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s37_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s37_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s37_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s37_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s37_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s37_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s37_1_1408 (by omega) (by omega)
  exact G33.readSpan s37_1_1536 (by omega) (by omega)

theorem shut37_1 : G33.Shut 11 (37, 1) :=
  G33.finish (G33.packCert g37_1 a37_1 e37_1) (by
    intro t ht
    simp [l37_1] at ht)

def g37_2 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 86711124⟩,
  ⟨37, 31, 10, 46006609920⟩,
  ⟨61, 11, 9, 1762044358076399688⟩,
  ⟨61, 50, 9, 480923568349519750⟩,
  ⟨73, 27, 9, 4429236336294633690828⟩,
  ⟨73, 46, 9, 153054368656534031105⟩,
  ⟨97, 22, 9, 28359098631189663360118506112⟩,
  ⟨97, 75, 9, 115219480978931831999397234234⟩,
  ⟨109, 33, 8, 397979161447889630890724368319836⟩,
  ⟨109, 76, 8, 276413441998823216785268488537662⟩,
  ⟨157, 28, 8, 4109360979752849092444928892710450074568442017⟩,
  ⟨157, 129, 8, 39452893448190953179229805500480066347646191488⟩,
  ⟨181, 19, 8, 1944543462224120279229943634319303714696395027375882384⟩,
  ⟨181, 162, 8, 2390081548926884939676421991822030962138771132126613985⟩,
  ⟨193, 81, 8, 1002301545606145455651693132417735695869604662917448664642⟩,
  ⟨193, 112, 8, 2520578293332768275256483617771377409939372339336064282925⟩,
  ⟨229, 107, 7, 365701587617325629158231372284886802531871389952559434746914303684695⟩,
  ⟨229, 122, 7, 593334314967596355131014401351224654261059368037178275134134381017265⟩,
  ⟨241, 64, 7, 2210105669040268616768749537767547234588492661808915271588360908513023489⟩]

def l37_2 : List (Nat × Nat) := []

theorem a37_2 : (g37_2).all (G33.approved 37 2 11) = true := by decide +kernel

theorem s37_2_0 : G33.spanB (G33.checked g37_2 l37_2) 0 128 = true := by decide +kernel

theorem s37_2_128 : G33.spanB (G33.checked g37_2 l37_2) 128 128 = true := by decide +kernel

theorem s37_2_256 : G33.spanB (G33.checked g37_2 l37_2) 256 128 = true := by decide +kernel

theorem s37_2_384 : G33.spanB (G33.checked g37_2 l37_2) 384 128 = true := by decide +kernel

theorem s37_2_512 : G33.spanB (G33.checked g37_2 l37_2) 512 128 = true := by decide +kernel

theorem s37_2_640 : G33.spanB (G33.checked g37_2 l37_2) 640 128 = true := by decide +kernel

theorem s37_2_768 : G33.spanB (G33.checked g37_2 l37_2) 768 128 = true := by decide +kernel

theorem s37_2_896 : G33.spanB (G33.checked g37_2 l37_2) 896 128 = true := by decide +kernel

theorem s37_2_1024 : G33.spanB (G33.checked g37_2 l37_2) 1024 128 = true := by decide +kernel

theorem s37_2_1152 : G33.spanB (G33.checked g37_2 l37_2) 1152 128 = true := by decide +kernel

theorem s37_2_1280 : G33.spanB (G33.checked g37_2 l37_2) 1280 128 = true := by decide +kernel

theorem s37_2_1408 : G33.spanB (G33.checked g37_2 l37_2) 1408 128 = true := by decide +kernel

theorem s37_2_1536 : G33.spanB (G33.checked g37_2 l37_2) 1536 128 = true := by decide +kernel

theorem e37_2 : ∀ j, j < 1664 → G33.checked g37_2 l37_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s37_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s37_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s37_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s37_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s37_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s37_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s37_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s37_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s37_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s37_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s37_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s37_2_1408 (by omega) (by omega)
  exact G33.readSpan s37_2_1536 (by omega) (by omega)

theorem shut37_2 : G33.Shut 11 (37, 2) :=
  G33.finish (G33.packCert g37_2 a37_2 e37_2) (by
    intro t ht
    simp [l37_2] at ht)

def g37_3 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 20804803056⟩,
  ⟨37, 31, 10, 16743794376⟩,
  ⟨61, 11, 9, 1000934938590421703⟩,
  ⟨61, 50, 9, 775161744931950820⟩,
  ⟨73, 27, 9, 3394617775697303962242⟩,
  ⟨73, 46, 9, 3551635395061923993860⟩,
  ⟨97, 22, 9, 22903857121004596615316605584⟩,
  ⟨97, 75, 9, 2561500789462583126999014944⟩,
  ⟨109, 33, 8, 490633186908719840535977849264373⟩,
  ⟨109, 76, 8, 71052305476728445900742673697280⟩,
  ⟨157, 28, 8, 48659545729127077580830555680716880219604009088⟩,
  ⟨157, 129, 8, 120637292643061621030984932017296727439257152096⟩,
  ⟨181, 19, 8, 54235642428971553298404485607279390686091494160358656⟩,
  ⟨181, 162, 8, 1425306250491632052727574493533623825419496433215646168⟩,
  ⟨193, 81, 8, 819415953342193991267431132698788734856868609345651966529⟩,
  ⟨193, 112, 8, 541798284057908554117654925710669428966020250357580906599⟩,
  ⟨229, 107, 7, 269917077579150097967630743199110687686335212344029570237657292671216⟩,
  ⟨229, 122, 7, 597333945698064759760169899353636903089620030845610239827200272982044⟩]

def l37_3 : List (Nat × Nat) := []

theorem a37_3 : (g37_3).all (G33.approved 37 3 11) = true := by decide +kernel

theorem s37_3_0 : G33.spanB (G33.checked g37_3 l37_3) 0 128 = true := by decide +kernel

theorem s37_3_128 : G33.spanB (G33.checked g37_3 l37_3) 128 128 = true := by decide +kernel

theorem s37_3_256 : G33.spanB (G33.checked g37_3 l37_3) 256 128 = true := by decide +kernel

theorem s37_3_384 : G33.spanB (G33.checked g37_3 l37_3) 384 128 = true := by decide +kernel

theorem s37_3_512 : G33.spanB (G33.checked g37_3 l37_3) 512 128 = true := by decide +kernel

theorem s37_3_640 : G33.spanB (G33.checked g37_3 l37_3) 640 128 = true := by decide +kernel

theorem s37_3_768 : G33.spanB (G33.checked g37_3 l37_3) 768 128 = true := by decide +kernel

theorem s37_3_896 : G33.spanB (G33.checked g37_3 l37_3) 896 128 = true := by decide +kernel

theorem s37_3_1024 : G33.spanB (G33.checked g37_3 l37_3) 1024 128 = true := by decide +kernel

theorem s37_3_1152 : G33.spanB (G33.checked g37_3 l37_3) 1152 128 = true := by decide +kernel

theorem s37_3_1280 : G33.spanB (G33.checked g37_3 l37_3) 1280 128 = true := by decide +kernel

theorem s37_3_1408 : G33.spanB (G33.checked g37_3 l37_3) 1408 128 = true := by decide +kernel

theorem s37_3_1536 : G33.spanB (G33.checked g37_3 l37_3) 1536 128 = true := by decide +kernel

theorem e37_3 : ∀ j, j < 1664 → G33.checked g37_3 l37_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s37_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s37_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s37_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s37_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s37_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s37_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s37_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s37_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s37_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s37_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s37_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s37_3_1408 (by omega) (by omega)
  exact G33.readSpan s37_3_1536 (by omega) (by omega)

theorem shut37_3 : G33.Shut 11 (37, 3) :=
  G33.finish (G33.packCert g37_3 a37_3 e37_3) (by
    intro t ht
    simp [l37_3] at ht)

def g37_4 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 96276644108⟩,
  ⟨37, 31, 10, 52078859674⟩,
  ⟨61, 11, 9, 669374406688763217⟩,
  ⟨61, 50, 9, 604617091728933952⟩,
  ⟨73, 27, 9, 5368146953049295984401⟩,
  ⟨73, 46, 9, 376007390538536519682⟩,
  ⟨97, 22, 9, 99170617689733078878650162567⟩,
  ⟨97, 75, 9, 60780976050897307662650967095⟩,
  ⟨109, 33, 8, 123499867617806487766967459545154⟩,
  ⟨109, 76, 8, 447813113775751045174121944125826⟩,
  ⟨157, 28, 8, 94223858736210832302234038351833786870132726641⟩,
  ⟨157, 129, 8, 119889373393730603455691822239548194457439469733⟩,
  ⟨181, 19, 8, 2161605545153936234349178269309810540449399303205614911⟩,
  ⟨181, 162, 8, 317615300816154058805110950499013319367190954015748106⟩,
  ⟨193, 81, 8, 418996478049347796411907387220043108370208443974161728576⟩,
  ⟨193, 112, 8, 1594571924638045708417998247802623241389784435123497815265⟩,
  ⟨229, 107, 7, 278985503646529880821750344573190981785073712230586623067518209634346⟩,
  ⟨229, 122, 7, 404413071611395505026973607130254922675040906759872350575281939793446⟩]

def l37_4 : List (Nat × Nat) := []

theorem a37_4 : (g37_4).all (G33.approved 37 4 11) = true := by decide +kernel

theorem s37_4_0 : G33.spanB (G33.checked g37_4 l37_4) 0 128 = true := by decide +kernel

theorem s37_4_128 : G33.spanB (G33.checked g37_4 l37_4) 128 128 = true := by decide +kernel

theorem s37_4_256 : G33.spanB (G33.checked g37_4 l37_4) 256 128 = true := by decide +kernel

theorem s37_4_384 : G33.spanB (G33.checked g37_4 l37_4) 384 128 = true := by decide +kernel

theorem s37_4_512 : G33.spanB (G33.checked g37_4 l37_4) 512 128 = true := by decide +kernel

theorem s37_4_640 : G33.spanB (G33.checked g37_4 l37_4) 640 128 = true := by decide +kernel

theorem s37_4_768 : G33.spanB (G33.checked g37_4 l37_4) 768 128 = true := by decide +kernel

theorem s37_4_896 : G33.spanB (G33.checked g37_4 l37_4) 896 128 = true := by decide +kernel

theorem s37_4_1024 : G33.spanB (G33.checked g37_4 l37_4) 1024 128 = true := by decide +kernel

theorem s37_4_1152 : G33.spanB (G33.checked g37_4 l37_4) 1152 128 = true := by decide +kernel

theorem s37_4_1280 : G33.spanB (G33.checked g37_4 l37_4) 1280 128 = true := by decide +kernel

theorem s37_4_1408 : G33.spanB (G33.checked g37_4 l37_4) 1408 128 = true := by decide +kernel

theorem s37_4_1536 : G33.spanB (G33.checked g37_4 l37_4) 1536 128 = true := by decide +kernel

theorem e37_4 : ∀ j, j < 1664 → G33.checked g37_4 l37_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s37_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s37_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s37_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s37_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s37_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s37_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s37_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s37_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s37_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s37_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s37_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s37_4_1408 (by omega) (by omega)
  exact G33.readSpan s37_4_1536 (by omega) (by omega)

theorem shut37_4 : G33.Shut 11 (37, 4) :=
  G33.finish (G33.packCert g37_4 a37_4 e37_4) (by
    intro t ht
    simp [l37_4] at ht)

end QEG

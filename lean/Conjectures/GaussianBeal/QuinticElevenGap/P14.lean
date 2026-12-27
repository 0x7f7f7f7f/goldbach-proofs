import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 16+6i, 16+7i, 16+8i, 16+9i, 16+10i, 16+11i, 16+12i, 16+13i, 16+14i, 16+15i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g16_6 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 38836324496⟩,
  ⟨37, 31, 10, 36777329870⟩,
  ⟨61, 11, 9, 1790210581310342348⟩,
  ⟨61, 50, 9, 226451025463193601⟩,
  ⟨73, 27, 9, 4769709749097488486942⟩,
  ⟨73, 46, 9, 6041388139249378920331⟩,
  ⟨97, 22, 9, 133853029458955238932417910925⟩,
  ⟨97, 75, 9, 93477966942722785361774511201⟩,
  ⟨109, 33, 8, 406561044132988341075257007825429⟩,
  ⟨109, 76, 8, 566739651453469154718096764815360⟩,
  ⟨157, 28, 8, 6739851408741242331764316286319873353404395557⟩,
  ⟨157, 129, 8, 171312584775723229658651963909861141244772618288⟩,
  ⟨181, 19, 8, 1620190820173968168989003136534925580073680034087937⟩,
  ⟨181, 162, 8, 1563266729340935691395186893626964416383093639095621152⟩,
  ⟨193, 81, 8, 7987591059514284575424437908179196090123173530081025468752⟩,
  ⟨193, 112, 8, 3604431055693074207269334129938356347931145637975088833224⟩,
  ⟨229, 107, 7, 141856630134144950059222590245503233335581905972338548339575778019712⟩]

def l16_6 : List (Nat × Nat) := []

theorem a16_6 : (g16_6).all (G33.approved 16 6 11) = true := by decide +kernel

theorem s16_6_0 : G33.spanB (G33.checked g16_6 l16_6) 0 128 = true := by decide +kernel

theorem s16_6_128 : G33.spanB (G33.checked g16_6 l16_6) 128 128 = true := by decide +kernel

theorem s16_6_256 : G33.spanB (G33.checked g16_6 l16_6) 256 128 = true := by decide +kernel

theorem s16_6_384 : G33.spanB (G33.checked g16_6 l16_6) 384 128 = true := by decide +kernel

theorem s16_6_512 : G33.spanB (G33.checked g16_6 l16_6) 512 128 = true := by decide +kernel

theorem s16_6_640 : G33.spanB (G33.checked g16_6 l16_6) 640 128 = true := by decide +kernel

theorem s16_6_768 : G33.spanB (G33.checked g16_6 l16_6) 768 128 = true := by decide +kernel

theorem s16_6_896 : G33.spanB (G33.checked g16_6 l16_6) 896 128 = true := by decide +kernel

theorem s16_6_1024 : G33.spanB (G33.checked g16_6 l16_6) 1024 128 = true := by decide +kernel

theorem s16_6_1152 : G33.spanB (G33.checked g16_6 l16_6) 1152 128 = true := by decide +kernel

theorem s16_6_1280 : G33.spanB (G33.checked g16_6 l16_6) 1280 128 = true := by decide +kernel

theorem s16_6_1408 : G33.spanB (G33.checked g16_6 l16_6) 1408 128 = true := by decide +kernel

theorem s16_6_1536 : G33.spanB (G33.checked g16_6 l16_6) 1536 128 = true := by decide +kernel

theorem e16_6 : ∀ j, j < 1664 → G33.checked g16_6 l16_6 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s16_6_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s16_6_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s16_6_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s16_6_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s16_6_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s16_6_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s16_6_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s16_6_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s16_6_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s16_6_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s16_6_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s16_6_1408 (by omega) (by omega)
  exact G33.readSpan s16_6_1536 (by omega) (by omega)

theorem shut16_6 : G33.Shut 11 (16, 6) :=
  G33.finish (G33.packCert g16_6 a16_6 e16_6) (by
    intro t ht
    simp [l16_6] at ht)

def g16_7 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 996165284⟩,
  ⟨37, 31, 10, 18260110379⟩,
  ⟨61, 11, 9, 1063567616133453526⟩,
  ⟨61, 50, 9, 1455791217086302987⟩,
  ⟨73, 27, 9, 2836197050213879858262⟩,
  ⟨73, 46, 9, 1337727298461317206153⟩,
  ⟨97, 22, 9, 74079555823254701506482709184⟩,
  ⟨97, 75, 9, 23095471614564292570321533980⟩,
  ⟨109, 33, 8, 630657412181985197278546755240300⟩,
  ⟨109, 76, 8, 494393338786247387250052802699648⟩,
  ⟨157, 28, 8, 45762680856417707029812792885754855800472642356⟩,
  ⟨157, 129, 8, 68745673869117350613478856764863451465144897037⟩,
  ⟨181, 19, 8, 629942441599400733289910077188632575567708579203987224⟩,
  ⟨181, 162, 8, 982690876399121033385451629438339533814740245161517579⟩,
  ⟨193, 81, 8, 10258011838641101270876565592996926824643557295053442002978⟩,
  ⟨193, 112, 8, 6696485368473851703868100613309855019953996879962780049600⟩,
  ⟨229, 107, 7, 470219386760979467562272516216077744803985454272798968509120697874694⟩,
  ⟨229, 122, 7, 225249844535098168494849096879573151548167622488919926099825161980812⟩]

def l16_7 : List (Nat × Nat) := []

theorem a16_7 : (g16_7).all (G33.approved 16 7 11) = true := by decide +kernel

theorem s16_7_0 : G33.spanB (G33.checked g16_7 l16_7) 0 128 = true := by decide +kernel

theorem s16_7_128 : G33.spanB (G33.checked g16_7 l16_7) 128 128 = true := by decide +kernel

theorem s16_7_256 : G33.spanB (G33.checked g16_7 l16_7) 256 128 = true := by decide +kernel

theorem s16_7_384 : G33.spanB (G33.checked g16_7 l16_7) 384 128 = true := by decide +kernel

theorem s16_7_512 : G33.spanB (G33.checked g16_7 l16_7) 512 128 = true := by decide +kernel

theorem s16_7_640 : G33.spanB (G33.checked g16_7 l16_7) 640 128 = true := by decide +kernel

theorem s16_7_768 : G33.spanB (G33.checked g16_7 l16_7) 768 128 = true := by decide +kernel

theorem s16_7_896 : G33.spanB (G33.checked g16_7 l16_7) 896 128 = true := by decide +kernel

theorem s16_7_1024 : G33.spanB (G33.checked g16_7 l16_7) 1024 128 = true := by decide +kernel

theorem s16_7_1152 : G33.spanB (G33.checked g16_7 l16_7) 1152 128 = true := by decide +kernel

theorem s16_7_1280 : G33.spanB (G33.checked g16_7 l16_7) 1280 128 = true := by decide +kernel

theorem s16_7_1408 : G33.spanB (G33.checked g16_7 l16_7) 1408 128 = true := by decide +kernel

theorem s16_7_1536 : G33.spanB (G33.checked g16_7 l16_7) 1536 128 = true := by decide +kernel

theorem e16_7 : ∀ j, j < 1664 → G33.checked g16_7 l16_7 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s16_7_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s16_7_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s16_7_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s16_7_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s16_7_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s16_7_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s16_7_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s16_7_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s16_7_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s16_7_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s16_7_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s16_7_1408 (by omega) (by omega)
  exact G33.readSpan s16_7_1536 (by omega) (by omega)

theorem shut16_7 : G33.Shut 11 (16, 7) :=
  G33.finish (G33.packCert g16_7 a16_7 e16_7) (by
    intro t ht
    simp [l16_7] at ht)

def g16_8 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 43420090939⟩,
  ⟨37, 31, 10, 29356015634⟩,
  ⟨61, 11, 9, 1603271122103063098⟩,
  ⟨61, 50, 9, 951009107527985⟩,
  ⟨73, 27, 9, 1125416351094983473172⟩,
  ⟨73, 46, 9, 537558683001046698596⟩,
  ⟨97, 22, 9, 261142373214653776867551298⟩,
  ⟨97, 75, 9, 27859888209735410785096304649⟩,
  ⟨109, 33, 8, 1592051782192587488153697042544⟩,
  ⟨109, 76, 8, 81545745394770704942985676412180⟩,
  ⟨157, 28, 8, 51522389374039025155333607042327527384168544530⟩,
  ⟨157, 129, 8, 94569191828787693802235651248317410727076638292⟩,
  ⟨181, 19, 8, 414319820551454278409494391636969083190307394575733300⟩,
  ⟨181, 162, 8, 2183887601488727041071820033794612577819443071008516536⟩,
  ⟨193, 81, 8, 151393844935268358995283470807033075396559343646140533040⟩,
  ⟨193, 112, 8, 7949294010574167536357582301273723965318008118465440552760⟩,
  ⟨229, 107, 7, 485322138526533062736084904833987358166214735873780912912810911699997⟩,
  ⟨229, 122, 7, 10786386548609643424964226250674818635788894265936495025013611657840⟩,
  ⟨241, 64, 7, 1823593224146372528728041521067826352888329532517700380612739314502500422⟩]

def l16_8 : List (Nat × Nat) := []

theorem a16_8 : (g16_8).all (G33.approved 16 8 11) = true := by decide +kernel

theorem s16_8_0 : G33.spanB (G33.checked g16_8 l16_8) 0 128 = true := by decide +kernel

theorem s16_8_128 : G33.spanB (G33.checked g16_8 l16_8) 128 128 = true := by decide +kernel

theorem s16_8_256 : G33.spanB (G33.checked g16_8 l16_8) 256 128 = true := by decide +kernel

theorem s16_8_384 : G33.spanB (G33.checked g16_8 l16_8) 384 128 = true := by decide +kernel

theorem s16_8_512 : G33.spanB (G33.checked g16_8 l16_8) 512 128 = true := by decide +kernel

theorem s16_8_640 : G33.spanB (G33.checked g16_8 l16_8) 640 128 = true := by decide +kernel

theorem s16_8_768 : G33.spanB (G33.checked g16_8 l16_8) 768 128 = true := by decide +kernel

theorem s16_8_896 : G33.spanB (G33.checked g16_8 l16_8) 896 128 = true := by decide +kernel

theorem s16_8_1024 : G33.spanB (G33.checked g16_8 l16_8) 1024 128 = true := by decide +kernel

theorem s16_8_1152 : G33.spanB (G33.checked g16_8 l16_8) 1152 128 = true := by decide +kernel

theorem s16_8_1280 : G33.spanB (G33.checked g16_8 l16_8) 1280 128 = true := by decide +kernel

theorem s16_8_1408 : G33.spanB (G33.checked g16_8 l16_8) 1408 128 = true := by decide +kernel

theorem s16_8_1536 : G33.spanB (G33.checked g16_8 l16_8) 1536 128 = true := by decide +kernel

theorem e16_8 : ∀ j, j < 1664 → G33.checked g16_8 l16_8 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s16_8_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s16_8_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s16_8_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s16_8_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s16_8_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s16_8_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s16_8_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s16_8_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s16_8_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s16_8_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s16_8_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s16_8_1408 (by omega) (by omega)
  exact G33.readSpan s16_8_1536 (by omega) (by omega)

theorem shut16_8 : G33.Shut 11 (16, 8) :=
  G33.finish (G33.packCert g16_8 a16_8 e16_8) (by
    intro t ht
    simp [l16_8] at ht)

def g16_9 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 51666259040⟩,
  ⟨37, 31, 10, 104258352273⟩,
  ⟨61, 11, 9, 604617091728933952⟩,
  ⟨61, 50, 9, 1229485310019217672⟩,
  ⟨73, 27, 9, 526495861070182812448⟩,
  ⟨73, 46, 9, 4792717408779564237459⟩,
  ⟨97, 22, 9, 9904172331765665814202315313⟩,
  ⟨97, 75, 9, 141787807687589006809764135553⟩,
  ⟨109, 33, 8, 332293011063157393407025756703258⟩,
  ⟨109, 76, 8, 53917327995385081034756955817927⟩,
  ⟨157, 28, 8, 10834248528147444827066023000016749891110966493⟩,
  ⟨157, 129, 8, 24147184450962385260656806221453871456652106051⟩,
  ⟨181, 19, 8, 2881551553454205597513931913110331792572468116584430745⟩,
  ⟨181, 162, 8, 1608079451710666112026880558041226705692837672785218311⟩,
  ⟨193, 81, 8, 3250450894832917822237885447861523466068382073291394270469⟩,
  ⟨193, 112, 8, 11189748600263523873091570292330454651697919943566253494280⟩,
  ⟨229, 107, 7, 54005137582642759127883750644539841564546611316768709427160032961106⟩]

def l16_9 : List (Nat × Nat) := []

theorem a16_9 : (g16_9).all (G33.approved 16 9 11) = true := by decide +kernel

theorem s16_9_0 : G33.spanB (G33.checked g16_9 l16_9) 0 128 = true := by decide +kernel

theorem s16_9_128 : G33.spanB (G33.checked g16_9 l16_9) 128 128 = true := by decide +kernel

theorem s16_9_256 : G33.spanB (G33.checked g16_9 l16_9) 256 128 = true := by decide +kernel

theorem s16_9_384 : G33.spanB (G33.checked g16_9 l16_9) 384 128 = true := by decide +kernel

theorem s16_9_512 : G33.spanB (G33.checked g16_9 l16_9) 512 128 = true := by decide +kernel

theorem s16_9_640 : G33.spanB (G33.checked g16_9 l16_9) 640 128 = true := by decide +kernel

theorem s16_9_768 : G33.spanB (G33.checked g16_9 l16_9) 768 128 = true := by decide +kernel

theorem s16_9_896 : G33.spanB (G33.checked g16_9 l16_9) 896 128 = true := by decide +kernel

theorem s16_9_1024 : G33.spanB (G33.checked g16_9 l16_9) 1024 128 = true := by decide +kernel

theorem s16_9_1152 : G33.spanB (G33.checked g16_9 l16_9) 1152 128 = true := by decide +kernel

theorem s16_9_1280 : G33.spanB (G33.checked g16_9 l16_9) 1280 128 = true := by decide +kernel

theorem s16_9_1408 : G33.spanB (G33.checked g16_9 l16_9) 1408 128 = true := by decide +kernel

theorem s16_9_1536 : G33.spanB (G33.checked g16_9 l16_9) 1536 128 = true := by decide +kernel

theorem e16_9 : ∀ j, j < 1664 → G33.checked g16_9 l16_9 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s16_9_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s16_9_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s16_9_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s16_9_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s16_9_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s16_9_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s16_9_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s16_9_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s16_9_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s16_9_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s16_9_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s16_9_1408 (by omega) (by omega)
  exact G33.readSpan s16_9_1536 (by omega) (by omega)

theorem shut16_9 : G33.Shut 11 (16, 9) :=
  G33.finish (G33.packCert g16_9 a16_9 e16_9) (by
    intro t ht
    simp [l16_9] at ht)

def g16_10 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 112495597832⟩,
  ⟨37, 31, 10, 71555327024⟩,
  ⟨61, 11, 9, 775161744931950820⟩,
  ⟨61, 50, 9, 1337717523566825613⟩,
  ⟨73, 27, 9, 5018602448409779529758⟩,
  ⟨73, 46, 9, 6450925638230548794⟩,
  ⟨97, 22, 9, 119483039480790704982183647105⟩,
  ⟨97, 75, 9, 39840244833388869272299676160⟩,
  ⟨109, 33, 8, 548204495640257580901981669031973⟩,
  ⟨109, 76, 8, 507080199585290615445975003562138⟩,
  ⟨157, 28, 8, 253109451623979422855683630893211514248070214⟩,
  ⟨157, 129, 8, 166632719817047675010651417659030275135517065608⟩,
  ⟨181, 19, 8, 1294394507526691082372975998181775337795730309643044631⟩,
  ⟨181, 162, 8, 1894866154930446922773647398620324873350816677954724143⟩,
  ⟨193, 81, 8, 4174231846960473948453543516639639825914012515814518905446⟩,
  ⟨193, 112, 8, 8082002886470803547121043621421860540645525651833672712224⟩,
  ⟨229, 107, 7, 784847465780376525846248837767138783034651273832676735348883271258504⟩]

def l16_10 : List (Nat × Nat) := []

theorem a16_10 : (g16_10).all (G33.approved 16 10 11) = true := by decide +kernel

theorem s16_10_0 : G33.spanB (G33.checked g16_10 l16_10) 0 128 = true := by decide +kernel

theorem s16_10_128 : G33.spanB (G33.checked g16_10 l16_10) 128 128 = true := by decide +kernel

theorem s16_10_256 : G33.spanB (G33.checked g16_10 l16_10) 256 128 = true := by decide +kernel

theorem s16_10_384 : G33.spanB (G33.checked g16_10 l16_10) 384 128 = true := by decide +kernel

theorem s16_10_512 : G33.spanB (G33.checked g16_10 l16_10) 512 128 = true := by decide +kernel

theorem s16_10_640 : G33.spanB (G33.checked g16_10 l16_10) 640 128 = true := by decide +kernel

theorem s16_10_768 : G33.spanB (G33.checked g16_10 l16_10) 768 128 = true := by decide +kernel

theorem s16_10_896 : G33.spanB (G33.checked g16_10 l16_10) 896 128 = true := by decide +kernel

theorem s16_10_1024 : G33.spanB (G33.checked g16_10 l16_10) 1024 128 = true := by decide +kernel

theorem s16_10_1152 : G33.spanB (G33.checked g16_10 l16_10) 1152 128 = true := by decide +kernel

theorem s16_10_1280 : G33.spanB (G33.checked g16_10 l16_10) 1280 128 = true := by decide +kernel

theorem s16_10_1408 : G33.spanB (G33.checked g16_10 l16_10) 1408 128 = true := by decide +kernel

theorem s16_10_1536 : G33.spanB (G33.checked g16_10 l16_10) 1536 128 = true := by decide +kernel

theorem e16_10 : ∀ j, j < 1664 → G33.checked g16_10 l16_10 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s16_10_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s16_10_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s16_10_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s16_10_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s16_10_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s16_10_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s16_10_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s16_10_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s16_10_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s16_10_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s16_10_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s16_10_1408 (by omega) (by omega)
  exact G33.readSpan s16_10_1536 (by omega) (by omega)

theorem shut16_10 : G33.Shut 11 (16, 10) :=
  G33.finish (G33.packCert g16_10 a16_10 e16_10) (by
    intro t ht
    simp [l16_10] at ht)

def g16_11 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 6189514833⟩,
  ⟨37, 31, 10, 96276644108⟩,
  ⟨61, 11, 9, 480923568349519750⟩,
  ⟨61, 50, 9, 108475105466098852⟩,
  ⟨73, 27, 9, 1560408641527979714227⟩,
  ⟨73, 46, 9, 2595568738776138860936⟩,
  ⟨97, 22, 9, 79291575337552059552771213389⟩,
  ⟨97, 75, 9, 139041359011524716689617854580⟩,
  ⟨109, 33, 8, 20653804141633892945455143798940⟩,
  ⟨109, 76, 8, 123608119730747906220096810254536⟩,
  ⟨157, 28, 8, 25872378932048817704008294020171332603486964292⟩,
  ⟨157, 129, 8, 47655349778928166326416861975526378351767733298⟩,
  ⟨181, 19, 8, 247933682855075169183889267918197221838970172706763564⟩,
  ⟨181, 162, 8, 851649317164035586777671328980552788710755550396713314⟩,
  ⟨193, 81, 8, 276358340285212857102175375908041801963690698348133744906⟩,
  ⟨193, 112, 8, 59052954849275801756840971563748900797098919514243400474⟩,
  ⟨229, 107, 7, 284873931877276649769627708380546774384153809079865737666132967248388⟩,
  ⟨229, 122, 7, 94998317211938514321145607129288124593730455781702266288251519158709⟩]

def l16_11 : List (Nat × Nat) := []

theorem a16_11 : (g16_11).all (G33.approved 16 11 11) = true := by decide +kernel

theorem s16_11_0 : G33.spanB (G33.checked g16_11 l16_11) 0 128 = true := by decide +kernel

theorem s16_11_128 : G33.spanB (G33.checked g16_11 l16_11) 128 128 = true := by decide +kernel

theorem s16_11_256 : G33.spanB (G33.checked g16_11 l16_11) 256 128 = true := by decide +kernel

theorem s16_11_384 : G33.spanB (G33.checked g16_11 l16_11) 384 128 = true := by decide +kernel

theorem s16_11_512 : G33.spanB (G33.checked g16_11 l16_11) 512 128 = true := by decide +kernel

theorem s16_11_640 : G33.spanB (G33.checked g16_11 l16_11) 640 128 = true := by decide +kernel

theorem s16_11_768 : G33.spanB (G33.checked g16_11 l16_11) 768 128 = true := by decide +kernel

theorem s16_11_896 : G33.spanB (G33.checked g16_11 l16_11) 896 128 = true := by decide +kernel

theorem s16_11_1024 : G33.spanB (G33.checked g16_11 l16_11) 1024 128 = true := by decide +kernel

theorem s16_11_1152 : G33.spanB (G33.checked g16_11 l16_11) 1152 128 = true := by decide +kernel

theorem s16_11_1280 : G33.spanB (G33.checked g16_11 l16_11) 1280 128 = true := by decide +kernel

theorem s16_11_1408 : G33.spanB (G33.checked g16_11 l16_11) 1408 128 = true := by decide +kernel

theorem s16_11_1536 : G33.spanB (G33.checked g16_11 l16_11) 1536 128 = true := by decide +kernel

theorem e16_11 : ∀ j, j < 1664 → G33.checked g16_11 l16_11 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s16_11_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s16_11_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s16_11_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s16_11_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s16_11_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s16_11_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s16_11_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s16_11_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s16_11_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s16_11_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s16_11_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s16_11_1408 (by omega) (by omega)
  exact G33.readSpan s16_11_1536 (by omega) (by omega)

theorem shut16_11 : G33.Shut 11 (16, 11) :=
  G33.finish (G33.packCert g16_11 a16_11 e16_11) (by
    intro t ht
    simp [l16_11] at ht)

def g16_12 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 19891106433⟩,
  ⟨37, 31, 10, 20804803056⟩,
  ⟨61, 11, 9, 1492383756749522590⟩,
  ⟨61, 50, 9, 72058043671751936⟩,
  ⟨73, 27, 9, 643240874749110788352⟩,
  ⟨73, 46, 9, 485785401994503840768⟩,
  ⟨97, 22, 9, 63525885665597530656773505342⟩,
  ⟨97, 75, 9, 14856575004485752871897586482⟩,
  ⟨109, 33, 8, 185881820950257193734588691678728⟩,
  ⟨109, 76, 8, 418649968486022692532834208370786⟩,
  ⟨157, 28, 8, 151491938626855916565114084202950293256810202122⟩,
  ⟨157, 129, 8, 17182768327405006128995408948668048504837833020⟩,
  ⟨181, 19, 8, 100605586157071638185616472155404489214421919334400⟩,
  ⟨181, 162, 8, 223041226405414997767700491542988542748794115550408719⟩,
  ⟨193, 81, 8, 2241095542755659582065314616306997790063776593246754184259⟩,
  ⟨193, 112, 8, 9709988527614225947550211776647866922985171082538433856833⟩,
  ⟨229, 107, 7, 457842728312238039966228726743284153506576537105707636056295519974926⟩,
  ⟨229, 122, 7, 691719783759900277471870370153176317363625580328037477726459944766213⟩,
  ⟨241, 64, 7, 130972329523414167304537671217324246891390404173497690953536523173683843⟩,
  ⟨241, 177, 7, 947266507712720983311764738443370966651942520991529341045855630991163812⟩]

def l16_12 : List (Nat × Nat) := []

theorem a16_12 : (g16_12).all (G33.approved 16 12 11) = true := by decide +kernel

theorem s16_12_0 : G33.spanB (G33.checked g16_12 l16_12) 0 128 = true := by decide +kernel

theorem s16_12_128 : G33.spanB (G33.checked g16_12 l16_12) 128 128 = true := by decide +kernel

theorem s16_12_256 : G33.spanB (G33.checked g16_12 l16_12) 256 128 = true := by decide +kernel

theorem s16_12_384 : G33.spanB (G33.checked g16_12 l16_12) 384 128 = true := by decide +kernel

theorem s16_12_512 : G33.spanB (G33.checked g16_12 l16_12) 512 128 = true := by decide +kernel

theorem s16_12_640 : G33.spanB (G33.checked g16_12 l16_12) 640 128 = true := by decide +kernel

theorem s16_12_768 : G33.spanB (G33.checked g16_12 l16_12) 768 128 = true := by decide +kernel

theorem s16_12_896 : G33.spanB (G33.checked g16_12 l16_12) 896 128 = true := by decide +kernel

theorem s16_12_1024 : G33.spanB (G33.checked g16_12 l16_12) 1024 128 = true := by decide +kernel

theorem s16_12_1152 : G33.spanB (G33.checked g16_12 l16_12) 1152 128 = true := by decide +kernel

theorem s16_12_1280 : G33.spanB (G33.checked g16_12 l16_12) 1280 128 = true := by decide +kernel

theorem s16_12_1408 : G33.spanB (G33.checked g16_12 l16_12) 1408 128 = true := by decide +kernel

theorem s16_12_1536 : G33.spanB (G33.checked g16_12 l16_12) 1536 128 = true := by decide +kernel

theorem e16_12 : ∀ j, j < 1664 → G33.checked g16_12 l16_12 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s16_12_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s16_12_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s16_12_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s16_12_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s16_12_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s16_12_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s16_12_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s16_12_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s16_12_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s16_12_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s16_12_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s16_12_1408 (by omega) (by omega)
  exact G33.readSpan s16_12_1536 (by omega) (by omega)

theorem shut16_12 : G33.Shut 11 (16, 12) :=
  G33.finish (G33.packCert g16_12 a16_12 e16_12) (by
    intro t ht
    simp [l16_12] at ht)

def g16_13 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 123621212740⟩,
  ⟨37, 31, 10, 86711124⟩,
  ⟨61, 11, 9, 541141263267657367⟩,
  ⟨61, 50, 9, 1752474268973154392⟩,
  ⟨73, 27, 9, 376007390538536519682⟩,
  ⟨73, 46, 9, 2728316738730371187913⟩,
  ⟨97, 22, 9, 154123879919147898556244495052⟩,
  ⟨97, 75, 9, 45058142330897661074510271752⟩,
  ⟨109, 33, 8, 1473192199461777888997328066188⟩,
  ⟨109, 76, 8, 412522483768480279127951012797665⟩,
  ⟨157, 28, 8, 99468219733387531960228347034070811285299724352⟩,
  ⟨157, 129, 8, 24367251526180673866158693201215587313670773064⟩,
  ⟨181, 19, 8, 1934000914882118693097998265347398407798225989670277205⟩,
  ⟨181, 162, 8, 1569163646467588354322701462828113542158809339175436896⟩,
  ⟨193, 81, 8, 8003252616260083938437277996488516459415358028175700754437⟩,
  ⟨193, 112, 8, 1582472690790838842535505875244893180201631818021903696567⟩,
  ⟨229, 107, 7, 173660953035342932718486548401956038110854655842880964765494331097252⟩]

def l16_13 : List (Nat × Nat) := []

theorem a16_13 : (g16_13).all (G33.approved 16 13 11) = true := by decide +kernel

theorem s16_13_0 : G33.spanB (G33.checked g16_13 l16_13) 0 128 = true := by decide +kernel

theorem s16_13_128 : G33.spanB (G33.checked g16_13 l16_13) 128 128 = true := by decide +kernel

theorem s16_13_256 : G33.spanB (G33.checked g16_13 l16_13) 256 128 = true := by decide +kernel

theorem s16_13_384 : G33.spanB (G33.checked g16_13 l16_13) 384 128 = true := by decide +kernel

theorem s16_13_512 : G33.spanB (G33.checked g16_13 l16_13) 512 128 = true := by decide +kernel

theorem s16_13_640 : G33.spanB (G33.checked g16_13 l16_13) 640 128 = true := by decide +kernel

theorem s16_13_768 : G33.spanB (G33.checked g16_13 l16_13) 768 128 = true := by decide +kernel

theorem s16_13_896 : G33.spanB (G33.checked g16_13 l16_13) 896 128 = true := by decide +kernel

theorem s16_13_1024 : G33.spanB (G33.checked g16_13 l16_13) 1024 128 = true := by decide +kernel

theorem s16_13_1152 : G33.spanB (G33.checked g16_13 l16_13) 1152 128 = true := by decide +kernel

theorem s16_13_1280 : G33.spanB (G33.checked g16_13 l16_13) 1280 128 = true := by decide +kernel

theorem s16_13_1408 : G33.spanB (G33.checked g16_13 l16_13) 1408 128 = true := by decide +kernel

theorem s16_13_1536 : G33.spanB (G33.checked g16_13 l16_13) 1536 128 = true := by decide +kernel

theorem e16_13 : ∀ j, j < 1664 → G33.checked g16_13 l16_13 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s16_13_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s16_13_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s16_13_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s16_13_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s16_13_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s16_13_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s16_13_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s16_13_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s16_13_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s16_13_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s16_13_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s16_13_1408 (by omega) (by omega)
  exact G33.readSpan s16_13_1536 (by omega) (by omega)

theorem shut16_13 : G33.Shut 11 (16, 13) :=
  G33.finish (G33.packCert g16_13 a16_13 e16_13) (by
    intro t ht
    simp [l16_13] at ht)

def g16_14 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 90415661193⟩,
  ⟨37, 31, 10, 40863007037⟩,
  ⟨61, 11, 9, 217268926794037552⟩,
  ⟨61, 50, 9, 1373745221078200328⟩,
  ⟨73, 27, 9, 3551635395061923993860⟩,
  ⟨73, 46, 9, 4209976859513008951333⟩,
  ⟨97, 22, 9, 61976545553843485344011956227⟩,
  ⟨97, 75, 9, 85041967743663665161590943933⟩,
  ⟨109, 33, 8, 83707049769393075452886712715816⟩,
  ⟨109, 76, 8, 348736702265949089667020365324992⟩,
  ⟨157, 28, 8, 116730313436370813723855881243002038201592070272⟩,
  ⟨157, 129, 8, 4357890256886119813446073895616897110868813056⟩,
  ⟨181, 19, 8, 1538727328649916669656289674608527339459437117544110112⟩,
  ⟨181, 162, 8, 15180803062035735668481170667796272001950285958663394⟩,
  ⟨193, 81, 8, 5308661196942310149702319988624384299591587488759710223011⟩,
  ⟨193, 112, 8, 1778080162545594493067004857521277551402449373045442732432⟩,
  ⟨229, 107, 7, 129749697030043873392006418505513825911323235099478220105931440541706⟩,
  ⟨229, 122, 7, 543911933401808219047349739994854862218056653614315351290186757081415⟩]

def l16_14 : List (Nat × Nat) := []

theorem a16_14 : (g16_14).all (G33.approved 16 14 11) = true := by decide +kernel

theorem s16_14_0 : G33.spanB (G33.checked g16_14 l16_14) 0 128 = true := by decide +kernel

theorem s16_14_128 : G33.spanB (G33.checked g16_14 l16_14) 128 128 = true := by decide +kernel

theorem s16_14_256 : G33.spanB (G33.checked g16_14 l16_14) 256 128 = true := by decide +kernel

theorem s16_14_384 : G33.spanB (G33.checked g16_14 l16_14) 384 128 = true := by decide +kernel

theorem s16_14_512 : G33.spanB (G33.checked g16_14 l16_14) 512 128 = true := by decide +kernel

theorem s16_14_640 : G33.spanB (G33.checked g16_14 l16_14) 640 128 = true := by decide +kernel

theorem s16_14_768 : G33.spanB (G33.checked g16_14 l16_14) 768 128 = true := by decide +kernel

theorem s16_14_896 : G33.spanB (G33.checked g16_14 l16_14) 896 128 = true := by decide +kernel

theorem s16_14_1024 : G33.spanB (G33.checked g16_14 l16_14) 1024 128 = true := by decide +kernel

theorem s16_14_1152 : G33.spanB (G33.checked g16_14 l16_14) 1152 128 = true := by decide +kernel

theorem s16_14_1280 : G33.spanB (G33.checked g16_14 l16_14) 1280 128 = true := by decide +kernel

theorem s16_14_1408 : G33.spanB (G33.checked g16_14 l16_14) 1408 128 = true := by decide +kernel

theorem s16_14_1536 : G33.spanB (G33.checked g16_14 l16_14) 1536 128 = true := by decide +kernel

theorem e16_14 : ∀ j, j < 1664 → G33.checked g16_14 l16_14 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s16_14_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s16_14_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s16_14_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s16_14_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s16_14_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s16_14_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s16_14_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s16_14_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s16_14_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s16_14_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s16_14_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s16_14_1408 (by omega) (by omega)
  exact G33.readSpan s16_14_1536 (by omega) (by omega)

theorem shut16_14 : G33.Shut 11 (16, 14) :=
  G33.finish (G33.packCert g16_14 a16_14 e16_14) (by
    intro t ht
    simp [l16_14] at ht)

def g16_15 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 77319957208⟩,
  ⟨37, 31, 10, 71613566275⟩,
  ⟨61, 11, 9, 1762044358076399688⟩,
  ⟨61, 50, 9, 288618383766719267⟩,
  ⟨73, 27, 9, 153054368656534031105⟩,
  ⟨73, 46, 9, 1192342709014253619257⟩,
  ⟨97, 22, 9, 2359979832649184347942887687⟩,
  ⟨97, 75, 9, 85622268134334961732016779416⟩,
  ⟨109, 33, 8, 41298085917313206044390311734685⟩,
  ⟨109, 76, 8, 20158884132999307469591362609249⟩,
  ⟨157, 28, 8, 166458534156960149998875200009099958704739764248⟩,
  ⟨157, 129, 8, 25807054013310163973753292444318228801401755655⟩,
  ⟨181, 19, 8, 2305060107113667266099062386305788129014613343850516608⟩,
  ⟨181, 162, 8, 106492322909228365795699316441324784288033326055954436⟩,
  ⟨193, 81, 8, 768272828934573505858145617370652124589276702792607190566⟩,
  ⟨193, 112, 8, 787420065760734481059375863032784158131516323961670474056⟩,
  ⟨229, 107, 7, 658909837936283398062305801922669233942138299987431411351379699586100⟩,
  ⟨229, 122, 7, 466331159539067533399650385444155388852941954176055151704733950937936⟩,
  ⟨241, 64, 7, 566594951163859851368333151584590659462547695009069499193736172882129496⟩,
  ⟨241, 177, 7, 251820928798893753152564100562638062307317137734076853632643504095394438⟩]

def l16_15 : List (Nat × Nat) := []

theorem a16_15 : (g16_15).all (G33.approved 16 15 11) = true := by decide +kernel

theorem s16_15_0 : G33.spanB (G33.checked g16_15 l16_15) 0 128 = true := by decide +kernel

theorem s16_15_128 : G33.spanB (G33.checked g16_15 l16_15) 128 128 = true := by decide +kernel

theorem s16_15_256 : G33.spanB (G33.checked g16_15 l16_15) 256 128 = true := by decide +kernel

theorem s16_15_384 : G33.spanB (G33.checked g16_15 l16_15) 384 128 = true := by decide +kernel

theorem s16_15_512 : G33.spanB (G33.checked g16_15 l16_15) 512 128 = true := by decide +kernel

theorem s16_15_640 : G33.spanB (G33.checked g16_15 l16_15) 640 128 = true := by decide +kernel

theorem s16_15_768 : G33.spanB (G33.checked g16_15 l16_15) 768 128 = true := by decide +kernel

theorem s16_15_896 : G33.spanB (G33.checked g16_15 l16_15) 896 128 = true := by decide +kernel

theorem s16_15_1024 : G33.spanB (G33.checked g16_15 l16_15) 1024 128 = true := by decide +kernel

theorem s16_15_1152 : G33.spanB (G33.checked g16_15 l16_15) 1152 128 = true := by decide +kernel

theorem s16_15_1280 : G33.spanB (G33.checked g16_15 l16_15) 1280 128 = true := by decide +kernel

theorem s16_15_1408 : G33.spanB (G33.checked g16_15 l16_15) 1408 128 = true := by decide +kernel

theorem s16_15_1536 : G33.spanB (G33.checked g16_15 l16_15) 1536 128 = true := by decide +kernel

theorem e16_15 : ∀ j, j < 1664 → G33.checked g16_15 l16_15 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s16_15_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s16_15_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s16_15_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s16_15_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s16_15_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s16_15_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s16_15_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s16_15_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s16_15_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s16_15_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s16_15_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s16_15_1408 (by omega) (by omega)
  exact G33.readSpan s16_15_1536 (by omega) (by omega)

theorem shut16_15 : G33.Shut 11 (16, 15) :=
  G33.finish (G33.packCert g16_15 a16_15 e16_15) (by
    intro t ht
    simp [l16_15] at ht)

end QEG

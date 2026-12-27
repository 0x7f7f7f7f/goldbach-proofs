import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 35+10i, 35+11i, 35+12i, 35+13i, 36+0i, 36+1i, 36+2i, 36+3i, 36+4i, 36+5i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g35_10 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 996165284⟩,
  ⟨37, 31, 10, 86711124⟩,
  ⟨61, 11, 9, 955159924716972899⟩,
  ⟨61, 50, 9, 229108037791757344⟩,
  ⟨73, 27, 9, 1125416351094983473172⟩,
  ⟨73, 46, 9, 485785401994503840768⟩,
  ⟨97, 22, 9, 52167569383636682353371124818⟩,
  ⟨97, 75, 9, 56075434448839902036503301730⟩,
  ⟨109, 33, 8, 11558696226195661618262321561913⟩,
  ⟨109, 76, 8, 474933490997117932069542332539581⟩,
  ⟨157, 28, 8, 97231500344276907375400523525151235598838750179⟩,
  ⟨157, 129, 8, 418149559493080136083926237945378691818199680⟩,
  ⟨181, 19, 8, 247933682855075169183889267918197221838970172706763564⟩,
  ⟨181, 162, 8, 1608079451710666112026880558041226705692837672785218311⟩,
  ⟨193, 81, 8, 768272828934573505858145617370652124589276702792607190566⟩,
  ⟨193, 112, 8, 490487631144667847592451894111971483351017808234601203145⟩,
  ⟨229, 107, 7, 30645916262432277760140405011051065437828522045525661042204758787082⟩]

def l35_10 : List (Nat × Nat) := []

theorem a35_10 : (g35_10).all (G33.approved 35 10 11) = true := by decide +kernel

theorem s35_10_0 : G33.spanB (G33.checked g35_10 l35_10) 0 128 = true := by decide +kernel

theorem s35_10_128 : G33.spanB (G33.checked g35_10 l35_10) 128 128 = true := by decide +kernel

theorem s35_10_256 : G33.spanB (G33.checked g35_10 l35_10) 256 128 = true := by decide +kernel

theorem s35_10_384 : G33.spanB (G33.checked g35_10 l35_10) 384 128 = true := by decide +kernel

theorem s35_10_512 : G33.spanB (G33.checked g35_10 l35_10) 512 128 = true := by decide +kernel

theorem s35_10_640 : G33.spanB (G33.checked g35_10 l35_10) 640 128 = true := by decide +kernel

theorem s35_10_768 : G33.spanB (G33.checked g35_10 l35_10) 768 128 = true := by decide +kernel

theorem s35_10_896 : G33.spanB (G33.checked g35_10 l35_10) 896 128 = true := by decide +kernel

theorem s35_10_1024 : G33.spanB (G33.checked g35_10 l35_10) 1024 128 = true := by decide +kernel

theorem s35_10_1152 : G33.spanB (G33.checked g35_10 l35_10) 1152 128 = true := by decide +kernel

theorem s35_10_1280 : G33.spanB (G33.checked g35_10 l35_10) 1280 128 = true := by decide +kernel

theorem s35_10_1408 : G33.spanB (G33.checked g35_10 l35_10) 1408 128 = true := by decide +kernel

theorem s35_10_1536 : G33.spanB (G33.checked g35_10 l35_10) 1536 128 = true := by decide +kernel

theorem e35_10 : ∀ j, j < 1664 → G33.checked g35_10 l35_10 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s35_10_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s35_10_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s35_10_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s35_10_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s35_10_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s35_10_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s35_10_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s35_10_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s35_10_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s35_10_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s35_10_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s35_10_1408 (by omega) (by omega)
  exact G33.readSpan s35_10_1536 (by omega) (by omega)

theorem shut35_10 : G33.Shut 11 (35, 10) :=
  G33.finish (G33.packCert g35_10 a35_10 e35_10) (by
    intro t ht
    simp [l35_10] at ht)

def g35_11 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 43420090939⟩,
  ⟨37, 31, 10, 40863007037⟩,
  ⟨61, 11, 9, 288618383766719267⟩,
  ⟨61, 50, 9, 563468302961936⟩,
  ⟨73, 27, 9, 526495861070182812448⟩,
  ⟨73, 46, 9, 2728316738730371187913⟩,
  ⟨97, 22, 9, 41671175102827201287595016456⟩,
  ⟨97, 75, 9, 50143388594986066453230805764⟩,
  ⟨109, 33, 8, 144536968535114454138942629995073⟩,
  ⟨109, 76, 8, 325431805614663872524353641168967⟩,
  ⟨157, 28, 8, 85664187336782294103337352207290614644667453515⟩,
  ⟨157, 129, 8, 6035187755523084791321832058165895662304514521⟩,
  ⟨181, 19, 8, 100605586157071638185616472155404489214421919334400⟩,
  ⟨181, 162, 8, 1894866154930446922773647398620324873350816677954724143⟩,
  ⟨193, 81, 8, 279012972286883631094957169053542765567984353284623704645⟩,
  ⟨193, 112, 8, 3604431055693074207269334129938356347931145637975088833224⟩]

def l35_11 : List (Nat × Nat) := []

theorem a35_11 : (g35_11).all (G33.approved 35 11 11) = true := by decide +kernel

theorem s35_11_0 : G33.spanB (G33.checked g35_11 l35_11) 0 128 = true := by decide +kernel

theorem s35_11_128 : G33.spanB (G33.checked g35_11 l35_11) 128 128 = true := by decide +kernel

theorem s35_11_256 : G33.spanB (G33.checked g35_11 l35_11) 256 128 = true := by decide +kernel

theorem s35_11_384 : G33.spanB (G33.checked g35_11 l35_11) 384 128 = true := by decide +kernel

theorem s35_11_512 : G33.spanB (G33.checked g35_11 l35_11) 512 128 = true := by decide +kernel

theorem s35_11_640 : G33.spanB (G33.checked g35_11 l35_11) 640 128 = true := by decide +kernel

theorem s35_11_768 : G33.spanB (G33.checked g35_11 l35_11) 768 128 = true := by decide +kernel

theorem s35_11_896 : G33.spanB (G33.checked g35_11 l35_11) 896 128 = true := by decide +kernel

theorem s35_11_1024 : G33.spanB (G33.checked g35_11 l35_11) 1024 128 = true := by decide +kernel

theorem s35_11_1152 : G33.spanB (G33.checked g35_11 l35_11) 1152 128 = true := by decide +kernel

theorem s35_11_1280 : G33.spanB (G33.checked g35_11 l35_11) 1280 128 = true := by decide +kernel

theorem s35_11_1408 : G33.spanB (G33.checked g35_11 l35_11) 1408 128 = true := by decide +kernel

theorem s35_11_1536 : G33.spanB (G33.checked g35_11 l35_11) 1536 128 = true := by decide +kernel

theorem e35_11 : ∀ j, j < 1664 → G33.checked g35_11 l35_11 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s35_11_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s35_11_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s35_11_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s35_11_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s35_11_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s35_11_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s35_11_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s35_11_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s35_11_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s35_11_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s35_11_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s35_11_1408 (by omega) (by omega)
  exact G33.readSpan s35_11_1536 (by omega) (by omega)

theorem shut35_11 : G33.Shut 11 (35, 11) :=
  G33.finish (G33.packCert g35_11 a35_11 e35_11) (by
    intro t ht
    simp [l35_11] at ht)

def g35_12 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 51666259040⟩,
  ⟨37, 31, 10, 71613566275⟩,
  ⟨61, 11, 9, 1373745221078200328⟩,
  ⟨61, 50, 9, 156662828856512512⟩,
  ⟨73, 27, 9, 5018602448409779529758⟩,
  ⟨73, 46, 9, 4209976859513008951333⟩,
  ⟨97, 22, 9, 32090653283933203044476453891⟩,
  ⟨97, 75, 9, 23329864984186832636912943184⟩,
  ⟨109, 33, 8, 165609965215303046218118834755920⟩,
  ⟨109, 76, 8, 41298085917313206044390311734685⟩,
  ⟨157, 28, 8, 91433243333327859349338779594141128568107307542⟩,
  ⟨157, 129, 8, 7144806690456148772326990073539263760498848264⟩,
  ⟨181, 19, 8, 1934000914882118693097998265347398407798225989670277205⟩,
  ⟨181, 162, 8, 851649317164035586777671328980552788710755550396713314⟩,
  ⟨193, 81, 8, 1572411075061236609929733384720221613354752440818861654627⟩,
  ⟨193, 112, 8, 6696485368473851703868100613309855019953996879962780049600⟩,
  ⟨229, 107, 7, 597333945698064759760169899353636903089620030845610239827200272982044⟩,
  ⟨229, 122, 7, 629415332532914402006227834504648439284262341750340936957308324241⟩,
  ⟨241, 64, 7, 1798843492818026204960777073193766487161185710130307126569943836632713584⟩,
  ⟨241, 177, 7, 717799101087185581841022593713005189269607536663056599414562549212910368⟩]

def l35_12 : List (Nat × Nat) := []

theorem a35_12 : (g35_12).all (G33.approved 35 12 11) = true := by decide +kernel

theorem s35_12_0 : G33.spanB (G33.checked g35_12 l35_12) 0 128 = true := by decide +kernel

theorem s35_12_128 : G33.spanB (G33.checked g35_12 l35_12) 128 128 = true := by decide +kernel

theorem s35_12_256 : G33.spanB (G33.checked g35_12 l35_12) 256 128 = true := by decide +kernel

theorem s35_12_384 : G33.spanB (G33.checked g35_12 l35_12) 384 128 = true := by decide +kernel

theorem s35_12_512 : G33.spanB (G33.checked g35_12 l35_12) 512 128 = true := by decide +kernel

theorem s35_12_640 : G33.spanB (G33.checked g35_12 l35_12) 640 128 = true := by decide +kernel

theorem s35_12_768 : G33.spanB (G33.checked g35_12 l35_12) 768 128 = true := by decide +kernel

theorem s35_12_896 : G33.spanB (G33.checked g35_12 l35_12) 896 128 = true := by decide +kernel

theorem s35_12_1024 : G33.spanB (G33.checked g35_12 l35_12) 1024 128 = true := by decide +kernel

theorem s35_12_1152 : G33.spanB (G33.checked g35_12 l35_12) 1152 128 = true := by decide +kernel

theorem s35_12_1280 : G33.spanB (G33.checked g35_12 l35_12) 1280 128 = true := by decide +kernel

theorem s35_12_1408 : G33.spanB (G33.checked g35_12 l35_12) 1408 128 = true := by decide +kernel

theorem s35_12_1536 : G33.spanB (G33.checked g35_12 l35_12) 1536 128 = true := by decide +kernel

theorem e35_12 : ∀ j, j < 1664 → G33.checked g35_12 l35_12 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s35_12_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s35_12_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s35_12_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s35_12_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s35_12_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s35_12_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s35_12_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s35_12_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s35_12_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s35_12_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s35_12_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s35_12_1408 (by omega) (by omega)
  exact G33.readSpan s35_12_1536 (by omega) (by omega)

theorem shut35_12 : G33.Shut 11 (35, 12) :=
  G33.finish (G33.packCert g35_12 a35_12 e35_12) (by
    intro t ht
    simp [l35_12] at ht)

def g35_13 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 112495597832⟩,
  ⟨37, 31, 10, 64961474661⟩,
  ⟨61, 11, 9, 1752474268973154392⟩,
  ⟨61, 50, 9, 75278037629529392⟩,
  ⟨73, 27, 9, 1560408641527979714227⟩,
  ⟨73, 46, 9, 1192342709014253619257⟩,
  ⟨97, 22, 9, 19849721686398993864824550211⟩,
  ⟨97, 75, 9, 49894846123303265566216842754⟩,
  ⟨109, 33, 8, 163247189732901579739091899412482⟩,
  ⟨109, 76, 8, 83707049769393075452886712715816⟩,
  ⟨157, 28, 8, 3083814231669728481155921124055361615852212268⟩,
  ⟨157, 129, 8, 23137050940460325282018507298678830075119675592⟩,
  ⟨181, 19, 8, 1538727328649916669656289674608527339459437117544110112⟩,
  ⟨181, 162, 8, 223041226405414997767700491542988542748794115550408719⟩,
  ⟨193, 81, 8, 10254050794492852096285122029005094490823465974429605765152⟩,
  ⟨193, 112, 8, 7949294010574167536357582301273723965318008118465440552760⟩,
  ⟨229, 107, 7, 593334314967596355131014401351224654261059368037178275134134381017265⟩,
  ⟨229, 122, 7, 658909837936283398062305801922669233942138299987431411351379699586100⟩,
  ⟨241, 64, 7, 1067049623581502774216107339602185872524855428302324224653995727820854054⟩]

def l35_13 : List (Nat × Nat) := []

theorem a35_13 : (g35_13).all (G33.approved 35 13 11) = true := by decide +kernel

theorem s35_13_0 : G33.spanB (G33.checked g35_13 l35_13) 0 128 = true := by decide +kernel

theorem s35_13_128 : G33.spanB (G33.checked g35_13 l35_13) 128 128 = true := by decide +kernel

theorem s35_13_256 : G33.spanB (G33.checked g35_13 l35_13) 256 128 = true := by decide +kernel

theorem s35_13_384 : G33.spanB (G33.checked g35_13 l35_13) 384 128 = true := by decide +kernel

theorem s35_13_512 : G33.spanB (G33.checked g35_13 l35_13) 512 128 = true := by decide +kernel

theorem s35_13_640 : G33.spanB (G33.checked g35_13 l35_13) 640 128 = true := by decide +kernel

theorem s35_13_768 : G33.spanB (G33.checked g35_13 l35_13) 768 128 = true := by decide +kernel

theorem s35_13_896 : G33.spanB (G33.checked g35_13 l35_13) 896 128 = true := by decide +kernel

theorem s35_13_1024 : G33.spanB (G33.checked g35_13 l35_13) 1024 128 = true := by decide +kernel

theorem s35_13_1152 : G33.spanB (G33.checked g35_13 l35_13) 1152 128 = true := by decide +kernel

theorem s35_13_1280 : G33.spanB (G33.checked g35_13 l35_13) 1280 128 = true := by decide +kernel

theorem s35_13_1408 : G33.spanB (G33.checked g35_13 l35_13) 1408 128 = true := by decide +kernel

theorem s35_13_1536 : G33.spanB (G33.checked g35_13 l35_13) 1536 128 = true := by decide +kernel

theorem e35_13 : ∀ j, j < 1664 → G33.checked g35_13 l35_13 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s35_13_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s35_13_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s35_13_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s35_13_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s35_13_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s35_13_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s35_13_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s35_13_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s35_13_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s35_13_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s35_13_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s35_13_1408 (by omega) (by omega)
  exact G33.readSpan s35_13_1536 (by omega) (by omega)

theorem shut35_13 : G33.Shut 11 (35, 13) :=
  G33.finish (G33.packCert g35_13 a35_13 e35_13) (by
    intro t ht
    simp [l35_13] at ht)

def g36_0 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 104258352273⟩,
  ⟨37, 31, 10, 104258352273⟩,
  ⟨61, 11, 9, 563468302961936⟩,
  ⟨61, 50, 9, 563468302961936⟩,
  ⟨73, 27, 9, 215192750293779493250⟩,
  ⟨73, 46, 9, 215192750293779493250⟩,
  ⟨97, 22, 9, 91803207086048836858889118804⟩,
  ⟨97, 75, 9, 91803207086048836858889118804⟩,
  ⟨109, 33, 8, 566739651453469154718096764815360⟩,
  ⟨109, 76, 8, 566739651453469154718096764815360⟩,
  ⟨157, 28, 8, 1438421915385816786854579323326114206690306116⟩,
  ⟨157, 129, 8, 1438421915385816786854579323326114206690306116⟩,
  ⟨181, 19, 8, 3756439569478444777224411865973049870985052851258021⟩,
  ⟨181, 162, 8, 3756439569478444777224411865973049870985052851258021⟩,
  ⟨193, 81, 8, 4386591195813432583129894793085434089243968672980326679568⟩,
  ⟨193, 112, 8, 4386591195813432583129894793085434089243968672980326679568⟩,
  ⟨229, 107, 7, 824810223309576840576628539373418626642606209277037264224276334102634⟩,
  ⟨229, 122, 7, 824810223309576840576628539373418626642606209277037264224276334102634⟩]

def l36_0 : List (Nat × Nat) := [(16943, 13307)]

theorem a36_0 : (g36_0).all (G33.approved 36 0 11) = true := by decide +kernel

theorem s36_0_0 : G33.spanB (G33.checked g36_0 l36_0) 0 128 = true := by decide +kernel

theorem s36_0_128 : G33.spanB (G33.checked g36_0 l36_0) 128 128 = true := by decide +kernel

theorem s36_0_256 : G33.spanB (G33.checked g36_0 l36_0) 256 128 = true := by decide +kernel

theorem s36_0_384 : G33.spanB (G33.checked g36_0 l36_0) 384 128 = true := by decide +kernel

theorem s36_0_512 : G33.spanB (G33.checked g36_0 l36_0) 512 128 = true := by decide +kernel

theorem s36_0_640 : G33.spanB (G33.checked g36_0 l36_0) 640 128 = true := by decide +kernel

theorem s36_0_768 : G33.spanB (G33.checked g36_0 l36_0) 768 128 = true := by decide +kernel

theorem s36_0_896 : G33.spanB (G33.checked g36_0 l36_0) 896 128 = true := by decide +kernel

theorem s36_0_1024 : G33.spanB (G33.checked g36_0 l36_0) 1024 128 = true := by decide +kernel

theorem s36_0_1152 : G33.spanB (G33.checked g36_0 l36_0) 1152 128 = true := by decide +kernel

theorem s36_0_1280 : G33.spanB (G33.checked g36_0 l36_0) 1280 128 = true := by decide +kernel

theorem s36_0_1408 : G33.spanB (G33.checked g36_0 l36_0) 1408 128 = true := by decide +kernel

theorem s36_0_1536 : G33.spanB (G33.checked g36_0 l36_0) 1536 128 = true := by decide +kernel

theorem e36_0 : ∀ j, j < 1664 → G33.checked g36_0 l36_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s36_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s36_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s36_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s36_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s36_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s36_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s36_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s36_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s36_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s36_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s36_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s36_0_1408 (by omega) (by omega)
  exact G33.readSpan s36_0_1536 (by omega) (by omega)

theorem shut36_0 : G33.Shut 11 (36, 0) :=
  G33.finish (G33.packCert g36_0 a36_0 e36_0) (by
    intro t ht
    simp only [l36_0, List.mem_cons, List.mem_nil_iff, or_false] at ht
    subst ht
    · unfold G33.Costs; exact ⟨101, 0, by norm_num, by norm_num⟩)

def g36_1 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 29356015634⟩,
  ⟨37, 31, 10, 71555327024⟩,
  ⟨61, 11, 9, 229108037791757344⟩,
  ⟨61, 50, 9, 156662828856512512⟩,
  ⟨73, 27, 9, 2068636702444840593927⟩,
  ⟨73, 46, 9, 7638467513223500274515⟩,
  ⟨97, 22, 9, 24784922938697845911251543170⟩,
  ⟨97, 75, 9, 20440678486120149003908060548⟩,
  ⟨109, 33, 8, 367085213334742642329431117510800⟩,
  ⟨109, 76, 8, 494393338786247387250052802699648⟩,
  ⟨157, 28, 8, 7151518743067414080748117942457207133752035137⟩,
  ⟨157, 129, 8, 21199671787134511890660792121362349910261309507⟩,
  ⟨181, 19, 8, 445617388482345993162100218745657487781657439812291440⟩,
  ⟨181, 162, 8, 229096410593973492201390493024547128480176407599424588⟩,
  ⟨193, 81, 8, 4708465565306330144720990574748698375522480980429436432413⟩,
  ⟨193, 112, 8, 11801772900886955882023848948425137396746428377867830493218⟩,
  ⟨229, 107, 7, 240997411308985719730013489070059617963365260921707319428360339503429⟩,
  ⟨229, 122, 7, 178896017555848488836881094542684827859602276980439554901211923091664⟩,
  ⟨241, 64, 7, 1752462893880860409626730795466225743553436437911549441341070816313488⟩]

def l36_1 : List (Nat × Nat) := []

theorem a36_1 : (g36_1).all (G33.approved 36 1 11) = true := by decide +kernel

theorem s36_1_0 : G33.spanB (G33.checked g36_1 l36_1) 0 128 = true := by decide +kernel

theorem s36_1_128 : G33.spanB (G33.checked g36_1 l36_1) 128 128 = true := by decide +kernel

theorem s36_1_256 : G33.spanB (G33.checked g36_1 l36_1) 256 128 = true := by decide +kernel

theorem s36_1_384 : G33.spanB (G33.checked g36_1 l36_1) 384 128 = true := by decide +kernel

theorem s36_1_512 : G33.spanB (G33.checked g36_1 l36_1) 512 128 = true := by decide +kernel

theorem s36_1_640 : G33.spanB (G33.checked g36_1 l36_1) 640 128 = true := by decide +kernel

theorem s36_1_768 : G33.spanB (G33.checked g36_1 l36_1) 768 128 = true := by decide +kernel

theorem s36_1_896 : G33.spanB (G33.checked g36_1 l36_1) 896 128 = true := by decide +kernel

theorem s36_1_1024 : G33.spanB (G33.checked g36_1 l36_1) 1024 128 = true := by decide +kernel

theorem s36_1_1152 : G33.spanB (G33.checked g36_1 l36_1) 1152 128 = true := by decide +kernel

theorem s36_1_1280 : G33.spanB (G33.checked g36_1 l36_1) 1280 128 = true := by decide +kernel

theorem s36_1_1408 : G33.spanB (G33.checked g36_1 l36_1) 1408 128 = true := by decide +kernel

theorem s36_1_1536 : G33.spanB (G33.checked g36_1 l36_1) 1536 128 = true := by decide +kernel

theorem e36_1 : ∀ j, j < 1664 → G33.checked g36_1 l36_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s36_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s36_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s36_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s36_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s36_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s36_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s36_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s36_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s36_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s36_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s36_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s36_1_1408 (by omega) (by omega)
  exact G33.readSpan s36_1_1536 (by omega) (by omega)

theorem shut36_1 : G33.Shut 11 (36, 1) :=
  G33.finish (G33.packCert g36_1 a36_1 e36_1) (by
    intro t ht
    simp [l36_1] at ht)

def g36_2 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 18260110379⟩,
  ⟨37, 31, 10, 96276644108⟩,
  ⟨61, 11, 9, 82190738863137793⟩,
  ⟨61, 50, 9, 75278037629529392⟩,
  ⟨73, 27, 9, 60571629494693054529⟩,
  ⟨73, 46, 9, 3793690925656793210940⟩,
  ⟨97, 22, 9, 3880077524239547239233259908⟩,
  ⟨97, 75, 9, 79385334689752081963403720601⟩,
  ⟨109, 33, 8, 399766045253557673627454167059488⟩,
  ⟨109, 76, 8, 81545745394770704942985676412180⟩,
  ⟨157, 28, 8, 91369028157276952060221222706845946505831828481⟩,
  ⟨157, 129, 8, 60571786287861061140077015304447702812923560256⟩,
  ⟨181, 19, 8, 882597925665756157401270043335688130208053063649959649⟩,
  ⟨181, 162, 8, 2733150253202620955920103674914141116207831041890731408⟩,
  ⟨193, 81, 8, 3268087421155552635273902008966981111267324150845737844354⟩,
  ⟨193, 112, 8, 5253999476249732731112787942378375291058394512908539429587⟩,
  ⟨229, 107, 7, 1158589532862760707953884640169769562321691109481680492930398037063⟩]

def l36_2 : List (Nat × Nat) := []

theorem a36_2 : (g36_2).all (G33.approved 36 2 11) = true := by decide +kernel

theorem s36_2_0 : G33.spanB (G33.checked g36_2 l36_2) 0 128 = true := by decide +kernel

theorem s36_2_128 : G33.spanB (G33.checked g36_2 l36_2) 128 128 = true := by decide +kernel

theorem s36_2_256 : G33.spanB (G33.checked g36_2 l36_2) 256 128 = true := by decide +kernel

theorem s36_2_384 : G33.spanB (G33.checked g36_2 l36_2) 384 128 = true := by decide +kernel

theorem s36_2_512 : G33.spanB (G33.checked g36_2 l36_2) 512 128 = true := by decide +kernel

theorem s36_2_640 : G33.spanB (G33.checked g36_2 l36_2) 640 128 = true := by decide +kernel

theorem s36_2_768 : G33.spanB (G33.checked g36_2 l36_2) 768 128 = true := by decide +kernel

theorem s36_2_896 : G33.spanB (G33.checked g36_2 l36_2) 896 128 = true := by decide +kernel

theorem s36_2_1024 : G33.spanB (G33.checked g36_2 l36_2) 1024 128 = true := by decide +kernel

theorem s36_2_1152 : G33.spanB (G33.checked g36_2 l36_2) 1152 128 = true := by decide +kernel

theorem s36_2_1280 : G33.spanB (G33.checked g36_2 l36_2) 1280 128 = true := by decide +kernel

theorem s36_2_1408 : G33.spanB (G33.checked g36_2 l36_2) 1408 128 = true := by decide +kernel

theorem s36_2_1536 : G33.spanB (G33.checked g36_2 l36_2) 1536 128 = true := by decide +kernel

theorem e36_2 : ∀ j, j < 1664 → G33.checked g36_2 l36_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s36_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s36_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s36_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s36_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s36_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s36_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s36_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s36_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s36_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s36_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s36_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s36_2_1408 (by omega) (by omega)
  exact G33.readSpan s36_2_1536 (by omega) (by omega)

theorem shut36_2 : G33.Shut 11 (36, 2) :=
  G33.finish (G33.packCert g36_2 a36_2 e36_2) (by
    intro t ht
    simp [l36_2] at ht)

def g36_3 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 36777329870⟩,
  ⟨37, 31, 10, 20804803056⟩,
  ⟨61, 11, 9, 892847448017338947⟩,
  ⟨61, 50, 9, 2657387869636897⟩,
  ⟨73, 27, 9, 2405575522276334126092⟩,
  ⟨73, 46, 9, 4814652127975501103220⟩,
  ⟨97, 22, 9, 11663419868496300269275219434⟩,
  ⟨97, 75, 9, 82703222778294630267965083657⟩,
  ⟨109, 33, 8, 163452713362502187848955859767878⟩,
  ⟨109, 76, 8, 53917327995385081034756955817927⟩,
  ⟨157, 28, 8, 23577898658192290303371751937575595535014934064⟩,
  ⟨157, 129, 8, 48761332088786966511012828653811639152250471302⟩,
  ⟨181, 19, 8, 106492322909228365795699316441324784288033326055954436⟩,
  ⟨181, 162, 8, 2423710967019794327378733053950065675967141739105583616⟩,
  ⟨193, 81, 8, 537194342145209735184636368959082173073885575612029010436⟩,
  ⟨193, 112, 8, 4807869625545983342390723997555647839594174782314836394547⟩,
  ⟨229, 107, 7, 337145176632202290559765790544605281221327796597225623657547735044247⟩]

def l36_3 : List (Nat × Nat) := []

theorem a36_3 : (g36_3).all (G33.approved 36 3 11) = true := by decide +kernel

theorem s36_3_0 : G33.spanB (G33.checked g36_3 l36_3) 0 128 = true := by decide +kernel

theorem s36_3_128 : G33.spanB (G33.checked g36_3 l36_3) 128 128 = true := by decide +kernel

theorem s36_3_256 : G33.spanB (G33.checked g36_3 l36_3) 256 128 = true := by decide +kernel

theorem s36_3_384 : G33.spanB (G33.checked g36_3 l36_3) 384 128 = true := by decide +kernel

theorem s36_3_512 : G33.spanB (G33.checked g36_3 l36_3) 512 128 = true := by decide +kernel

theorem s36_3_640 : G33.spanB (G33.checked g36_3 l36_3) 640 128 = true := by decide +kernel

theorem s36_3_768 : G33.spanB (G33.checked g36_3 l36_3) 768 128 = true := by decide +kernel

theorem s36_3_896 : G33.spanB (G33.checked g36_3 l36_3) 896 128 = true := by decide +kernel

theorem s36_3_1024 : G33.spanB (G33.checked g36_3 l36_3) 1024 128 = true := by decide +kernel

theorem s36_3_1152 : G33.spanB (G33.checked g36_3 l36_3) 1152 128 = true := by decide +kernel

theorem s36_3_1280 : G33.spanB (G33.checked g36_3 l36_3) 1280 128 = true := by decide +kernel

theorem s36_3_1408 : G33.spanB (G33.checked g36_3 l36_3) 1408 128 = true := by decide +kernel

theorem s36_3_1536 : G33.spanB (G33.checked g36_3 l36_3) 1536 128 = true := by decide +kernel

theorem e36_3 : ∀ j, j < 1664 → G33.checked g36_3 l36_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s36_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s36_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s36_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s36_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s36_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s36_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s36_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s36_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s36_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s36_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s36_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s36_3_1408 (by omega) (by omega)
  exact G33.readSpan s36_3_1536 (by omega) (by omega)

theorem shut36_3 : G33.Shut 11 (36, 3) :=
  G33.finish (G33.packCert g36_3 a36_3 e36_3) (by
    intro t ht
    simp [l36_3] at ht)

def g36_4 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 1393975625⟩,
  ⟨37, 31, 10, 86711124⟩,
  ⟨61, 11, 9, 373253923845827346⟩,
  ⟨61, 50, 9, 1193457612507842957⟩,
  ⟨73, 27, 9, 4727213260444483524768⟩,
  ⟨73, 46, 9, 657538356078578828051⟩,
  ⟨97, 22, 9, 1407690537185491805625159889⟩,
  ⟨97, 75, 9, 124807103836035010787583079379⟩,
  ⟨109, 33, 8, 187874816465361356768785197302114⟩,
  ⟨109, 76, 8, 507080199585290615445975003562138⟩,
  ⟨157, 28, 8, 12335908458045321267815582980605774743510452242⟩,
  ⟨157, 129, 8, 87129015453934372932865577479251519151399060228⟩,
  ⟨181, 19, 8, 15180803062035735668481170667796272001950285958663394⟩,
  ⟨181, 162, 8, 205805920331595352734530302209281873043354504688674377⟩,
  ⟨193, 81, 8, 1976650625004324670140817307355431229896016879044295428140⟩,
  ⟨193, 112, 8, 11003707437482022211095715454161347508715364961474752070664⟩,
  ⟨229, 107, 7, 513935556828248121572080807362211181417268082217658334435038890038170⟩,
  ⟨229, 122, 7, 7247627447749428122438686727263018647440546482755391735729503537336⟩]

def l36_4 : List (Nat × Nat) := []

theorem a36_4 : (g36_4).all (G33.approved 36 4 11) = true := by decide +kernel

theorem s36_4_0 : G33.spanB (G33.checked g36_4 l36_4) 0 128 = true := by decide +kernel

theorem s36_4_128 : G33.spanB (G33.checked g36_4 l36_4) 128 128 = true := by decide +kernel

theorem s36_4_256 : G33.spanB (G33.checked g36_4 l36_4) 256 128 = true := by decide +kernel

theorem s36_4_384 : G33.spanB (G33.checked g36_4 l36_4) 384 128 = true := by decide +kernel

theorem s36_4_512 : G33.spanB (G33.checked g36_4 l36_4) 512 128 = true := by decide +kernel

theorem s36_4_640 : G33.spanB (G33.checked g36_4 l36_4) 640 128 = true := by decide +kernel

theorem s36_4_768 : G33.spanB (G33.checked g36_4 l36_4) 768 128 = true := by decide +kernel

theorem s36_4_896 : G33.spanB (G33.checked g36_4 l36_4) 896 128 = true := by decide +kernel

theorem s36_4_1024 : G33.spanB (G33.checked g36_4 l36_4) 1024 128 = true := by decide +kernel

theorem s36_4_1152 : G33.spanB (G33.checked g36_4 l36_4) 1152 128 = true := by decide +kernel

theorem s36_4_1280 : G33.spanB (G33.checked g36_4 l36_4) 1280 128 = true := by decide +kernel

theorem s36_4_1408 : G33.spanB (G33.checked g36_4 l36_4) 1408 128 = true := by decide +kernel

theorem s36_4_1536 : G33.spanB (G33.checked g36_4 l36_4) 1536 128 = true := by decide +kernel

theorem e36_4 : ∀ j, j < 1664 → G33.checked g36_4 l36_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s36_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s36_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s36_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s36_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s36_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s36_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s36_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s36_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s36_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s36_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s36_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s36_4_1408 (by omega) (by omega)
  exact G33.readSpan s36_4_1536 (by omega) (by omega)

theorem shut36_4 : G33.Shut 11 (36, 4) :=
  G33.finish (G33.packCert g36_4 a36_4 e36_4) (by
    intro t ht
    simp [l36_4] at ht)

def g36_5 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 10742514593⟩,
  ⟨37, 31, 10, 40863007037⟩,
  ⟨61, 11, 9, 432490754021135874⟩,
  ⟨61, 50, 9, 1312208762290969896⟩,
  ⟨73, 27, 9, 38066720688013438224⟩,
  ⟨73, 46, 9, 87929357781159085078⟩,
  ⟨97, 22, 9, 43511998684271588259557345938⟩,
  ⟨97, 75, 9, 31014698012442837261041685666⟩,
  ⟨109, 33, 8, 492571086474707018172565221574881⟩,
  ⟨109, 76, 8, 123608119730747906220096810254536⟩,
  ⟨157, 28, 8, 2677516908446715109978901400375893145193358808⟩,
  ⟨157, 129, 8, 11426388526916884067964526383619942423681329508⟩,
  ⟨181, 19, 8, 1569163646467588354322701462828113542158809339175436896⟩,
  ⟨181, 162, 8, 769251888576280607373766043299348430727568924023636001⟩,
  ⟨193, 81, 8, 9576055875681097048257147374311644569012831610943047843976⟩,
  ⟨193, 112, 8, 245991774386361312126891803171606780078417923834562268176⟩,
  ⟨229, 107, 7, 660547078350057762890158390204842607050389911682920265547294024719116⟩,
  ⟨229, 122, 7, 326284650729678827510401267122899707648255402938693562718097642375808⟩]

def l36_5 : List (Nat × Nat) := []

theorem a36_5 : (g36_5).all (G33.approved 36 5 11) = true := by decide +kernel

theorem s36_5_0 : G33.spanB (G33.checked g36_5 l36_5) 0 128 = true := by decide +kernel

theorem s36_5_128 : G33.spanB (G33.checked g36_5 l36_5) 128 128 = true := by decide +kernel

theorem s36_5_256 : G33.spanB (G33.checked g36_5 l36_5) 256 128 = true := by decide +kernel

theorem s36_5_384 : G33.spanB (G33.checked g36_5 l36_5) 384 128 = true := by decide +kernel

theorem s36_5_512 : G33.spanB (G33.checked g36_5 l36_5) 512 128 = true := by decide +kernel

theorem s36_5_640 : G33.spanB (G33.checked g36_5 l36_5) 640 128 = true := by decide +kernel

theorem s36_5_768 : G33.spanB (G33.checked g36_5 l36_5) 768 128 = true := by decide +kernel

theorem s36_5_896 : G33.spanB (G33.checked g36_5 l36_5) 896 128 = true := by decide +kernel

theorem s36_5_1024 : G33.spanB (G33.checked g36_5 l36_5) 1024 128 = true := by decide +kernel

theorem s36_5_1152 : G33.spanB (G33.checked g36_5 l36_5) 1152 128 = true := by decide +kernel

theorem s36_5_1280 : G33.spanB (G33.checked g36_5 l36_5) 1280 128 = true := by decide +kernel

theorem s36_5_1408 : G33.spanB (G33.checked g36_5 l36_5) 1408 128 = true := by decide +kernel

theorem s36_5_1536 : G33.spanB (G33.checked g36_5 l36_5) 1536 128 = true := by decide +kernel

theorem e36_5 : ∀ j, j < 1664 → G33.checked g36_5 l36_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s36_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s36_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s36_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s36_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s36_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s36_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s36_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s36_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s36_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s36_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s36_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s36_5_1408 (by omega) (by omega)
  exact G33.readSpan s36_5_1536 (by omega) (by omega)

theorem shut36_5 : G33.Shut 11 (36, 5) :=
  G33.finish (G33.packCert g36_5 a36_5 e36_5) (by
    intro t ht
    simp [l36_5] at ht)

end QEG

import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 6+1i, 6+2i, 6+3i, 6+4i, 6+5i, 6+6i, 7+0i, 7+1i, 7+2i, 7+3i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g6_1 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 86711124⟩,
  ⟨37, 31, 10, 71613566275⟩,
  ⟨61, 11, 9, 108475105466098852⟩,
  ⟨61, 50, 9, 1752474268973154392⟩,
  ⟨73, 27, 9, 355268182360602264800⟩,
  ⟨73, 46, 9, 5710465953238689752233⟩,
  ⟨97, 22, 9, 99170617689733078878650162567⟩,
  ⟨97, 75, 9, 28359098631189663360118506112⟩,
  ⟨109, 33, 8, 170845938579744570213554092513964⟩,
  ⟨109, 76, 8, 238793683348706957236184988074759⟩,
  ⟨157, 28, 8, 26552001849158782845212990322110844904469252232⟩,
  ⟨157, 129, 8, 108662843486399713077484472414128347424741377668⟩,
  ⟨181, 19, 8, 1294394507526691082372975998181775337795730309643044631⟩,
  ⟨181, 162, 8, 414319820551454278409494391636969083190307394575733300⟩,
  ⟨193, 81, 8, 819415953342193991267431132698788734856868609345651966529⟩,
  ⟨193, 112, 8, 2208493821236216854274588704261555292904927079074136657924⟩]

def l6_1 : List (Nat × Nat) := [(397, 13104)]

theorem a6_1 : (g6_1).all (G33.approved 6 1 11) = true := by decide +kernel

theorem s6_1_0 : G33.spanB (G33.checked g6_1 l6_1) 0 128 = true := by decide +kernel

theorem s6_1_128 : G33.spanB (G33.checked g6_1 l6_1) 128 128 = true := by decide +kernel

theorem s6_1_256 : G33.spanB (G33.checked g6_1 l6_1) 256 128 = true := by decide +kernel

theorem s6_1_384 : G33.spanB (G33.checked g6_1 l6_1) 384 128 = true := by decide +kernel

theorem s6_1_512 : G33.spanB (G33.checked g6_1 l6_1) 512 128 = true := by decide +kernel

theorem s6_1_640 : G33.spanB (G33.checked g6_1 l6_1) 640 128 = true := by decide +kernel

theorem s6_1_768 : G33.spanB (G33.checked g6_1 l6_1) 768 128 = true := by decide +kernel

theorem s6_1_896 : G33.spanB (G33.checked g6_1 l6_1) 896 128 = true := by decide +kernel

theorem s6_1_1024 : G33.spanB (G33.checked g6_1 l6_1) 1024 128 = true := by decide +kernel

theorem s6_1_1152 : G33.spanB (G33.checked g6_1 l6_1) 1152 128 = true := by decide +kernel

theorem s6_1_1280 : G33.spanB (G33.checked g6_1 l6_1) 1280 128 = true := by decide +kernel

theorem s6_1_1408 : G33.spanB (G33.checked g6_1 l6_1) 1408 128 = true := by decide +kernel

theorem s6_1_1536 : G33.spanB (G33.checked g6_1 l6_1) 1536 128 = true := by decide +kernel

theorem e6_1 : ∀ j, j < 1664 → G33.checked g6_1 l6_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s6_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s6_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s6_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s6_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s6_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s6_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s6_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s6_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s6_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s6_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s6_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s6_1_1408 (by omega) (by omega)
  exact G33.readSpan s6_1_1536 (by omega) (by omega)

theorem shut6_1 : G33.Shut 11 (6, 1) :=
  G33.finish (G33.packCert g6_1 a6_1 e6_1) (by
    intro t ht
    simp only [l6_1, List.mem_cons, List.mem_nil_iff, or_false] at ht
    subst ht
    · unfold G33.Costs; exact ⟨-2099, 316, by norm_num, by norm_num⟩)

def g6_2 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 20804803056⟩,
  ⟨37, 31, 10, 64961474661⟩,
  ⟨61, 11, 9, 1337717523566825613⟩,
  ⟨61, 50, 9, 1373745221078200328⟩,
  ⟨73, 27, 9, 2960003311336788919024⟩,
  ⟨73, 46, 9, 38066720688013438224⟩,
  ⟨97, 22, 9, 45187490644878707223118759939⟩,
  ⟨97, 75, 9, 61987166462953948351398789252⟩,
  ⟨109, 33, 8, 179145523669573597535401557533704⟩,
  ⟨109, 76, 8, 334680199941382779427446386383384⟩,
  ⟨157, 28, 8, 931431159247462068624610321092498711672893632⟩,
  ⟨157, 129, 8, 24985381199872894198717935913135973498011910958⟩,
  ⟨181, 19, 8, 247933682855075169183889267918197221838970172706763564⟩,
  ⟨181, 162, 8, 629942441599400733289910077188632575567708579203987224⟩,
  ⟨193, 81, 8, 418996478049347796411907387220043108370208443974161728576⟩,
  ⟨193, 112, 8, 4735803821543852518026164792083726434666470991305862972674⟩,
  ⟨229, 107, 7, 117136613561397141654203957484361893245731338609679953767082202972296⟩,
  ⟨229, 122, 7, 1158589532862760707953884640169769562321691109481680492930398037063⟩]

def l6_2 : List (Nat × Nat) := []

theorem a6_2 : (g6_2).all (G33.approved 6 2 11) = true := by decide +kernel

theorem s6_2_0 : G33.spanB (G33.checked g6_2 l6_2) 0 128 = true := by decide +kernel

theorem s6_2_128 : G33.spanB (G33.checked g6_2 l6_2) 128 128 = true := by decide +kernel

theorem s6_2_256 : G33.spanB (G33.checked g6_2 l6_2) 256 128 = true := by decide +kernel

theorem s6_2_384 : G33.spanB (G33.checked g6_2 l6_2) 384 128 = true := by decide +kernel

theorem s6_2_512 : G33.spanB (G33.checked g6_2 l6_2) 512 128 = true := by decide +kernel

theorem s6_2_640 : G33.spanB (G33.checked g6_2 l6_2) 640 128 = true := by decide +kernel

theorem s6_2_768 : G33.spanB (G33.checked g6_2 l6_2) 768 128 = true := by decide +kernel

theorem s6_2_896 : G33.spanB (G33.checked g6_2 l6_2) 896 128 = true := by decide +kernel

theorem s6_2_1024 : G33.spanB (G33.checked g6_2 l6_2) 1024 128 = true := by decide +kernel

theorem s6_2_1152 : G33.spanB (G33.checked g6_2 l6_2) 1152 128 = true := by decide +kernel

theorem s6_2_1280 : G33.spanB (G33.checked g6_2 l6_2) 1280 128 = true := by decide +kernel

theorem s6_2_1408 : G33.spanB (G33.checked g6_2 l6_2) 1408 128 = true := by decide +kernel

theorem s6_2_1536 : G33.spanB (G33.checked g6_2 l6_2) 1536 128 = true := by decide +kernel

theorem e6_2 : ∀ j, j < 1664 → G33.checked g6_2 l6_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s6_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s6_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s6_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s6_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s6_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s6_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s6_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s6_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s6_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s6_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s6_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s6_2_1408 (by omega) (by omega)
  exact G33.readSpan s6_2_1536 (by omega) (by omega)

theorem shut6_2 : G33.Shut 11 (6, 2) :=
  G33.finish (G33.packCert g6_2 a6_2 e6_2) (by
    intro t ht
    simp [l6_2] at ht)

def g6_3 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 96276644108⟩,
  ⟨37, 31, 10, 46006609920⟩,
  ⟨61, 11, 9, 1229485310019217672⟩,
  ⟨61, 50, 9, 288618383766719267⟩,
  ⟨73, 27, 9, 7831382018530307214948⟩,
  ⟨73, 46, 9, 4727213260444483524768⟩,
  ⟨97, 22, 9, 22418490548846215025273080376⟩,
  ⟨97, 75, 9, 2482094992818802343865876802⟩,
  ⟨109, 33, 8, 406561044132988341075257007825429⟩,
  ⟨109, 76, 8, 111802857565338404018058686931137⟩,
  ⟨157, 28, 8, 137158370432113892182059965268290756688712509513⟩,
  ⟨157, 129, 8, 95046494888477193679096393956387917927874877193⟩,
  ⟨181, 19, 8, 100605586157071638185616472155404489214421919334400⟩,
  ⟨181, 162, 8, 1620190820173968168989003136534925580073680034087937⟩,
  ⟨193, 81, 8, 804946750368579222070544099566061379721744791463375799298⟩,
  ⟨193, 112, 8, 846477127991241972492447079224448819082793573590184935924⟩,
  ⟨229, 107, 7, 76904623232294359936394433412472060668071054224395060378870328514688⟩]

def l6_3 : List (Nat × Nat) := []

theorem a6_3 : (g6_3).all (G33.approved 6 3 11) = true := by decide +kernel

theorem s6_3_0 : G33.spanB (G33.checked g6_3 l6_3) 0 128 = true := by decide +kernel

theorem s6_3_128 : G33.spanB (G33.checked g6_3 l6_3) 128 128 = true := by decide +kernel

theorem s6_3_256 : G33.spanB (G33.checked g6_3 l6_3) 256 128 = true := by decide +kernel

theorem s6_3_384 : G33.spanB (G33.checked g6_3 l6_3) 384 128 = true := by decide +kernel

theorem s6_3_512 : G33.spanB (G33.checked g6_3 l6_3) 512 128 = true := by decide +kernel

theorem s6_3_640 : G33.spanB (G33.checked g6_3 l6_3) 640 128 = true := by decide +kernel

theorem s6_3_768 : G33.spanB (G33.checked g6_3 l6_3) 768 128 = true := by decide +kernel

theorem s6_3_896 : G33.spanB (G33.checked g6_3 l6_3) 896 128 = true := by decide +kernel

theorem s6_3_1024 : G33.spanB (G33.checked g6_3 l6_3) 1024 128 = true := by decide +kernel

theorem s6_3_1152 : G33.spanB (G33.checked g6_3 l6_3) 1152 128 = true := by decide +kernel

theorem s6_3_1280 : G33.spanB (G33.checked g6_3 l6_3) 1280 128 = true := by decide +kernel

theorem s6_3_1408 : G33.spanB (G33.checked g6_3 l6_3) 1408 128 = true := by decide +kernel

theorem s6_3_1536 : G33.spanB (G33.checked g6_3 l6_3) 1536 128 = true := by decide +kernel

theorem e6_3 : ∀ j, j < 1664 → G33.checked g6_3 l6_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s6_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s6_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s6_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s6_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s6_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s6_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s6_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s6_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s6_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s6_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s6_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s6_3_1408 (by omega) (by omega)
  exact G33.readSpan s6_3_1536 (by omega) (by omega)

theorem shut6_3 : G33.Shut 11 (6, 3) :=
  G33.finish (G33.packCert g6_3 a6_3 e6_3) (by
    intro t ht
    simp [l6_3] at ht)

def g6_4 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 71555327024⟩,
  ⟨37, 31, 10, 16743794376⟩,
  ⟨61, 11, 9, 951009107527985⟩,
  ⟨61, 50, 9, 955159924716972899⟩,
  ⟨73, 27, 9, 8875507814470579791106⟩,
  ⟨73, 46, 9, 2405575522276334126092⟩,
  ⟨97, 22, 9, 1245755740652270699663333040⟩,
  ⟨97, 75, 9, 107866702104070013240786084138⟩,
  ⟨109, 33, 8, 630657412181985197278546755240300⟩,
  ⟨109, 76, 8, 492571086474707018172565221574881⟩,
  ⟨157, 28, 8, 50378809963565630851629452921562456146900428145⟩,
  ⟨157, 129, 8, 60594959039757944029283750801999348676381721154⟩,
  ⟨181, 19, 8, 1934000914882118693097998265347398407798225989670277205⟩,
  ⟨181, 162, 8, 2324196827408494127623643795919244029299721612342329472⟩,
  ⟨193, 81, 8, 6289510280054445992654495963646191129692885550983907683344⟩,
  ⟨193, 112, 8, 2520578293332768275256483617771377409939372339336064282925⟩,
  ⟨229, 107, 7, 139246934473771666672151168540250592450446393649011792831213358288372⟩]

def l6_4 : List (Nat × Nat) := []

theorem a6_4 : (g6_4).all (G33.approved 6 4 11) = true := by decide +kernel

theorem s6_4_0 : G33.spanB (G33.checked g6_4 l6_4) 0 128 = true := by decide +kernel

theorem s6_4_128 : G33.spanB (G33.checked g6_4 l6_4) 128 128 = true := by decide +kernel

theorem s6_4_256 : G33.spanB (G33.checked g6_4 l6_4) 256 128 = true := by decide +kernel

theorem s6_4_384 : G33.spanB (G33.checked g6_4 l6_4) 384 128 = true := by decide +kernel

theorem s6_4_512 : G33.spanB (G33.checked g6_4 l6_4) 512 128 = true := by decide +kernel

theorem s6_4_640 : G33.spanB (G33.checked g6_4 l6_4) 640 128 = true := by decide +kernel

theorem s6_4_768 : G33.spanB (G33.checked g6_4 l6_4) 768 128 = true := by decide +kernel

theorem s6_4_896 : G33.spanB (G33.checked g6_4 l6_4) 896 128 = true := by decide +kernel

theorem s6_4_1024 : G33.spanB (G33.checked g6_4 l6_4) 1024 128 = true := by decide +kernel

theorem s6_4_1152 : G33.spanB (G33.checked g6_4 l6_4) 1152 128 = true := by decide +kernel

theorem s6_4_1280 : G33.spanB (G33.checked g6_4 l6_4) 1280 128 = true := by decide +kernel

theorem s6_4_1408 : G33.spanB (G33.checked g6_4 l6_4) 1408 128 = true := by decide +kernel

theorem s6_4_1536 : G33.spanB (G33.checked g6_4 l6_4) 1536 128 = true := by decide +kernel

theorem e6_4 : ∀ j, j < 1664 → G33.checked g6_4 l6_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s6_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s6_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s6_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s6_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s6_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s6_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s6_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s6_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s6_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s6_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s6_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s6_4_1408 (by omega) (by omega)
  exact G33.readSpan s6_4_1536 (by omega) (by omega)

theorem shut6_4 : G33.Shut 11 (6, 4) :=
  G33.finish (G33.packCert g6_4 a6_4 e6_4) (by
    intro t ht
    simp [l6_4] at ht)

def g6_5 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 104258352273⟩,
  ⟨37, 31, 10, 52078859674⟩,
  ⟨61, 11, 9, 1455791217086302987⟩,
  ⟨61, 50, 9, 950596522229808⟩,
  ⟨73, 27, 9, 8414237359592412046628⟩,
  ⟨73, 46, 9, 60571629494693054529⟩,
  ⟨97, 22, 9, 7583064110334916469439283667⟩,
  ⟨97, 75, 9, 115219480978931831999397234234⟩,
  ⟨109, 33, 8, 1592051782192587488153697042544⟩,
  ⟨109, 76, 8, 187874816465361356768785197302114⟩,
  ⟨157, 28, 8, 5780515678649011860430789085476189247039213840⟩,
  ⟨157, 129, 8, 69138146639136521150107590202821269607917376525⟩,
  ⟨181, 19, 8, 1538727328649916669656289674608527339459437117544110112⟩,
  ⟨181, 162, 8, 591555591662007534316778881664065914796494231034832124⟩,
  ⟨193, 81, 8, 208708309276123155921713909514593961223915169765197718048⟩,
  ⟨193, 112, 8, 541798284057908554117654925710669428966020250357580906599⟩,
  ⟨229, 107, 7, 674529768748190691736394670789129769730270450786156598348732593341504⟩,
  ⟨229, 122, 7, 178896017555848488836881094542684827859602276980439554901211923091664⟩,
  ⟨241, 64, 7, 745406053718900337444884468357673424840305946686111007766239405209128467⟩,
  ⟨241, 177, 7, 1804874137069963017791718422226922387612190923638431487361377105367600659⟩]

def l6_5 : List (Nat × Nat) := []

theorem a6_5 : (g6_5).all (G33.approved 6 5 11) = true := by decide +kernel

theorem s6_5_0 : G33.spanB (G33.checked g6_5 l6_5) 0 128 = true := by decide +kernel

theorem s6_5_128 : G33.spanB (G33.checked g6_5 l6_5) 128 128 = true := by decide +kernel

theorem s6_5_256 : G33.spanB (G33.checked g6_5 l6_5) 256 128 = true := by decide +kernel

theorem s6_5_384 : G33.spanB (G33.checked g6_5 l6_5) 384 128 = true := by decide +kernel

theorem s6_5_512 : G33.spanB (G33.checked g6_5 l6_5) 512 128 = true := by decide +kernel

theorem s6_5_640 : G33.spanB (G33.checked g6_5 l6_5) 640 128 = true := by decide +kernel

theorem s6_5_768 : G33.spanB (G33.checked g6_5 l6_5) 768 128 = true := by decide +kernel

theorem s6_5_896 : G33.spanB (G33.checked g6_5 l6_5) 896 128 = true := by decide +kernel

theorem s6_5_1024 : G33.spanB (G33.checked g6_5 l6_5) 1024 128 = true := by decide +kernel

theorem s6_5_1152 : G33.spanB (G33.checked g6_5 l6_5) 1152 128 = true := by decide +kernel

theorem s6_5_1280 : G33.spanB (G33.checked g6_5 l6_5) 1280 128 = true := by decide +kernel

theorem s6_5_1408 : G33.spanB (G33.checked g6_5 l6_5) 1408 128 = true := by decide +kernel

theorem s6_5_1536 : G33.spanB (G33.checked g6_5 l6_5) 1536 128 = true := by decide +kernel

theorem e6_5 : ∀ j, j < 1664 → G33.checked g6_5 l6_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s6_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s6_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s6_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s6_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s6_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s6_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s6_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s6_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s6_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s6_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s6_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s6_5_1408 (by omega) (by omega)
  exact G33.readSpan s6_5_1536 (by omega) (by omega)

theorem shut6_5 : G33.Shut 11 (6, 5) :=
  G33.finish (G33.packCert g6_5 a6_5 e6_5) (by
    intro t ht
    simp [l6_5] at ht)

def g6_6 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 29356015634⟩,
  ⟨37, 31, 10, 13043770690⟩,
  ⟨61, 11, 9, 226451025463193601⟩,
  ⟨61, 50, 9, 882714377284879939⟩,
  ⟨73, 27, 9, 8047464833799917815169⟩,
  ⟨73, 46, 9, 2068636702444840593927⟩,
  ⟨97, 22, 9, 69614881227398585202097788232⟩,
  ⟨97, 75, 9, 2561500789462583126999014944⟩,
  ⟨109, 33, 8, 332293011063157393407025756703258⟩,
  ⟨109, 76, 8, 163452713362502187848955859767878⟩,
  ⟨157, 28, 8, 115609167266492756478052353559248697174685704330⟩,
  ⟨157, 129, 8, 17171760983789924414197347742219294884913602590⟩,
  ⟨181, 19, 8, 2305060107113667266099062386305788129014613343850516608⟩,
  ⟨181, 162, 8, 44874908871917779898845184727203950565108505428996⟩,
  ⟨193, 81, 8, 221377582233239195958522558684862802766285733752278833681⟩,
  ⟨193, 112, 8, 1594571924638045708417998247802623241389784435123497815265⟩,
  ⟨229, 107, 7, 299641662466776410616359322314977555638045403846844178370317467523200⟩,
  ⟨229, 122, 7, 690858660898264648160853244457279491938466585666376315906291115529472⟩,
  ⟨241, 64, 7, 446945437716544720001264038415454195059342202427617032388628485468881050⟩,
  ⟨241, 177, 7, 256026002659568225511688908750425170291220798916148483224957168021989728⟩]

def l6_6 : List (Nat × Nat) := []

theorem a6_6 : (g6_6).all (G33.approved 6 6 11) = true := by decide +kernel

theorem s6_6_0 : G33.spanB (G33.checked g6_6 l6_6) 0 128 = true := by decide +kernel

theorem s6_6_128 : G33.spanB (G33.checked g6_6 l6_6) 128 128 = true := by decide +kernel

theorem s6_6_256 : G33.spanB (G33.checked g6_6 l6_6) 256 128 = true := by decide +kernel

theorem s6_6_384 : G33.spanB (G33.checked g6_6 l6_6) 384 128 = true := by decide +kernel

theorem s6_6_512 : G33.spanB (G33.checked g6_6 l6_6) 512 128 = true := by decide +kernel

theorem s6_6_640 : G33.spanB (G33.checked g6_6 l6_6) 640 128 = true := by decide +kernel

theorem s6_6_768 : G33.spanB (G33.checked g6_6 l6_6) 768 128 = true := by decide +kernel

theorem s6_6_896 : G33.spanB (G33.checked g6_6 l6_6) 896 128 = true := by decide +kernel

theorem s6_6_1024 : G33.spanB (G33.checked g6_6 l6_6) 1024 128 = true := by decide +kernel

theorem s6_6_1152 : G33.spanB (G33.checked g6_6 l6_6) 1152 128 = true := by decide +kernel

theorem s6_6_1280 : G33.spanB (G33.checked g6_6 l6_6) 1280 128 = true := by decide +kernel

theorem s6_6_1408 : G33.spanB (G33.checked g6_6 l6_6) 1408 128 = true := by decide +kernel

theorem s6_6_1536 : G33.spanB (G33.checked g6_6 l6_6) 1536 128 = true := by decide +kernel

theorem e6_6 : ∀ j, j < 1664 → G33.checked g6_6 l6_6 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s6_6_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s6_6_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s6_6_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s6_6_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s6_6_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s6_6_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s6_6_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s6_6_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s6_6_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s6_6_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s6_6_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s6_6_1408 (by omega) (by omega)
  exact G33.readSpan s6_6_1536 (by omega) (by omega)

theorem shut6_6 : G33.Shut 11 (6, 6) :=
  G33.finish (G33.packCert g6_6 a6_6 e6_6) (by
    intro t ht
    simp [l6_6] at ht)

def g7_0 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 13043770690⟩,
  ⟨37, 31, 10, 13043770690⟩,
  ⟨61, 11, 9, 38299706551699844⟩,
  ⟨61, 50, 9, 38299706551699844⟩,
  ⟨73, 27, 9, 1372442859284095565859⟩,
  ⟨73, 46, 9, 1372442859284095565859⟩,
  ⟨97, 22, 9, 114356197494416779239247005882⟩,
  ⟨97, 75, 9, 114356197494416779239247005882⟩,
  ⟨109, 33, 8, 21234563475427803035440133499762⟩,
  ⟨109, 76, 8, 21234563475427803035440133499762⟩,
  ⟨157, 28, 8, 11685957994303785874230848384937286891078356001⟩,
  ⟨157, 129, 8, 11685957994303785874230848384937286891078356001⟩,
  ⟨181, 19, 8, 1894866154930446922773647398620324873350816677954724143⟩,
  ⟨181, 162, 8, 1894866154930446922773647398620324873350816677954724143⟩,
  ⟨193, 81, 8, 4867304916300217775996877432342718656806087771386265630404⟩,
  ⟨193, 112, 8, 4867304916300217775996877432342718656806087771386265630404⟩,
  ⟨229, 107, 7, 278985503646529880821750344573190981785073712230586623067518209634346⟩,
  ⟨229, 122, 7, 278985503646529880821750344573190981785073712230586623067518209634346⟩]

def l7_0 : List (Nat × Nat) := []

theorem a7_0 : (g7_0).all (G33.approved 7 0 11) = true := by decide +kernel

theorem s7_0_0 : G33.spanB (G33.checked g7_0 l7_0) 0 128 = true := by decide +kernel

theorem s7_0_128 : G33.spanB (G33.checked g7_0 l7_0) 128 128 = true := by decide +kernel

theorem s7_0_256 : G33.spanB (G33.checked g7_0 l7_0) 256 128 = true := by decide +kernel

theorem s7_0_384 : G33.spanB (G33.checked g7_0 l7_0) 384 128 = true := by decide +kernel

theorem s7_0_512 : G33.spanB (G33.checked g7_0 l7_0) 512 128 = true := by decide +kernel

theorem s7_0_640 : G33.spanB (G33.checked g7_0 l7_0) 640 128 = true := by decide +kernel

theorem s7_0_768 : G33.spanB (G33.checked g7_0 l7_0) 768 128 = true := by decide +kernel

theorem s7_0_896 : G33.spanB (G33.checked g7_0 l7_0) 896 128 = true := by decide +kernel

theorem s7_0_1024 : G33.spanB (G33.checked g7_0 l7_0) 1024 128 = true := by decide +kernel

theorem s7_0_1152 : G33.spanB (G33.checked g7_0 l7_0) 1152 128 = true := by decide +kernel

theorem s7_0_1280 : G33.spanB (G33.checked g7_0 l7_0) 1280 128 = true := by decide +kernel

theorem s7_0_1408 : G33.spanB (G33.checked g7_0 l7_0) 1408 128 = true := by decide +kernel

theorem s7_0_1536 : G33.spanB (G33.checked g7_0 l7_0) 1536 128 = true := by decide +kernel

theorem e7_0 : ∀ j, j < 1664 → G33.checked g7_0 l7_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s7_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s7_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s7_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s7_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s7_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s7_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s7_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s7_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s7_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s7_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s7_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s7_0_1408 (by omega) (by omega)
  exact G33.readSpan s7_0_1536 (by omega) (by omega)

theorem shut7_0 : G33.Shut 11 (7, 0) :=
  G33.finish (G33.packCert g7_0 a7_0 e7_0) (by
    intro t ht
    simp [l7_0] at ht)

def g7_1 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 52078859674⟩,
  ⟨37, 31, 10, 9848526983⟩,
  ⟨61, 11, 9, 1662539082713792282⟩,
  ⟨61, 50, 9, 703134456154546388⟩,
  ⟨73, 27, 9, 667438373662504325570⟩,
  ⟨73, 46, 9, 907479021627943821580⟩,
  ⟨97, 22, 9, 5539471731418081267142199360⟩,
  ⟨97, 75, 9, 104639783245430526952011351274⟩,
  ⟨109, 33, 8, 46220039428172553364249499969042⟩,
  ⟨109, 76, 8, 498361488248156074004048370613252⟩,
  ⟨157, 28, 8, 34361209341847682697703571090245265348172481838⟩,
  ⟨157, 129, 8, 113657264293258176742296143962929966058993844240⟩,
  ⟨181, 19, 8, 1608079451710666112026880558041226705692837672785218311⟩,
  ⟨181, 162, 8, 851649317164035586777671328980552788710755550396713314⟩,
  ⟨193, 81, 8, 3336046388590345915398137971758386185881250336862378734609⟩,
  ⟨193, 112, 8, 7813238521456217994402900524608272584040907996893599505633⟩,
  ⟨229, 107, 7, 36389332265642869509554838214429481216018123856771367215563292419333⟩]

def l7_1 : List (Nat × Nat) := []

theorem a7_1 : (g7_1).all (G33.approved 7 1 11) = true := by decide +kernel

theorem s7_1_0 : G33.spanB (G33.checked g7_1 l7_1) 0 128 = true := by decide +kernel

theorem s7_1_128 : G33.spanB (G33.checked g7_1 l7_1) 128 128 = true := by decide +kernel

theorem s7_1_256 : G33.spanB (G33.checked g7_1 l7_1) 256 128 = true := by decide +kernel

theorem s7_1_384 : G33.spanB (G33.checked g7_1 l7_1) 384 128 = true := by decide +kernel

theorem s7_1_512 : G33.spanB (G33.checked g7_1 l7_1) 512 128 = true := by decide +kernel

theorem s7_1_640 : G33.spanB (G33.checked g7_1 l7_1) 640 128 = true := by decide +kernel

theorem s7_1_768 : G33.spanB (G33.checked g7_1 l7_1) 768 128 = true := by decide +kernel

theorem s7_1_896 : G33.spanB (G33.checked g7_1 l7_1) 896 128 = true := by decide +kernel

theorem s7_1_1024 : G33.spanB (G33.checked g7_1 l7_1) 1024 128 = true := by decide +kernel

theorem s7_1_1152 : G33.spanB (G33.checked g7_1 l7_1) 1152 128 = true := by decide +kernel

theorem s7_1_1280 : G33.spanB (G33.checked g7_1 l7_1) 1280 128 = true := by decide +kernel

theorem s7_1_1408 : G33.spanB (G33.checked g7_1 l7_1) 1408 128 = true := by decide +kernel

theorem s7_1_1536 : G33.spanB (G33.checked g7_1 l7_1) 1536 128 = true := by decide +kernel

theorem e7_1 : ∀ j, j < 1664 → G33.checked g7_1 l7_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s7_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s7_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s7_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s7_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s7_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s7_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s7_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s7_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s7_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s7_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s7_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s7_1_1408 (by omega) (by omega)
  exact G33.readSpan s7_1_1536 (by omega) (by omega)

theorem shut7_1 : G33.Shut 11 (7, 1) :=
  G33.finish (G33.packCert g7_1 a7_1 e7_1) (by
    intro t ht
    simp [l7_1] at ht)

def g7_2 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 16743794376⟩,
  ⟨37, 31, 10, 77319957208⟩,
  ⟨61, 11, 9, 1935033886583836892⟩,
  ⟨61, 50, 9, 1764877223814909272⟩,
  ⟨73, 27, 9, 4178775910927485927952⟩,
  ⟨73, 46, 9, 7683623140011668966528⟩,
  ⟨97, 22, 9, 133853029458955238932417910925⟩,
  ⟨97, 75, 9, 82324330750202977733311627328⟩,
  ⟨109, 33, 8, 387026203330745492358455927798⟩,
  ⟨109, 76, 8, 357485093366153538551667189002404⟩,
  ⟨157, 28, 8, 1439584970372340697326680165250308280678257546⟩,
  ⟨157, 129, 8, 24101838073648755631836070427167038994877939271⟩,
  ⟨181, 19, 8, 2183887601488727041071820033794612577819443071008516536⟩,
  ⟨181, 162, 8, 223041226405414997767700491542988542748794115550408719⟩,
  ⟨193, 81, 8, 9503005234841652925206396039005429293475045920480661450825⟩,
  ⟨193, 112, 8, 3237021565730437736294411654008868824397020590106368291210⟩,
  ⟨229, 107, 7, 269616541851320114908734438940016737189024769043825502303693878915853⟩,
  ⟨229, 122, 7, 365701587617325629158231372284886802531871389952559434746914303684695⟩]

def l7_2 : List (Nat × Nat) := []

theorem a7_2 : (g7_2).all (G33.approved 7 2 11) = true := by decide +kernel

theorem s7_2_0 : G33.spanB (G33.checked g7_2 l7_2) 0 128 = true := by decide +kernel

theorem s7_2_128 : G33.spanB (G33.checked g7_2 l7_2) 128 128 = true := by decide +kernel

theorem s7_2_256 : G33.spanB (G33.checked g7_2 l7_2) 256 128 = true := by decide +kernel

theorem s7_2_384 : G33.spanB (G33.checked g7_2 l7_2) 384 128 = true := by decide +kernel

theorem s7_2_512 : G33.spanB (G33.checked g7_2 l7_2) 512 128 = true := by decide +kernel

theorem s7_2_640 : G33.spanB (G33.checked g7_2 l7_2) 640 128 = true := by decide +kernel

theorem s7_2_768 : G33.spanB (G33.checked g7_2 l7_2) 768 128 = true := by decide +kernel

theorem s7_2_896 : G33.spanB (G33.checked g7_2 l7_2) 896 128 = true := by decide +kernel

theorem s7_2_1024 : G33.spanB (G33.checked g7_2 l7_2) 1024 128 = true := by decide +kernel

theorem s7_2_1152 : G33.spanB (G33.checked g7_2 l7_2) 1152 128 = true := by decide +kernel

theorem s7_2_1280 : G33.spanB (G33.checked g7_2 l7_2) 1280 128 = true := by decide +kernel

theorem s7_2_1408 : G33.spanB (G33.checked g7_2 l7_2) 1408 128 = true := by decide +kernel

theorem s7_2_1536 : G33.spanB (G33.checked g7_2 l7_2) 1536 128 = true := by decide +kernel

theorem e7_2 : ∀ j, j < 1664 → G33.checked g7_2 l7_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s7_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s7_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s7_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s7_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s7_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s7_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s7_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s7_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s7_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s7_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s7_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s7_2_1408 (by omega) (by omega)
  exact G33.readSpan s7_2_1536 (by omega) (by omega)

theorem shut7_2 : G33.Shut 11 (7, 2) :=
  G33.finish (G33.packCert g7_2 a7_2 e7_2) (by
    intro t ht
    simp [l7_2] at ht)

def g7_3 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 46006609920⟩,
  ⟨37, 31, 10, 90415661193⟩,
  ⟨61, 11, 9, 921013671251281606⟩,
  ⟨61, 50, 9, 2186671777297472330⟩,
  ⟨73, 27, 9, 1435640605801000896612⟩,
  ⟨73, 46, 9, 5368146953049295984401⟩,
  ⟨97, 22, 9, 74079555823254701506482709184⟩,
  ⟨97, 75, 9, 40869362154748009321844787276⟩,
  ⟨109, 33, 8, 7731163579137463670203572158854⟩,
  ⟨109, 76, 8, 35835295885945669938381756179591⟩,
  ⟨157, 28, 8, 2857656105944822636613012456492066598721195426⟩,
  ⟨157, 129, 8, 145592253497575138398861965976457089051588577380⟩,
  ⟨181, 19, 8, 982690876399121033385451629438339533814740245161517579⟩,
  ⟨181, 162, 8, 1569163646467588354322701462828113542158809339175436896⟩,
  ⟨193, 81, 8, 8804546169922016683987454925988457904446071700232991844400⟩,
  ⟨193, 112, 8, 874013916070497299686127097317494339694391712641632747543⟩,
  ⟨229, 107, 7, 472787770697231100331606079048634935648986251264411550421969673389696⟩,
  ⟨229, 122, 7, 695087519474218929574257656525004755293214947201027745232517856543634⟩]

def l7_3 : List (Nat × Nat) := []

theorem a7_3 : (g7_3).all (G33.approved 7 3 11) = true := by decide +kernel

theorem s7_3_0 : G33.spanB (G33.checked g7_3 l7_3) 0 128 = true := by decide +kernel

theorem s7_3_128 : G33.spanB (G33.checked g7_3 l7_3) 128 128 = true := by decide +kernel

theorem s7_3_256 : G33.spanB (G33.checked g7_3 l7_3) 256 128 = true := by decide +kernel

theorem s7_3_384 : G33.spanB (G33.checked g7_3 l7_3) 384 128 = true := by decide +kernel

theorem s7_3_512 : G33.spanB (G33.checked g7_3 l7_3) 512 128 = true := by decide +kernel

theorem s7_3_640 : G33.spanB (G33.checked g7_3 l7_3) 640 128 = true := by decide +kernel

theorem s7_3_768 : G33.spanB (G33.checked g7_3 l7_3) 768 128 = true := by decide +kernel

theorem s7_3_896 : G33.spanB (G33.checked g7_3 l7_3) 896 128 = true := by decide +kernel

theorem s7_3_1024 : G33.spanB (G33.checked g7_3 l7_3) 1024 128 = true := by decide +kernel

theorem s7_3_1152 : G33.spanB (G33.checked g7_3 l7_3) 1152 128 = true := by decide +kernel

theorem s7_3_1280 : G33.spanB (G33.checked g7_3 l7_3) 1280 128 = true := by decide +kernel

theorem s7_3_1408 : G33.spanB (G33.checked g7_3 l7_3) 1408 128 = true := by decide +kernel

theorem s7_3_1536 : G33.spanB (G33.checked g7_3 l7_3) 1536 128 = true := by decide +kernel

theorem e7_3 : ∀ j, j < 1664 → G33.checked g7_3 l7_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s7_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s7_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s7_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s7_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s7_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s7_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s7_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s7_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s7_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s7_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s7_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s7_3_1408 (by omega) (by omega)
  exact G33.readSpan s7_3_1536 (by omega) (by omega)

theorem shut7_3 : G33.Shut 11 (7, 3) :=
  G33.finish (G33.packCert g7_3 a7_3 e7_3) (by
    intro t ht
    simp [l7_3] at ht)

end QEG

import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 24+22i, 24+23i, 24+24i, 25+0i, 25+1i, 25+2i, 25+3i, 25+4i, 25+5i, 25+6i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g24_22 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 6189514833⟩,
  ⟨37, 31, 10, 109003164194⟩,
  ⟨61, 11, 9, 298751078958105122⟩,
  ⟨61, 50, 9, 1492383756749522590⟩,
  ⟨73, 27, 9, 667438373662504325570⟩,
  ⟨73, 46, 9, 7831382018530307214948⟩,
  ⟨97, 22, 9, 31014698012442837261041685666⟩,
  ⟨97, 75, 9, 35049380573128481008218290248⟩,
  ⟨109, 33, 8, 451284697686327999375553054408742⟩,
  ⟨109, 76, 8, 182690666163166435055457536868676⟩,
  ⟨157, 28, 8, 6781169354137801424045944001585147013586580782⟩,
  ⟨157, 129, 8, 1438421915385816786854579323326114206690306116⟩,
  ⟨181, 19, 8, 98132911268077969671666835421135156374143831973118466⟩,
  ⟨181, 162, 8, 629942441599400733289910077188632575567708579203987224⟩,
  ⟨193, 81, 8, 12166413537113645790306663030150432681721630748055660208725⟩,
  ⟨193, 112, 8, 5824336104806011077167694830659638461667687970996304765442⟩,
  ⟨229, 107, 7, 260963889465579845390558034144386674683342387180033081682812996424193⟩,
  ⟨229, 122, 7, 30645916262432277760140405011051065437828522045525661042204758787082⟩]

def l24_22 : List (Nat × Nat) := []

theorem a24_22 : (g24_22).all (G33.approved 24 22 11) = true := by decide +kernel

theorem s24_22_0 : G33.spanB (G33.checked g24_22 l24_22) 0 128 = true := by decide +kernel

theorem s24_22_128 : G33.spanB (G33.checked g24_22 l24_22) 128 128 = true := by decide +kernel

theorem s24_22_256 : G33.spanB (G33.checked g24_22 l24_22) 256 128 = true := by decide +kernel

theorem s24_22_384 : G33.spanB (G33.checked g24_22 l24_22) 384 128 = true := by decide +kernel

theorem s24_22_512 : G33.spanB (G33.checked g24_22 l24_22) 512 128 = true := by decide +kernel

theorem s24_22_640 : G33.spanB (G33.checked g24_22 l24_22) 640 128 = true := by decide +kernel

theorem s24_22_768 : G33.spanB (G33.checked g24_22 l24_22) 768 128 = true := by decide +kernel

theorem s24_22_896 : G33.spanB (G33.checked g24_22 l24_22) 896 128 = true := by decide +kernel

theorem s24_22_1024 : G33.spanB (G33.checked g24_22 l24_22) 1024 128 = true := by decide +kernel

theorem s24_22_1152 : G33.spanB (G33.checked g24_22 l24_22) 1152 128 = true := by decide +kernel

theorem s24_22_1280 : G33.spanB (G33.checked g24_22 l24_22) 1280 128 = true := by decide +kernel

theorem s24_22_1408 : G33.spanB (G33.checked g24_22 l24_22) 1408 128 = true := by decide +kernel

theorem s24_22_1536 : G33.spanB (G33.checked g24_22 l24_22) 1536 128 = true := by decide +kernel

theorem e24_22 : ∀ j, j < 1664 → G33.checked g24_22 l24_22 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s24_22_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s24_22_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s24_22_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s24_22_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s24_22_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s24_22_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s24_22_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s24_22_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s24_22_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s24_22_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s24_22_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s24_22_1408 (by omega) (by omega)
  exact G33.readSpan s24_22_1536 (by omega) (by omega)

theorem shut24_22 : G33.Shut 11 (24, 22) :=
  G33.finish (G33.packCert g24_22 a24_22 e24_22) (by
    intro t ht
    simp [l24_22] at ht)

def g24_23 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 19891106433⟩,
  ⟨37, 31, 10, 73358778790⟩,
  ⟨61, 11, 9, 883277358914093651⟩,
  ⟨61, 50, 9, 480923568349519750⟩,
  ⟨73, 27, 9, 4178775910927485927952⟩,
  ⟨73, 46, 9, 2960003311336788919024⟩,
  ⟨97, 22, 9, 124807103836035010787583079379⟩,
  ⟨97, 75, 9, 16596799681247298847411634304⟩,
  ⟨109, 33, 8, 96351141808699941631406766622232⟩,
  ⟨109, 76, 8, 163247189732901579739091899412482⟩,
  ⟨157, 28, 8, 53174822995961765272507214806307966231324477858⟩,
  ⟨157, 129, 8, 21199671787134511890660792121362349910261309507⟩,
  ⟨181, 19, 8, 1006460603080448808958751861107683001144582321903575819⟩,
  ⟨181, 162, 8, 1620190820173968168989003136534925580073680034087937⟩,
  ⟨193, 81, 8, 874013916070497299686127097317494339694391712641632747543⟩,
  ⟨193, 112, 8, 9918517766707490373537322002890497546825268702267565959188⟩,
  ⟨229, 107, 7, 552762664778441350433006199874741471605688427214146415921940610032929⟩,
  ⟨229, 122, 7, 669054755135336140735517955774995261928036981561231501626870528885032⟩]

def l24_23 : List (Nat × Nat) := []

theorem a24_23 : (g24_23).all (G33.approved 24 23 11) = true := by decide +kernel

theorem s24_23_0 : G33.spanB (G33.checked g24_23 l24_23) 0 128 = true := by decide +kernel

theorem s24_23_128 : G33.spanB (G33.checked g24_23 l24_23) 128 128 = true := by decide +kernel

theorem s24_23_256 : G33.spanB (G33.checked g24_23 l24_23) 256 128 = true := by decide +kernel

theorem s24_23_384 : G33.spanB (G33.checked g24_23 l24_23) 384 128 = true := by decide +kernel

theorem s24_23_512 : G33.spanB (G33.checked g24_23 l24_23) 512 128 = true := by decide +kernel

theorem s24_23_640 : G33.spanB (G33.checked g24_23 l24_23) 640 128 = true := by decide +kernel

theorem s24_23_768 : G33.spanB (G33.checked g24_23 l24_23) 768 128 = true := by decide +kernel

theorem s24_23_896 : G33.spanB (G33.checked g24_23 l24_23) 896 128 = true := by decide +kernel

theorem s24_23_1024 : G33.spanB (G33.checked g24_23 l24_23) 1024 128 = true := by decide +kernel

theorem s24_23_1152 : G33.spanB (G33.checked g24_23 l24_23) 1152 128 = true := by decide +kernel

theorem s24_23_1280 : G33.spanB (G33.checked g24_23 l24_23) 1280 128 = true := by decide +kernel

theorem s24_23_1408 : G33.spanB (G33.checked g24_23 l24_23) 1408 128 = true := by decide +kernel

theorem s24_23_1536 : G33.spanB (G33.checked g24_23 l24_23) 1536 128 = true := by decide +kernel

theorem e24_23 : ∀ j, j < 1664 → G33.checked g24_23 l24_23 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s24_23_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s24_23_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s24_23_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s24_23_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s24_23_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s24_23_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s24_23_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s24_23_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s24_23_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s24_23_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s24_23_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s24_23_1408 (by omega) (by omega)
  exact G33.readSpan s24_23_1536 (by omega) (by omega)

theorem shut24_23 : G33.Shut 11 (24, 23) :=
  G33.finish (G33.packCert g24_23 a24_23 e24_23) (by
    intro t ht
    simp [l24_23] at ht)

def g24_24 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 123621212740⟩,
  ⟨37, 31, 10, 92646592514⟩,
  ⟨61, 11, 9, 669198516234592352⟩,
  ⟨61, 50, 9, 775161744931950820⟩,
  ⟨73, 27, 9, 1435640605801000896612⟩,
  ⟨73, 46, 9, 355268182360602264800⟩,
  ⟨97, 22, 9, 82703222778294630267965083657⟩,
  ⟨97, 75, 9, 93477966942722785361774511201⟩,
  ⟨109, 33, 8, 355160432422227890847272169507146⟩,
  ⟨109, 76, 8, 165609965215303046218118834755920⟩,
  ⟨157, 28, 8, 50048737388294817614183442593198515292271065878⟩,
  ⟨157, 129, 8, 60571786287861061140077015304447702812923560256⟩,
  ⟨181, 19, 8, 4499086151711960991283161666622328419803562803200⟩,
  ⟨181, 162, 8, 2324196827408494127623643795919244029299721612342329472⟩,
  ⟨193, 81, 8, 3237021565730437736294411654008868824397020590106368291210⟩,
  ⟨193, 112, 8, 1186258179889685127686766156884392274014403352828055671428⟩,
  ⟨229, 107, 7, 404512155439429411519766813441095181241479194618359761987218251467080⟩,
  ⟨229, 122, 7, 21122172177367031617604625446546316387023477729789432510505182945800⟩,
  ⟨241, 64, 7, 566731178063835063588122499354326741334989270271304154308068451837273888⟩,
  ⟨241, 177, 7, 376861752012137261020985811432051686916606317748869951297336434994842416⟩,
  ⟨277, 60, 7, 111962182282456868549955720857942288640118747649123539081135038765206522226080258056⟩]

def l24_24 : List (Nat × Nat) := []

theorem a24_24 : (g24_24).all (G33.approved 24 24 11) = true := by decide +kernel

theorem s24_24_0 : G33.spanB (G33.checked g24_24 l24_24) 0 128 = true := by decide +kernel

theorem s24_24_128 : G33.spanB (G33.checked g24_24 l24_24) 128 128 = true := by decide +kernel

theorem s24_24_256 : G33.spanB (G33.checked g24_24 l24_24) 256 128 = true := by decide +kernel

theorem s24_24_384 : G33.spanB (G33.checked g24_24 l24_24) 384 128 = true := by decide +kernel

theorem s24_24_512 : G33.spanB (G33.checked g24_24 l24_24) 512 128 = true := by decide +kernel

theorem s24_24_640 : G33.spanB (G33.checked g24_24 l24_24) 640 128 = true := by decide +kernel

theorem s24_24_768 : G33.spanB (G33.checked g24_24 l24_24) 768 128 = true := by decide +kernel

theorem s24_24_896 : G33.spanB (G33.checked g24_24 l24_24) 896 128 = true := by decide +kernel

theorem s24_24_1024 : G33.spanB (G33.checked g24_24 l24_24) 1024 128 = true := by decide +kernel

theorem s24_24_1152 : G33.spanB (G33.checked g24_24 l24_24) 1152 128 = true := by decide +kernel

theorem s24_24_1280 : G33.spanB (G33.checked g24_24 l24_24) 1280 128 = true := by decide +kernel

theorem s24_24_1408 : G33.spanB (G33.checked g24_24 l24_24) 1408 128 = true := by decide +kernel

theorem s24_24_1536 : G33.spanB (G33.checked g24_24 l24_24) 1536 128 = true := by decide +kernel

theorem e24_24 : ∀ j, j < 1664 → G33.checked g24_24 l24_24 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s24_24_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s24_24_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s24_24_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s24_24_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s24_24_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s24_24_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s24_24_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s24_24_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s24_24_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s24_24_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s24_24_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s24_24_1408 (by omega) (by omega)
  exact G33.readSpan s24_24_1536 (by omega) (by omega)

theorem shut24_24 : G33.Shut 11 (24, 24) :=
  G33.finish (G33.packCert g24_24 a24_24 e24_24) (by
    intro t ht
    simp [l24_24] at ht)

def g25_0 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 46006609920⟩,
  ⟨37, 31, 10, 46006609920⟩,
  ⟨61, 11, 9, 156662828856512512⟩,
  ⟨61, 50, 9, 156662828856512512⟩,
  ⟨73, 27, 9, 38066720688013438224⟩,
  ⟨73, 46, 9, 38066720688013438224⟩,
  ⟨97, 22, 9, 35049380573128481008218290248⟩,
  ⟨97, 75, 9, 35049380573128481008218290248⟩,
  ⟨109, 33, 8, 387911963258610264923788470651458⟩,
  ⟨109, 76, 8, 387911963258610264923788470651458⟩,
  ⟨157, 28, 8, 127565984992402549878171801575978043229512370436⟩,
  ⟨157, 129, 8, 127565984992402549878171801575978043229512370436⟩,
  ⟨181, 19, 8, 1294394507526691082372975998181775337795730309643044631⟩,
  ⟨181, 162, 8, 1294394507526691082372975998181775337795730309643044631⟩,
  ⟨193, 81, 8, 208708309276123155921713909514593961223915169765197718048⟩,
  ⟨193, 112, 8, 208708309276123155921713909514593961223915169765197718048⟩,
  ⟨229, 107, 7, 109722965197672814494876105248131978612574393268530581895848994686144⟩]

def l25_0 : List (Nat × Nat) := []

theorem a25_0 : (g25_0).all (G33.approved 25 0 11) = true := by decide +kernel

theorem s25_0_0 : G33.spanB (G33.checked g25_0 l25_0) 0 128 = true := by decide +kernel

theorem s25_0_128 : G33.spanB (G33.checked g25_0 l25_0) 128 128 = true := by decide +kernel

theorem s25_0_256 : G33.spanB (G33.checked g25_0 l25_0) 256 128 = true := by decide +kernel

theorem s25_0_384 : G33.spanB (G33.checked g25_0 l25_0) 384 128 = true := by decide +kernel

theorem s25_0_512 : G33.spanB (G33.checked g25_0 l25_0) 512 128 = true := by decide +kernel

theorem s25_0_640 : G33.spanB (G33.checked g25_0 l25_0) 640 128 = true := by decide +kernel

theorem s25_0_768 : G33.spanB (G33.checked g25_0 l25_0) 768 128 = true := by decide +kernel

theorem s25_0_896 : G33.spanB (G33.checked g25_0 l25_0) 896 128 = true := by decide +kernel

theorem s25_0_1024 : G33.spanB (G33.checked g25_0 l25_0) 1024 128 = true := by decide +kernel

theorem s25_0_1152 : G33.spanB (G33.checked g25_0 l25_0) 1152 128 = true := by decide +kernel

theorem s25_0_1280 : G33.spanB (G33.checked g25_0 l25_0) 1280 128 = true := by decide +kernel

theorem s25_0_1408 : G33.spanB (G33.checked g25_0 l25_0) 1408 128 = true := by decide +kernel

theorem s25_0_1536 : G33.spanB (G33.checked g25_0 l25_0) 1536 128 = true := by decide +kernel

theorem e25_0 : ∀ j, j < 1664 → G33.checked g25_0 l25_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s25_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s25_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s25_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s25_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s25_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s25_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s25_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s25_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s25_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s25_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s25_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s25_0_1408 (by omega) (by omega)
  exact G33.readSpan s25_0_1536 (by omega) (by omega)

theorem shut25_0 : G33.Shut 11 (25, 0) :=
  G33.finish (G33.packCert g25_0 a25_0 e25_0) (by
    intro t ht
    simp [l25_0] at ht)

def g25_1 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 64961474661⟩,
  ⟨37, 31, 10, 16743794376⟩,
  ⟨61, 11, 9, 563468302961936⟩,
  ⟨61, 50, 9, 75278037629529392⟩,
  ⟨73, 27, 9, 5710465953238689752233⟩,
  ⟨73, 46, 9, 4727213260444483524768⟩,
  ⟨97, 22, 9, 79315319644837829467618476325⟩,
  ⟨97, 75, 9, 16596799681247298847411634304⟩,
  ⟨109, 33, 8, 40565666727246365061482986508436⟩,
  ⟨109, 76, 8, 155099816367266060234367385600265⟩,
  ⟨157, 28, 8, 11426388526916884067964526383619942423681329508⟩,
  ⟨157, 129, 8, 2991492519301274278415580819357284378662822080⟩,
  ⟨181, 19, 8, 247933682855075169183889267918197221838970172706763564⟩,
  ⟨181, 162, 8, 2881551553454205597513931913110331792572468116584430745⟩,
  ⟨193, 81, 8, 221377582233239195958522558684862802766285733752278833681⟩,
  ⟨193, 112, 8, 6289510280054445992654495963646191129692885550983907683344⟩,
  ⟨229, 107, 7, 364518812626834538351031746011238274395608388799004516038860085817536⟩,
  ⟨229, 122, 7, 138232360730410665609683956874844445528923764024675779217200529547974⟩,
  ⟨241, 64, 7, 1800439446432434518089436839574218752671402921204013927025766062290409672⟩,
  ⟨241, 177, 7, 1042179284687387061814087229550729789986498325067948152182467502610221120⟩]

def l25_1 : List (Nat × Nat) := []

theorem a25_1 : (g25_1).all (G33.approved 25 1 11) = true := by decide +kernel

theorem s25_1_0 : G33.spanB (G33.checked g25_1 l25_1) 0 128 = true := by decide +kernel

theorem s25_1_128 : G33.spanB (G33.checked g25_1 l25_1) 128 128 = true := by decide +kernel

theorem s25_1_256 : G33.spanB (G33.checked g25_1 l25_1) 256 128 = true := by decide +kernel

theorem s25_1_384 : G33.spanB (G33.checked g25_1 l25_1) 384 128 = true := by decide +kernel

theorem s25_1_512 : G33.spanB (G33.checked g25_1 l25_1) 512 128 = true := by decide +kernel

theorem s25_1_640 : G33.spanB (G33.checked g25_1 l25_1) 640 128 = true := by decide +kernel

theorem s25_1_768 : G33.spanB (G33.checked g25_1 l25_1) 768 128 = true := by decide +kernel

theorem s25_1_896 : G33.spanB (G33.checked g25_1 l25_1) 896 128 = true := by decide +kernel

theorem s25_1_1024 : G33.spanB (G33.checked g25_1 l25_1) 1024 128 = true := by decide +kernel

theorem s25_1_1152 : G33.spanB (G33.checked g25_1 l25_1) 1152 128 = true := by decide +kernel

theorem s25_1_1280 : G33.spanB (G33.checked g25_1 l25_1) 1280 128 = true := by decide +kernel

theorem s25_1_1408 : G33.spanB (G33.checked g25_1 l25_1) 1408 128 = true := by decide +kernel

theorem s25_1_1536 : G33.spanB (G33.checked g25_1 l25_1) 1536 128 = true := by decide +kernel

theorem e25_1 : ∀ j, j < 1664 → G33.checked g25_1 l25_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s25_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s25_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s25_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s25_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s25_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s25_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s25_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s25_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s25_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s25_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s25_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s25_1_1408 (by omega) (by omega)
  exact G33.readSpan s25_1_1536 (by omega) (by omega)

theorem shut25_1 : G33.Shut 11 (25, 1) :=
  G33.finish (G33.packCert g25_1 a25_1 e25_1) (by
    intro t ht
    simp [l25_1] at ht)

def g25_2 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 71613566275⟩,
  ⟨37, 31, 10, 52078859674⟩,
  ⟨61, 11, 9, 229108037791757344⟩,
  ⟨61, 50, 9, 2657387869636897⟩,
  ⟨73, 27, 9, 8860788656999711883298⟩,
  ⟨73, 46, 9, 2405575522276334126092⟩,
  ⟨97, 22, 9, 120985367535822317944806848523⟩,
  ⟨97, 75, 9, 93477966942722785361774511201⟩,
  ⟨109, 33, 8, 164993530962488505303767445948224⟩,
  ⟨109, 76, 8, 81290585001997024088047758150985⟩,
  ⟨157, 28, 8, 87129015453934372932865577479251519151399060228⟩,
  ⟨157, 129, 8, 94222265252988750906292634897054978858224243304⟩,
  ⟨181, 19, 8, 100605586157071638185616472155404489214421919334400⟩,
  ⟨181, 162, 8, 414319820551454278409494391636969083190307394575733300⟩,
  ⟨193, 81, 8, 6510299407303118122357612304660779763599682284988173392976⟩,
  ⟨193, 112, 8, 804946750368579222070544099566061379721744791463375799298⟩,
  ⟨229, 107, 7, 107950189744312060662343189882741716384204682412106410781850646168402⟩]

def l25_2 : List (Nat × Nat) := []

theorem a25_2 : (g25_2).all (G33.approved 25 2 11) = true := by decide +kernel

theorem s25_2_0 : G33.spanB (G33.checked g25_2 l25_2) 0 128 = true := by decide +kernel

theorem s25_2_128 : G33.spanB (G33.checked g25_2 l25_2) 128 128 = true := by decide +kernel

theorem s25_2_256 : G33.spanB (G33.checked g25_2 l25_2) 256 128 = true := by decide +kernel

theorem s25_2_384 : G33.spanB (G33.checked g25_2 l25_2) 384 128 = true := by decide +kernel

theorem s25_2_512 : G33.spanB (G33.checked g25_2 l25_2) 512 128 = true := by decide +kernel

theorem s25_2_640 : G33.spanB (G33.checked g25_2 l25_2) 640 128 = true := by decide +kernel

theorem s25_2_768 : G33.spanB (G33.checked g25_2 l25_2) 768 128 = true := by decide +kernel

theorem s25_2_896 : G33.spanB (G33.checked g25_2 l25_2) 896 128 = true := by decide +kernel

theorem s25_2_1024 : G33.spanB (G33.checked g25_2 l25_2) 1024 128 = true := by decide +kernel

theorem s25_2_1152 : G33.spanB (G33.checked g25_2 l25_2) 1152 128 = true := by decide +kernel

theorem s25_2_1280 : G33.spanB (G33.checked g25_2 l25_2) 1280 128 = true := by decide +kernel

theorem s25_2_1408 : G33.spanB (G33.checked g25_2 l25_2) 1408 128 = true := by decide +kernel

theorem s25_2_1536 : G33.spanB (G33.checked g25_2 l25_2) 1536 128 = true := by decide +kernel

theorem e25_2 : ∀ j, j < 1664 → G33.checked g25_2 l25_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s25_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s25_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s25_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s25_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s25_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s25_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s25_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s25_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s25_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s25_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s25_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s25_2_1408 (by omega) (by omega)
  exact G33.readSpan s25_2_1536 (by omega) (by omega)

theorem shut25_2 : G33.Shut 11 (25, 2) :=
  G33.finish (G33.packCert g25_2 a25_2 e25_2) (by
    intro t ht
    simp [l25_2] at ht)

def g25_3 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 40863007037⟩,
  ⟨37, 31, 10, 13043770690⟩,
  ⟨61, 11, 9, 82190738863137793⟩,
  ⟨61, 50, 9, 1193457612507842957⟩,
  ⟨73, 27, 9, 355268182360602264800⟩,
  ⟨73, 46, 9, 60571629494693054529⟩,
  ⟨97, 22, 9, 11535575195864282903063429448⟩,
  ⟨97, 75, 9, 23095471614564292570321533980⟩,
  ⟨109, 33, 8, 1836796260603988185217880916624⟩,
  ⟨109, 76, 8, 96351449870478498583225934587464⟩,
  ⟨157, 28, 8, 48761332088786966511012828653811639152250471302⟩,
  ⟨157, 129, 8, 91399083060172274306631395310571152585934390785⟩,
  ⟨181, 19, 8, 1934000914882118693097998265347398407798225989670277205⟩,
  ⟨181, 162, 8, 629942441599400733289910077188632575567708579203987224⟩,
  ⟨193, 81, 8, 3141898553476556515127198247949534283623563914411191968104⟩,
  ⟨193, 112, 8, 418996478049347796411907387220043108370208443974161728576⟩,
  ⟨229, 107, 7, 26966739421092030974568226760974708664795440832199238057502527457308⟩,
  ⟨229, 122, 7, 676623291843694711603231245667937879067212216970590418877253253398588⟩]

def l25_3 : List (Nat × Nat) := []

theorem a25_3 : (g25_3).all (G33.approved 25 3 11) = true := by decide +kernel

theorem s25_3_0 : G33.spanB (G33.checked g25_3 l25_3) 0 128 = true := by decide +kernel

theorem s25_3_128 : G33.spanB (G33.checked g25_3 l25_3) 128 128 = true := by decide +kernel

theorem s25_3_256 : G33.spanB (G33.checked g25_3 l25_3) 256 128 = true := by decide +kernel

theorem s25_3_384 : G33.spanB (G33.checked g25_3 l25_3) 384 128 = true := by decide +kernel

theorem s25_3_512 : G33.spanB (G33.checked g25_3 l25_3) 512 128 = true := by decide +kernel

theorem s25_3_640 : G33.spanB (G33.checked g25_3 l25_3) 640 128 = true := by decide +kernel

theorem s25_3_768 : G33.spanB (G33.checked g25_3 l25_3) 768 128 = true := by decide +kernel

theorem s25_3_896 : G33.spanB (G33.checked g25_3 l25_3) 896 128 = true := by decide +kernel

theorem s25_3_1024 : G33.spanB (G33.checked g25_3 l25_3) 1024 128 = true := by decide +kernel

theorem s25_3_1152 : G33.spanB (G33.checked g25_3 l25_3) 1152 128 = true := by decide +kernel

theorem s25_3_1280 : G33.spanB (G33.checked g25_3 l25_3) 1280 128 = true := by decide +kernel

theorem s25_3_1408 : G33.spanB (G33.checked g25_3 l25_3) 1408 128 = true := by decide +kernel

theorem s25_3_1536 : G33.spanB (G33.checked g25_3 l25_3) 1536 128 = true := by decide +kernel

theorem e25_3 : ∀ j, j < 1664 → G33.checked g25_3 l25_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s25_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s25_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s25_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s25_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s25_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s25_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s25_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s25_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s25_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s25_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s25_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s25_3_1408 (by omega) (by omega)
  exact G33.readSpan s25_3_1536 (by omega) (by omega)

theorem shut25_3 : G33.Shut 11 (25, 3) :=
  G33.finish (G33.packCert g25_3 a25_3 e25_3) (by
    intro t ht
    simp [l25_3] at ht)

def g25_4 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 86711124⟩,
  ⟨37, 31, 10, 9848526983⟩,
  ⟨61, 11, 9, 892847448017338947⟩,
  ⟨61, 50, 9, 1312208762290969896⟩,
  ⟨73, 27, 9, 2960003311336788919024⟩,
  ⟨73, 46, 9, 2068636702444840593927⟩,
  ⟨97, 22, 9, 1559541798184799316178179944⟩,
  ⟨97, 75, 9, 27859888209735410785096304649⟩,
  ⟨109, 33, 8, 174959542040213265832536644378660⟩,
  ⟨109, 76, 8, 88990250625258916038749604761621⟩,
  ⟨157, 28, 8, 60571786287861061140077015304447702812923560256⟩,
  ⟨157, 129, 8, 92081356032988624942651039804139593374809743760⟩,
  ⟨181, 19, 8, 1538727328649916669656289674608527339459437117544110112⟩,
  ⟨181, 162, 8, 1620190820173968168989003136534925580073680034087937⟩,
  ⟨193, 81, 8, 6338912787600592972544766439704584156109605215977970110988⟩,
  ⟨193, 112, 8, 819415953342193991267431132698788734856868609345651966529⟩,
  ⟨229, 107, 7, 775213346695735623771318175576112278476713158396729493525266639817728⟩,
  ⟨229, 122, 7, 377620680223477234266257756379194114592264835742499503789640489895194⟩]

def l25_4 : List (Nat × Nat) := []

theorem a25_4 : (g25_4).all (G33.approved 25 4 11) = true := by decide +kernel

theorem s25_4_0 : G33.spanB (G33.checked g25_4 l25_4) 0 128 = true := by decide +kernel

theorem s25_4_128 : G33.spanB (G33.checked g25_4 l25_4) 128 128 = true := by decide +kernel

theorem s25_4_256 : G33.spanB (G33.checked g25_4 l25_4) 256 128 = true := by decide +kernel

theorem s25_4_384 : G33.spanB (G33.checked g25_4 l25_4) 384 128 = true := by decide +kernel

theorem s25_4_512 : G33.spanB (G33.checked g25_4 l25_4) 512 128 = true := by decide +kernel

theorem s25_4_640 : G33.spanB (G33.checked g25_4 l25_4) 640 128 = true := by decide +kernel

theorem s25_4_768 : G33.spanB (G33.checked g25_4 l25_4) 768 128 = true := by decide +kernel

theorem s25_4_896 : G33.spanB (G33.checked g25_4 l25_4) 896 128 = true := by decide +kernel

theorem s25_4_1024 : G33.spanB (G33.checked g25_4 l25_4) 1024 128 = true := by decide +kernel

theorem s25_4_1152 : G33.spanB (G33.checked g25_4 l25_4) 1152 128 = true := by decide +kernel

theorem s25_4_1280 : G33.spanB (G33.checked g25_4 l25_4) 1280 128 = true := by decide +kernel

theorem s25_4_1408 : G33.spanB (G33.checked g25_4 l25_4) 1408 128 = true := by decide +kernel

theorem s25_4_1536 : G33.spanB (G33.checked g25_4 l25_4) 1536 128 = true := by decide +kernel

theorem e25_4 : ∀ j, j < 1664 → G33.checked g25_4 l25_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s25_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s25_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s25_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s25_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s25_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s25_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s25_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s25_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s25_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s25_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s25_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s25_4_1408 (by omega) (by omega)
  exact G33.readSpan s25_4_1536 (by omega) (by omega)

theorem shut25_4 : G33.Shut 11 (25, 4) :=
  G33.finish (G33.packCert g25_4 a25_4 e25_4) (by
    intro t ht
    simp [l25_4] at ht)

def g25_5 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 20804803056⟩,
  ⟨37, 31, 10, 77319957208⟩,
  ⟨61, 11, 9, 373253923845827346⟩,
  ⟨61, 50, 9, 1160259719500677144⟩,
  ⟨73, 27, 9, 7831382018530307214948⟩,
  ⟨73, 46, 9, 215192750293779493250⟩,
  ⟨97, 22, 9, 40869362154748009321844787276⟩,
  ⟨97, 75, 9, 141787807687589006809764135553⟩,
  ⟨109, 33, 8, 324803369488570788625938003758084⟩,
  ⟨109, 76, 8, 507863664736394783188921520016944⟩,
  ⟨157, 28, 8, 21199671787134511890660792121362349910261309507⟩,
  ⟨157, 129, 8, 116612002691435887632469696966771805399630351220⟩,
  ⟨181, 19, 8, 2305060107113667266099062386305788129014613343850516608⟩,
  ⟨181, 162, 8, 2324196827408494127623643795919244029299721612342329472⟩,
  ⟨193, 81, 8, 4660031997586570448239803460767579618078884057451796530448⟩,
  ⟨193, 112, 8, 1002301545606145455651693132417735695869604662917448664642⟩]

def l25_5 : List (Nat × Nat) := []

theorem a25_5 : (g25_5).all (G33.approved 25 5 11) = true := by decide +kernel

theorem s25_5_0 : G33.spanB (G33.checked g25_5 l25_5) 0 128 = true := by decide +kernel

theorem s25_5_128 : G33.spanB (G33.checked g25_5 l25_5) 128 128 = true := by decide +kernel

theorem s25_5_256 : G33.spanB (G33.checked g25_5 l25_5) 256 128 = true := by decide +kernel

theorem s25_5_384 : G33.spanB (G33.checked g25_5 l25_5) 384 128 = true := by decide +kernel

theorem s25_5_512 : G33.spanB (G33.checked g25_5 l25_5) 512 128 = true := by decide +kernel

theorem s25_5_640 : G33.spanB (G33.checked g25_5 l25_5) 640 128 = true := by decide +kernel

theorem s25_5_768 : G33.spanB (G33.checked g25_5 l25_5) 768 128 = true := by decide +kernel

theorem s25_5_896 : G33.spanB (G33.checked g25_5 l25_5) 896 128 = true := by decide +kernel

theorem s25_5_1024 : G33.spanB (G33.checked g25_5 l25_5) 1024 128 = true := by decide +kernel

theorem s25_5_1152 : G33.spanB (G33.checked g25_5 l25_5) 1152 128 = true := by decide +kernel

theorem s25_5_1280 : G33.spanB (G33.checked g25_5 l25_5) 1280 128 = true := by decide +kernel

theorem s25_5_1408 : G33.spanB (G33.checked g25_5 l25_5) 1408 128 = true := by decide +kernel

theorem s25_5_1536 : G33.spanB (G33.checked g25_5 l25_5) 1536 128 = true := by decide +kernel

theorem e25_5 : ∀ j, j < 1664 → G33.checked g25_5 l25_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s25_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s25_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s25_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s25_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s25_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s25_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s25_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s25_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s25_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s25_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s25_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s25_5_1408 (by omega) (by omega)
  exact G33.readSpan s25_5_1536 (by omega) (by omega)

theorem shut25_5 : G33.Shut 11 (25, 5) :=
  G33.finish (G33.packCert g25_5 a25_5 e25_5) (by
    intro t ht
    simp [l25_5] at ht)

def g25_6 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 96276644108⟩,
  ⟨37, 31, 10, 90415661193⟩,
  ⟨61, 11, 9, 432490754021135874⟩,
  ⟨61, 50, 9, 669374406688763217⟩,
  ⟨73, 27, 9, 8875507814470579791106⟩,
  ⟨73, 46, 9, 7638467513223500274515⟩,
  ⟨97, 22, 9, 82324330750202977733311627328⟩,
  ⟨97, 75, 9, 39840244833388869272299676160⟩,
  ⟨109, 33, 8, 53727217064463888612655575110916⟩,
  ⟨109, 76, 8, 346708517641909149893976400610825⟩,
  ⟨157, 28, 8, 1438421915385816786854579323326114206690306116⟩,
  ⟨157, 129, 8, 84943676130053509047824630074375896013963094281⟩,
  ⟨181, 19, 8, 188842700046689311123038176198453683974014080605656389⟩,
  ⟨181, 162, 8, 591555591662007534316778881664065914796494231034832124⟩,
  ⟨193, 81, 8, 5153803457675287447737321137112176257509481340622493240729⟩,
  ⟨193, 112, 8, 2208493821236216854274588704261555292904927079074136657924⟩,
  ⟨229, 107, 7, 488215922731276771341633076130638424255771198306395661593331208198⟩,
  ⟨229, 122, 7, 220774261992078465547643152572924666202818778563517462509503322096768⟩,
  ⟨241, 64, 7, 1804874137069963017791718422226922387612190923638431487361377105367600659⟩]

def l25_6 : List (Nat × Nat) := []

theorem a25_6 : (g25_6).all (G33.approved 25 6 11) = true := by decide +kernel

theorem s25_6_0 : G33.spanB (G33.checked g25_6 l25_6) 0 128 = true := by decide +kernel

theorem s25_6_128 : G33.spanB (G33.checked g25_6 l25_6) 128 128 = true := by decide +kernel

theorem s25_6_256 : G33.spanB (G33.checked g25_6 l25_6) 256 128 = true := by decide +kernel

theorem s25_6_384 : G33.spanB (G33.checked g25_6 l25_6) 384 128 = true := by decide +kernel

theorem s25_6_512 : G33.spanB (G33.checked g25_6 l25_6) 512 128 = true := by decide +kernel

theorem s25_6_640 : G33.spanB (G33.checked g25_6 l25_6) 640 128 = true := by decide +kernel

theorem s25_6_768 : G33.spanB (G33.checked g25_6 l25_6) 768 128 = true := by decide +kernel

theorem s25_6_896 : G33.spanB (G33.checked g25_6 l25_6) 896 128 = true := by decide +kernel

theorem s25_6_1024 : G33.spanB (G33.checked g25_6 l25_6) 1024 128 = true := by decide +kernel

theorem s25_6_1152 : G33.spanB (G33.checked g25_6 l25_6) 1152 128 = true := by decide +kernel

theorem s25_6_1280 : G33.spanB (G33.checked g25_6 l25_6) 1280 128 = true := by decide +kernel

theorem s25_6_1408 : G33.spanB (G33.checked g25_6 l25_6) 1408 128 = true := by decide +kernel

theorem s25_6_1536 : G33.spanB (G33.checked g25_6 l25_6) 1536 128 = true := by decide +kernel

theorem e25_6 : ∀ j, j < 1664 → G33.checked g25_6 l25_6 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s25_6_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s25_6_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s25_6_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s25_6_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s25_6_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s25_6_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s25_6_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s25_6_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s25_6_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s25_6_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s25_6_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s25_6_1408 (by omega) (by omega)
  exact G33.readSpan s25_6_1536 (by omega) (by omega)

theorem shut25_6 : G33.Shut 11 (25, 6) :=
  G33.finish (G33.packCert g25_6 a25_6 e25_6) (by
    intro t ht
    simp [l25_6] at ht)

end QEG

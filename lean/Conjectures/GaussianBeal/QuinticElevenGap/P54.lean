import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 34+6i, 34+7i, 34+8i, 34+9i, 34+10i, 34+11i, 34+12i, 34+13i, 34+14i, 34+15i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g34_6 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 51666259040⟩,
  ⟨37, 31, 10, 17822688022⟩,
  ⟨61, 11, 9, 1229485310019217672⟩,
  ⟨61, 50, 9, 1935033886583836892⟩,
  ⟨73, 27, 9, 8339802586311690293848⟩,
  ⟨73, 46, 9, 4429236336294633690828⟩,
  ⟨97, 22, 9, 120985367535822317944806848523⟩,
  ⟨97, 75, 9, 85041967743663665161590943933⟩,
  ⟨109, 33, 8, 447813113775751045174121944125826⟩,
  ⟨109, 76, 8, 21391924433254921290867094802593⟩,
  ⟨157, 28, 8, 40026373914453883264181223530767422951972779905⟩,
  ⟨157, 129, 8, 69138146639136521150107590202821269607917376525⟩,
  ⟨181, 19, 8, 682916611129769319596486826499229154234765346908709082⟩,
  ⟨181, 162, 8, 1538727328649916669656289674608527339459437117544110112⟩,
  ⟨193, 81, 8, 1572496770836199929777184735059903921371170784895684929614⟩,
  ⟨193, 112, 8, 11389621291224863913093583352823996747248811578244497214528⟩,
  ⟨229, 107, 7, 55548795411446567733151430744434159663800756791745150153176893497353⟩]

def l34_6 : List (Nat × Nat) := []

theorem a34_6 : (g34_6).all (G33.approved 34 6 11) = true := by decide +kernel

theorem s34_6_0 : G33.spanB (G33.checked g34_6 l34_6) 0 128 = true := by decide +kernel

theorem s34_6_128 : G33.spanB (G33.checked g34_6 l34_6) 128 128 = true := by decide +kernel

theorem s34_6_256 : G33.spanB (G33.checked g34_6 l34_6) 256 128 = true := by decide +kernel

theorem s34_6_384 : G33.spanB (G33.checked g34_6 l34_6) 384 128 = true := by decide +kernel

theorem s34_6_512 : G33.spanB (G33.checked g34_6 l34_6) 512 128 = true := by decide +kernel

theorem s34_6_640 : G33.spanB (G33.checked g34_6 l34_6) 640 128 = true := by decide +kernel

theorem s34_6_768 : G33.spanB (G33.checked g34_6 l34_6) 768 128 = true := by decide +kernel

theorem s34_6_896 : G33.spanB (G33.checked g34_6 l34_6) 896 128 = true := by decide +kernel

theorem s34_6_1024 : G33.spanB (G33.checked g34_6 l34_6) 1024 128 = true := by decide +kernel

theorem s34_6_1152 : G33.spanB (G33.checked g34_6 l34_6) 1152 128 = true := by decide +kernel

theorem s34_6_1280 : G33.spanB (G33.checked g34_6 l34_6) 1280 128 = true := by decide +kernel

theorem s34_6_1408 : G33.spanB (G33.checked g34_6 l34_6) 1408 128 = true := by decide +kernel

theorem s34_6_1536 : G33.spanB (G33.checked g34_6 l34_6) 1536 128 = true := by decide +kernel

theorem e34_6 : ∀ j, j < 1664 → G33.checked g34_6 l34_6 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s34_6_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s34_6_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s34_6_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s34_6_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s34_6_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s34_6_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s34_6_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s34_6_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s34_6_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s34_6_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s34_6_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s34_6_1408 (by omega) (by omega)
  exact G33.readSpan s34_6_1536 (by omega) (by omega)

theorem shut34_6 : G33.Shut 11 (34, 6) :=
  G33.finish (G33.packCert g34_6 a34_6 e34_6) (by
    intro t ht
    simp [l34_6] at ht)

def g34_7 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 112495597832⟩,
  ⟨37, 31, 10, 10742514593⟩,
  ⟨61, 11, 9, 951009107527985⟩,
  ⟨61, 50, 9, 1662539082713792282⟩,
  ⟨73, 27, 9, 4780626548345253554920⟩,
  ⟨73, 46, 9, 5522498513125297529319⟩,
  ⟨97, 22, 9, 11535575195864282903063429448⟩,
  ⟨97, 75, 9, 85622268134334961732016779416⟩,
  ⟨109, 33, 8, 71052305476728445900742673697280⟩,
  ⟨109, 76, 8, 409055011240080379586510135369760⟩,
  ⟨157, 28, 8, 124661799055870817995557045583525344538945436306⟩,
  ⟨157, 129, 8, 17171760983789924414197347742219294884913602590⟩,
  ⟨181, 19, 8, 12092844741756913115213456356567457679268430352534754⟩,
  ⟨181, 162, 8, 1934000914882118693097998265347398407798225989670277205⟩,
  ⟨193, 81, 8, 393157335111704125278494496944730969740655880252040472138⟩,
  ⟨193, 112, 8, 3171029599364211455925636287838190543881065865899712512250⟩,
  ⟨229, 107, 7, 328170926365449331647577228589553186837722364283800674182055311363072⟩]

def l34_7 : List (Nat × Nat) := []

theorem a34_7 : (g34_7).all (G33.approved 34 7 11) = true := by decide +kernel

theorem s34_7_0 : G33.spanB (G33.checked g34_7 l34_7) 0 128 = true := by decide +kernel

theorem s34_7_128 : G33.spanB (G33.checked g34_7 l34_7) 128 128 = true := by decide +kernel

theorem s34_7_256 : G33.spanB (G33.checked g34_7 l34_7) 256 128 = true := by decide +kernel

theorem s34_7_384 : G33.spanB (G33.checked g34_7 l34_7) 384 128 = true := by decide +kernel

theorem s34_7_512 : G33.spanB (G33.checked g34_7 l34_7) 512 128 = true := by decide +kernel

theorem s34_7_640 : G33.spanB (G33.checked g34_7 l34_7) 640 128 = true := by decide +kernel

theorem s34_7_768 : G33.spanB (G33.checked g34_7 l34_7) 768 128 = true := by decide +kernel

theorem s34_7_896 : G33.spanB (G33.checked g34_7 l34_7) 896 128 = true := by decide +kernel

theorem s34_7_1024 : G33.spanB (G33.checked g34_7 l34_7) 1024 128 = true := by decide +kernel

theorem s34_7_1152 : G33.spanB (G33.checked g34_7 l34_7) 1152 128 = true := by decide +kernel

theorem s34_7_1280 : G33.spanB (G33.checked g34_7 l34_7) 1280 128 = true := by decide +kernel

theorem s34_7_1408 : G33.spanB (G33.checked g34_7 l34_7) 1408 128 = true := by decide +kernel

theorem s34_7_1536 : G33.spanB (G33.checked g34_7 l34_7) 1536 128 = true := by decide +kernel

theorem e34_7 : ∀ j, j < 1664 → G33.checked g34_7 l34_7 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s34_7_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s34_7_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s34_7_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s34_7_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s34_7_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s34_7_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s34_7_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s34_7_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s34_7_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s34_7_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s34_7_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s34_7_1408 (by omega) (by omega)
  exact G33.readSpan s34_7_1536 (by omega) (by omega)

theorem shut34_7 : G33.Shut 11 (34, 7) :=
  G33.finish (G33.packCert g34_7 a34_7 e34_7) (by
    intro t ht
    simp [l34_7] at ht)

def g34_8 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 6189514833⟩,
  ⟨37, 31, 10, 1393975625⟩,
  ⟨61, 11, 9, 1455791217086302987⟩,
  ⟨61, 50, 9, 38299706551699844⟩,
  ⟨73, 27, 9, 1921965336199653982274⟩,
  ⟨73, 46, 9, 4836514934569817429824⟩,
  ⟨97, 22, 9, 1559541798184799316178179944⟩,
  ⟨97, 75, 9, 93833281100068227480159357735⟩,
  ⟨109, 33, 8, 276413441998823216785268488537662⟩,
  ⟨109, 76, 8, 49557337521901917381752095116168⟩,
  ⟨157, 28, 8, 23305237660184675610889387409380218455604723749⟩,
  ⟨157, 129, 8, 86672544322805049545506290753727260758884246066⟩,
  ⟨181, 19, 8, 48662501067352160436090355212018296692052883270864641⟩,
  ⟨181, 162, 8, 100605586157071638185616472155404489214421919334400⟩,
  ⟨193, 81, 8, 8704798003823829136476112882801320271732530804591205570816⟩,
  ⟨193, 112, 8, 6880306351445335633489567732097115571545829696893231436819⟩,
  ⟨229, 107, 7, 270339551695438631328287649694550652222957335426754522353341475979267⟩]

def l34_8 : List (Nat × Nat) := []

theorem a34_8 : (g34_8).all (G33.approved 34 8 11) = true := by decide +kernel

theorem s34_8_0 : G33.spanB (G33.checked g34_8 l34_8) 0 128 = true := by decide +kernel

theorem s34_8_128 : G33.spanB (G33.checked g34_8 l34_8) 128 128 = true := by decide +kernel

theorem s34_8_256 : G33.spanB (G33.checked g34_8 l34_8) 256 128 = true := by decide +kernel

theorem s34_8_384 : G33.spanB (G33.checked g34_8 l34_8) 384 128 = true := by decide +kernel

theorem s34_8_512 : G33.spanB (G33.checked g34_8 l34_8) 512 128 = true := by decide +kernel

theorem s34_8_640 : G33.spanB (G33.checked g34_8 l34_8) 640 128 = true := by decide +kernel

theorem s34_8_768 : G33.spanB (G33.checked g34_8 l34_8) 768 128 = true := by decide +kernel

theorem s34_8_896 : G33.spanB (G33.checked g34_8 l34_8) 896 128 = true := by decide +kernel

theorem s34_8_1024 : G33.spanB (G33.checked g34_8 l34_8) 1024 128 = true := by decide +kernel

theorem s34_8_1152 : G33.spanB (G33.checked g34_8 l34_8) 1152 128 = true := by decide +kernel

theorem s34_8_1280 : G33.spanB (G33.checked g34_8 l34_8) 1280 128 = true := by decide +kernel

theorem s34_8_1408 : G33.spanB (G33.checked g34_8 l34_8) 1408 128 = true := by decide +kernel

theorem s34_8_1536 : G33.spanB (G33.checked g34_8 l34_8) 1536 128 = true := by decide +kernel

theorem e34_8 : ∀ j, j < 1664 → G33.checked g34_8 l34_8 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s34_8_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s34_8_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s34_8_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s34_8_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s34_8_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s34_8_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s34_8_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s34_8_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s34_8_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s34_8_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s34_8_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s34_8_1408 (by omega) (by omega)
  exact G33.readSpan s34_8_1536 (by omega) (by omega)

theorem shut34_8 : G33.Shut 11 (34, 8) :=
  G33.finish (G33.packCert g34_8 a34_8 e34_8) (by
    intro t ht
    simp [l34_8] at ht)

def g34_9 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 19891106433⟩,
  ⟨37, 31, 10, 36777329870⟩,
  ⟨61, 11, 9, 226451025463193601⟩,
  ⟨61, 50, 9, 703134456154546388⟩,
  ⟨73, 27, 9, 2808880319038849756872⟩,
  ⟨73, 46, 9, 7108071833674472001593⟩,
  ⟨97, 22, 9, 40869362154748009321844787276⟩,
  ⟨97, 75, 9, 19849721686398993864824550211⟩,
  ⟨109, 33, 8, 204211217647823240795691923567627⟩,
  ⟨109, 76, 8, 83072026981828461281936474768931⟩,
  ⟨157, 28, 8, 94582535533885958144116809533468999156961253407⟩,
  ⟨157, 129, 8, 29640512005498096571859009953190306038293761034⟩,
  ⟨181, 19, 8, 289612817228668217978422486522393428274382363141940874⟩,
  ⟨181, 162, 8, 247933682855075169183889267918197221838970172706763564⟩,
  ⟨193, 81, 8, 258520363209403925579712897537798769562432418891513856199⟩,
  ⟨193, 112, 8, 1037627094374281382588857057801224379815805964908916969098⟩,
  ⟨229, 107, 7, 35437843692042776627825716739213816131086001157692480889400163993394⟩]

def l34_9 : List (Nat × Nat) := []

theorem a34_9 : (g34_9).all (G33.approved 34 9 11) = true := by decide +kernel

theorem s34_9_0 : G33.spanB (G33.checked g34_9 l34_9) 0 128 = true := by decide +kernel

theorem s34_9_128 : G33.spanB (G33.checked g34_9 l34_9) 128 128 = true := by decide +kernel

theorem s34_9_256 : G33.spanB (G33.checked g34_9 l34_9) 256 128 = true := by decide +kernel

theorem s34_9_384 : G33.spanB (G33.checked g34_9 l34_9) 384 128 = true := by decide +kernel

theorem s34_9_512 : G33.spanB (G33.checked g34_9 l34_9) 512 128 = true := by decide +kernel

theorem s34_9_640 : G33.spanB (G33.checked g34_9 l34_9) 640 128 = true := by decide +kernel

theorem s34_9_768 : G33.spanB (G33.checked g34_9 l34_9) 768 128 = true := by decide +kernel

theorem s34_9_896 : G33.spanB (G33.checked g34_9 l34_9) 896 128 = true := by decide +kernel

theorem s34_9_1024 : G33.spanB (G33.checked g34_9 l34_9) 1024 128 = true := by decide +kernel

theorem s34_9_1152 : G33.spanB (G33.checked g34_9 l34_9) 1152 128 = true := by decide +kernel

theorem s34_9_1280 : G33.spanB (G33.checked g34_9 l34_9) 1280 128 = true := by decide +kernel

theorem s34_9_1408 : G33.spanB (G33.checked g34_9 l34_9) 1408 128 = true := by decide +kernel

theorem s34_9_1536 : G33.spanB (G33.checked g34_9 l34_9) 1536 128 = true := by decide +kernel

theorem e34_9 : ∀ j, j < 1664 → G33.checked g34_9 l34_9 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s34_9_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s34_9_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s34_9_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s34_9_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s34_9_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s34_9_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s34_9_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s34_9_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s34_9_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s34_9_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s34_9_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s34_9_1408 (by omega) (by omega)
  exact G33.readSpan s34_9_1536 (by omega) (by omega)

theorem shut34_9 : G33.Shut 11 (34, 9) :=
  G33.finish (G33.packCert g34_9 a34_9 e34_9) (by
    intro t ht
    simp [l34_9] at ht)

def g34_10 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 123621212740⟩,
  ⟨37, 31, 10, 18260110379⟩,
  ⟨61, 11, 9, 298751078958105122⟩,
  ⟨61, 50, 9, 1764877223814909272⟩,
  ⟨73, 27, 9, 609089407597419709724⟩,
  ⟨73, 46, 9, 153054368656534031105⟩,
  ⟨97, 22, 9, 82324330750202977733311627328⟩,
  ⟨97, 75, 9, 32090653283933203044476453891⟩,
  ⟨109, 33, 8, 81867544214124593263320411220676⟩,
  ⟨109, 76, 8, 63125421453005259892399314375718⟩,
  ⟨157, 28, 8, 150588593749234706698728043656433775603576029591⟩,
  ⟨157, 129, 8, 50048737388294817614183442593198515292271065878⟩,
  ⟨181, 19, 8, 2318270811853987115747444463242098646214987756261610564⟩,
  ⟨181, 162, 8, 1294394507526691082372975998181775337795730309643044631⟩,
  ⟨193, 81, 8, 10715739478188679752343020229997419001481653413224565851145⟩,
  ⟨193, 112, 8, 6674145292680743567220549664748869080793366556001518840086⟩,
  ⟨229, 107, 7, 326284650729678827510401267122899707648255402938693562718097642375808⟩,
  ⟨229, 122, 7, 617157650419157636199702730760204008392519892843857430361368615201541⟩,
  ⟨241, 64, 7, 2215572847730707384868406202127515385266430034313691105254346164846818328⟩,
  ⟨241, 177, 7, 1415556542122984254336212337604236074634155450822877466225265702955411475⟩]

def l34_10 : List (Nat × Nat) := []

theorem a34_10 : (g34_10).all (G33.approved 34 10 11) = true := by decide +kernel

theorem s34_10_0 : G33.spanB (G33.checked g34_10 l34_10) 0 128 = true := by decide +kernel

theorem s34_10_128 : G33.spanB (G33.checked g34_10 l34_10) 128 128 = true := by decide +kernel

theorem s34_10_256 : G33.spanB (G33.checked g34_10 l34_10) 256 128 = true := by decide +kernel

theorem s34_10_384 : G33.spanB (G33.checked g34_10 l34_10) 384 128 = true := by decide +kernel

theorem s34_10_512 : G33.spanB (G33.checked g34_10 l34_10) 512 128 = true := by decide +kernel

theorem s34_10_640 : G33.spanB (G33.checked g34_10 l34_10) 640 128 = true := by decide +kernel

theorem s34_10_768 : G33.spanB (G33.checked g34_10 l34_10) 768 128 = true := by decide +kernel

theorem s34_10_896 : G33.spanB (G33.checked g34_10 l34_10) 896 128 = true := by decide +kernel

theorem s34_10_1024 : G33.spanB (G33.checked g34_10 l34_10) 1024 128 = true := by decide +kernel

theorem s34_10_1152 : G33.spanB (G33.checked g34_10 l34_10) 1152 128 = true := by decide +kernel

theorem s34_10_1280 : G33.spanB (G33.checked g34_10 l34_10) 1280 128 = true := by decide +kernel

theorem s34_10_1408 : G33.spanB (G33.checked g34_10 l34_10) 1408 128 = true := by decide +kernel

theorem s34_10_1536 : G33.spanB (G33.checked g34_10 l34_10) 1536 128 = true := by decide +kernel

theorem e34_10 : ∀ j, j < 1664 → G33.checked g34_10 l34_10 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s34_10_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s34_10_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s34_10_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s34_10_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s34_10_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s34_10_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s34_10_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s34_10_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s34_10_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s34_10_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s34_10_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s34_10_1408 (by omega) (by omega)
  exact G33.readSpan s34_10_1536 (by omega) (by omega)

theorem shut34_10 : G33.Shut 11 (34, 10) :=
  G33.finish (G33.packCert g34_10 a34_10 e34_10) (by
    intro t ht
    simp [l34_10] at ht)

def g34_11 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 90415661193⟩,
  ⟨37, 31, 10, 29356015634⟩,
  ⟨61, 11, 9, 883277358914093651⟩,
  ⟨61, 50, 9, 2186671777297472330⟩,
  ⟨73, 27, 9, 4983071160895038410896⟩,
  ⟨73, 46, 9, 3551635395061923993860⟩,
  ⟨97, 22, 9, 104639783245430526952011351274⟩,
  ⟨97, 75, 9, 41671175102827201287595016456⟩,
  ⟨109, 33, 8, 270488834809631834163268087287172⟩,
  ⟨109, 76, 8, 203040119791100419818609037750665⟩,
  ⟨157, 28, 8, 171405937571804520844006007399288474281696502339⟩,
  ⟨157, 129, 8, 53174822995961765272507214806307966231324477858⟩,
  ⟨181, 19, 8, 246246025593207103913848564552318578873979138553772842⟩,
  ⟨181, 162, 8, 2881551553454205597513931913110331792572468116584430745⟩,
  ⟨193, 81, 8, 934783089796685111699066986098068663117160417669419140168⟩,
  ⟨193, 112, 8, 1232180427019142599926752727194498273762498456306379444608⟩,
  ⟨229, 107, 7, 7247627447749428122438686727263018647440546482755391735729503537336⟩,
  ⟨229, 122, 7, 112296104323874483825463285509736531114067416259151594638789075617081⟩,
  ⟨241, 64, 7, 305402414264039864889643739129067264245622850230843036750567413146295734⟩]

def l34_11 : List (Nat × Nat) := []

theorem a34_11 : (g34_11).all (G33.approved 34 11 11) = true := by decide +kernel

theorem s34_11_0 : G33.spanB (G33.checked g34_11 l34_11) 0 128 = true := by decide +kernel

theorem s34_11_128 : G33.spanB (G33.checked g34_11 l34_11) 128 128 = true := by decide +kernel

theorem s34_11_256 : G33.spanB (G33.checked g34_11 l34_11) 256 128 = true := by decide +kernel

theorem s34_11_384 : G33.spanB (G33.checked g34_11 l34_11) 384 128 = true := by decide +kernel

theorem s34_11_512 : G33.spanB (G33.checked g34_11 l34_11) 512 128 = true := by decide +kernel

theorem s34_11_640 : G33.spanB (G33.checked g34_11 l34_11) 640 128 = true := by decide +kernel

theorem s34_11_768 : G33.spanB (G33.checked g34_11 l34_11) 768 128 = true := by decide +kernel

theorem s34_11_896 : G33.spanB (G33.checked g34_11 l34_11) 896 128 = true := by decide +kernel

theorem s34_11_1024 : G33.spanB (G33.checked g34_11 l34_11) 1024 128 = true := by decide +kernel

theorem s34_11_1152 : G33.spanB (G33.checked g34_11 l34_11) 1152 128 = true := by decide +kernel

theorem s34_11_1280 : G33.spanB (G33.checked g34_11 l34_11) 1280 128 = true := by decide +kernel

theorem s34_11_1408 : G33.spanB (G33.checked g34_11 l34_11) 1408 128 = true := by decide +kernel

theorem s34_11_1536 : G33.spanB (G33.checked g34_11 l34_11) 1536 128 = true := by decide +kernel

theorem e34_11 : ∀ j, j < 1664 → G33.checked g34_11 l34_11 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s34_11_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s34_11_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s34_11_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s34_11_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s34_11_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s34_11_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s34_11_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s34_11_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s34_11_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s34_11_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s34_11_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s34_11_1408 (by omega) (by omega)
  exact G33.readSpan s34_11_1536 (by omega) (by omega)

theorem shut34_11 : G33.Shut 11 (34, 11) :=
  G33.finish (G33.packCert g34_11 a34_11 e34_11) (by
    intro t ht
    simp [l34_11] at ht)

def g34_12 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 77319957208⟩,
  ⟨37, 31, 10, 104258352273⟩,
  ⟨61, 11, 9, 669198516234592352⟩,
  ⟨61, 50, 9, 1899391567901773945⟩,
  ⟨73, 27, 9, 5017531991240971229513⟩,
  ⟨73, 46, 9, 376007390538536519682⟩,
  ⟨97, 22, 9, 114356197494416779239247005882⟩,
  ⟨97, 75, 9, 52167569383636682353371124818⟩,
  ⟨109, 33, 8, 397979161447889630890724368319836⟩,
  ⟨109, 76, 8, 93274004336369293244742506709192⟩,
  ⟨157, 28, 8, 51382327640960987214045143356923483062908758537⟩,
  ⟨157, 129, 8, 6781169354137801424045944001585147013586580782⟩,
  ⟨181, 19, 8, 1797401528421415455153887561665167144537155215168659720⟩,
  ⟨181, 162, 8, 414319820551454278409494391636969083190307394575733300⟩,
  ⟨193, 81, 8, 1823685852980184039282742025068184944608593948897349656592⟩,
  ⟨193, 112, 8, 3200642567499071051159648242524581474345761425140964926597⟩,
  ⟨229, 107, 7, 677595743086508634596478660263132946515905199844637899493368610299968⟩,
  ⟨229, 122, 7, 139331829512739107185423432415632116861512109807338400032732922069024⟩,
  ⟨241, 64, 7, 1767710637192011487378967021499778972065684613840770111773139530938380805⟩]

def l34_12 : List (Nat × Nat) := []

theorem a34_12 : (g34_12).all (G33.approved 34 12 11) = true := by decide +kernel

theorem s34_12_0 : G33.spanB (G33.checked g34_12 l34_12) 0 128 = true := by decide +kernel

theorem s34_12_128 : G33.spanB (G33.checked g34_12 l34_12) 128 128 = true := by decide +kernel

theorem s34_12_256 : G33.spanB (G33.checked g34_12 l34_12) 256 128 = true := by decide +kernel

theorem s34_12_384 : G33.spanB (G33.checked g34_12 l34_12) 384 128 = true := by decide +kernel

theorem s34_12_512 : G33.spanB (G33.checked g34_12 l34_12) 512 128 = true := by decide +kernel

theorem s34_12_640 : G33.spanB (G33.checked g34_12 l34_12) 640 128 = true := by decide +kernel

theorem s34_12_768 : G33.spanB (G33.checked g34_12 l34_12) 768 128 = true := by decide +kernel

theorem s34_12_896 : G33.spanB (G33.checked g34_12 l34_12) 896 128 = true := by decide +kernel

theorem s34_12_1024 : G33.spanB (G33.checked g34_12 l34_12) 1024 128 = true := by decide +kernel

theorem s34_12_1152 : G33.spanB (G33.checked g34_12 l34_12) 1152 128 = true := by decide +kernel

theorem s34_12_1280 : G33.spanB (G33.checked g34_12 l34_12) 1280 128 = true := by decide +kernel

theorem s34_12_1408 : G33.spanB (G33.checked g34_12 l34_12) 1408 128 = true := by decide +kernel

theorem s34_12_1536 : G33.spanB (G33.checked g34_12 l34_12) 1536 128 = true := by decide +kernel

theorem e34_12 : ∀ j, j < 1664 → G33.checked g34_12 l34_12 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s34_12_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s34_12_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s34_12_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s34_12_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s34_12_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s34_12_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s34_12_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s34_12_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s34_12_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s34_12_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s34_12_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s34_12_1408 (by omega) (by omega)
  exact G33.readSpan s34_12_1536 (by omega) (by omega)

theorem shut34_12 : G33.Shut 11 (34, 12) :=
  G33.finish (G33.packCert g34_12 a34_12 e34_12) (by
    intro t ht
    simp [l34_12] at ht)

def g34_13 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 9848526983⟩,
  ⟨37, 31, 10, 71555327024⟩,
  ⟨61, 11, 9, 12790083061022752⟩,
  ⟨61, 50, 9, 227401621985423408⟩,
  ⟨73, 27, 9, 3579957647053561934384⟩,
  ⟨73, 46, 9, 643240874749110788352⟩,
  ⟨97, 22, 9, 5539471731418081267142199360⟩,
  ⟨97, 75, 9, 80653543111842362554224910376⟩,
  ⟨109, 33, 8, 490633186908719840535977849264373⟩,
  ⟨109, 76, 8, 94768049934157039347237984145417⟩,
  ⟨157, 28, 8, 104708401716193878040304185780138787284675205866⟩,
  ⟨157, 129, 8, 137440301310598031240919040705824330992325231061⟩,
  ⟨181, 19, 8, 395657909170431588809173223572044970816381333820147922⟩,
  ⟨181, 162, 8, 629942441599400733289910077188632575567708579203987224⟩,
  ⟨193, 81, 8, 858209619129711789234523272956767833506519932886344543717⟩,
  ⟨193, 112, 8, 10038810034455471119810079875965810777545487795758385262932⟩,
  ⟨229, 107, 7, 690858660898264648160853244457279491938466585666376315906291115529472⟩,
  ⟨229, 122, 7, 15753303972547362058222728405750674079891380309504048710061845528699⟩]

def l34_13 : List (Nat × Nat) := []

theorem a34_13 : (g34_13).all (G33.approved 34 13 11) = true := by decide +kernel

theorem s34_13_0 : G33.spanB (G33.checked g34_13 l34_13) 0 128 = true := by decide +kernel

theorem s34_13_128 : G33.spanB (G33.checked g34_13 l34_13) 128 128 = true := by decide +kernel

theorem s34_13_256 : G33.spanB (G33.checked g34_13 l34_13) 256 128 = true := by decide +kernel

theorem s34_13_384 : G33.spanB (G33.checked g34_13 l34_13) 384 128 = true := by decide +kernel

theorem s34_13_512 : G33.spanB (G33.checked g34_13 l34_13) 512 128 = true := by decide +kernel

theorem s34_13_640 : G33.spanB (G33.checked g34_13 l34_13) 640 128 = true := by decide +kernel

theorem s34_13_768 : G33.spanB (G33.checked g34_13 l34_13) 768 128 = true := by decide +kernel

theorem s34_13_896 : G33.spanB (G33.checked g34_13 l34_13) 896 128 = true := by decide +kernel

theorem s34_13_1024 : G33.spanB (G33.checked g34_13 l34_13) 1024 128 = true := by decide +kernel

theorem s34_13_1152 : G33.spanB (G33.checked g34_13 l34_13) 1152 128 = true := by decide +kernel

theorem s34_13_1280 : G33.spanB (G33.checked g34_13 l34_13) 1280 128 = true := by decide +kernel

theorem s34_13_1408 : G33.spanB (G33.checked g34_13 l34_13) 1408 128 = true := by decide +kernel

theorem s34_13_1536 : G33.spanB (G33.checked g34_13 l34_13) 1536 128 = true := by decide +kernel

theorem e34_13 : ∀ j, j < 1664 → G33.checked g34_13 l34_13 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s34_13_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s34_13_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s34_13_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s34_13_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s34_13_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s34_13_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s34_13_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s34_13_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s34_13_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s34_13_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s34_13_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s34_13_1408 (by omega) (by omega)
  exact G33.readSpan s34_13_1536 (by omega) (by omega)

theorem shut34_13 : G33.Shut 11 (34, 13) :=
  G33.finish (G33.packCert g34_13 a34_13 e34_13) (by
    intro t ht
    simp [l34_13] at ht)

def g34_14 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 13043770690⟩,
  ⟨37, 31, 10, 96276644108⟩,
  ⟨61, 11, 9, 468520613507764870⟩,
  ⟨61, 50, 9, 324260702448782214⟩,
  ⟨73, 27, 9, 87929357781159085078⟩,
  ⟨73, 46, 9, 1560408641527979714227⟩,
  ⟨97, 22, 9, 133853029458955238932417910925⟩,
  ⟨97, 75, 9, 41554334370764415599890547904⟩,
  ⟨109, 33, 8, 123499867617806487766967459545154⟩,
  ⟨109, 76, 8, 83670597992894213152881155074425⟩,
  ⟨157, 28, 8, 2751968654190298058956723124620264363826532409⟩,
  ⟨157, 129, 8, 58829742289168403729764340211618335530388853776⟩,
  ⟨181, 19, 8, 2032213830686732935622787376674034001235587488203215440⟩,
  ⟨181, 162, 8, 1620190820173968168989003136534925580073680034087937⟩,
  ⟨193, 81, 8, 1186258179889685127686766156884392274014403352828055671428⟩,
  ⟨193, 112, 8, 7895515830508997807818709571966378424963373891595595844416⟩,
  ⟨229, 107, 7, 178896017555848488836881094542684827859602276980439554901211923091664⟩,
  ⟨229, 122, 7, 482083515254383136651038824451114776858748206373295339354768389196946⟩]

def l34_14 : List (Nat × Nat) := []

theorem a34_14 : (g34_14).all (G33.approved 34 14 11) = true := by decide +kernel

theorem s34_14_0 : G33.spanB (G33.checked g34_14 l34_14) 0 128 = true := by decide +kernel

theorem s34_14_128 : G33.spanB (G33.checked g34_14 l34_14) 128 128 = true := by decide +kernel

theorem s34_14_256 : G33.spanB (G33.checked g34_14 l34_14) 256 128 = true := by decide +kernel

theorem s34_14_384 : G33.spanB (G33.checked g34_14 l34_14) 384 128 = true := by decide +kernel

theorem s34_14_512 : G33.spanB (G33.checked g34_14 l34_14) 512 128 = true := by decide +kernel

theorem s34_14_640 : G33.spanB (G33.checked g34_14 l34_14) 640 128 = true := by decide +kernel

theorem s34_14_768 : G33.spanB (G33.checked g34_14 l34_14) 768 128 = true := by decide +kernel

theorem s34_14_896 : G33.spanB (G33.checked g34_14 l34_14) 896 128 = true := by decide +kernel

theorem s34_14_1024 : G33.spanB (G33.checked g34_14 l34_14) 1024 128 = true := by decide +kernel

theorem s34_14_1152 : G33.spanB (G33.checked g34_14 l34_14) 1152 128 = true := by decide +kernel

theorem s34_14_1280 : G33.spanB (G33.checked g34_14 l34_14) 1280 128 = true := by decide +kernel

theorem s34_14_1408 : G33.spanB (G33.checked g34_14 l34_14) 1408 128 = true := by decide +kernel

theorem s34_14_1536 : G33.spanB (G33.checked g34_14 l34_14) 1536 128 = true := by decide +kernel

theorem e34_14 : ∀ j, j < 1664 → G33.checked g34_14 l34_14 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s34_14_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s34_14_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s34_14_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s34_14_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s34_14_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s34_14_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s34_14_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s34_14_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s34_14_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s34_14_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s34_14_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s34_14_1408 (by omega) (by omega)
  exact G33.readSpan s34_14_1536 (by omega) (by omega)

theorem shut34_14 : G33.Shut 11 (34, 14) :=
  G33.finish (G33.packCert g34_14 a34_14 e34_14) (by
    intro t ht
    simp [l34_14] at ht)

def g34_15 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 52078859674⟩,
  ⟨37, 31, 10, 20804803056⟩,
  ⟨61, 11, 9, 289180989854859826⟩,
  ⟨61, 50, 9, 1788329137264658925⟩,
  ⟨73, 27, 9, 657538356078578828051⟩,
  ⟨73, 46, 9, 5018602448409779529758⟩,
  ⟨97, 22, 9, 74079555823254701506482709184⟩,
  ⟨97, 75, 9, 108479940831253760641556534928⟩,
  ⟨109, 33, 8, 15312124179297113903858483540073⟩,
  ⟨109, 76, 8, 336244874813032752188755113214258⟩,
  ⟨157, 28, 8, 115646868404830872983448166084778389853463511178⟩,
  ⟨157, 129, 8, 3083814231669728481155921124055361615852212268⟩,
  ⟨181, 19, 8, 817881584254918839478076315015198320519072300111432454⟩,
  ⟨181, 162, 8, 2324196827408494127623643795919244029299721612342329472⟩,
  ⟨193, 81, 8, 9918517766707490373537322002890497546825268702267565959188⟩,
  ⟨193, 112, 8, 6494800004831506968033750453559156985278536602319003425641⟩,
  ⟨229, 107, 7, 824810223309576840576628539373418626642606209277037264224276334102634⟩]

def l34_15 : List (Nat × Nat) := []

theorem a34_15 : (g34_15).all (G33.approved 34 15 11) = true := by decide +kernel

theorem s34_15_0 : G33.spanB (G33.checked g34_15 l34_15) 0 128 = true := by decide +kernel

theorem s34_15_128 : G33.spanB (G33.checked g34_15 l34_15) 128 128 = true := by decide +kernel

theorem s34_15_256 : G33.spanB (G33.checked g34_15 l34_15) 256 128 = true := by decide +kernel

theorem s34_15_384 : G33.spanB (G33.checked g34_15 l34_15) 384 128 = true := by decide +kernel

theorem s34_15_512 : G33.spanB (G33.checked g34_15 l34_15) 512 128 = true := by decide +kernel

theorem s34_15_640 : G33.spanB (G33.checked g34_15 l34_15) 640 128 = true := by decide +kernel

theorem s34_15_768 : G33.spanB (G33.checked g34_15 l34_15) 768 128 = true := by decide +kernel

theorem s34_15_896 : G33.spanB (G33.checked g34_15 l34_15) 896 128 = true := by decide +kernel

theorem s34_15_1024 : G33.spanB (G33.checked g34_15 l34_15) 1024 128 = true := by decide +kernel

theorem s34_15_1152 : G33.spanB (G33.checked g34_15 l34_15) 1152 128 = true := by decide +kernel

theorem s34_15_1280 : G33.spanB (G33.checked g34_15 l34_15) 1280 128 = true := by decide +kernel

theorem s34_15_1408 : G33.spanB (G33.checked g34_15 l34_15) 1408 128 = true := by decide +kernel

theorem s34_15_1536 : G33.spanB (G33.checked g34_15 l34_15) 1536 128 = true := by decide +kernel

theorem e34_15 : ∀ j, j < 1664 → G33.checked g34_15 l34_15 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s34_15_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s34_15_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s34_15_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s34_15_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s34_15_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s34_15_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s34_15_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s34_15_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s34_15_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s34_15_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s34_15_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s34_15_1408 (by omega) (by omega)
  exact G33.readSpan s34_15_1536 (by omega) (by omega)

theorem shut34_15 : G33.Shut 11 (34, 15) :=
  G33.finish (G33.packCert g34_15 a34_15 e34_15) (by
    intro t ht
    simp [l34_15] at ht)

end QEG

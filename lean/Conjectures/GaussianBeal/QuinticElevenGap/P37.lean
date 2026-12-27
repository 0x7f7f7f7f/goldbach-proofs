import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 26+21i, 26+22i, 26+23i, 26+24i, 26+25i, 26+26i, 27+0i, 27+1i, 27+2i, 27+3i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g26_21 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 6648789004⟩,
  ⟨37, 31, 10, 18260110379⟩,
  ⟨61, 11, 9, 227401621985423408⟩,
  ⟨61, 50, 9, 1229485310019217672⟩,
  ⟨73, 27, 9, 7638467513223500274515⟩,
  ⟨73, 46, 9, 1411248103568632422181⟩,
  ⟨97, 22, 9, 16596799681247298847411634304⟩,
  ⟨97, 75, 9, 43511998684271588259557345938⟩,
  ⟨109, 33, 8, 609428635648191612111003468475776⟩,
  ⟨109, 76, 8, 451284697686327999375553054408742⟩,
  ⟨157, 28, 8, 23675519729265248195728420868109047428322173405⟩,
  ⟨157, 129, 8, 99468219733387531960228347034070811285299724352⟩,
  ⟨181, 19, 8, 100605586157071638185616472155404489214421919334400⟩,
  ⟨181, 162, 8, 342310225503285388941857261554363593192032877315226376⟩,
  ⟨193, 81, 8, 3264988233593659811793653599903177587901908548783238682672⟩,
  ⟨193, 112, 8, 1374702530254548827674180347155331018587541706143649244864⟩,
  ⟨229, 107, 7, 633619900869492398953923767063397425924922229296801623194271707982401⟩,
  ⟨229, 122, 7, 449955897708028545197946526179766626000536177872874131374747040918912⟩]

def l26_21 : List (Nat × Nat) := []

theorem a26_21 : (g26_21).all (G33.approved 26 21 11) = true := by decide +kernel

theorem s26_21_0 : G33.spanB (G33.checked g26_21 l26_21) 0 128 = true := by decide +kernel

theorem s26_21_128 : G33.spanB (G33.checked g26_21 l26_21) 128 128 = true := by decide +kernel

theorem s26_21_256 : G33.spanB (G33.checked g26_21 l26_21) 256 128 = true := by decide +kernel

theorem s26_21_384 : G33.spanB (G33.checked g26_21 l26_21) 384 128 = true := by decide +kernel

theorem s26_21_512 : G33.spanB (G33.checked g26_21 l26_21) 512 128 = true := by decide +kernel

theorem s26_21_640 : G33.spanB (G33.checked g26_21 l26_21) 640 128 = true := by decide +kernel

theorem s26_21_768 : G33.spanB (G33.checked g26_21 l26_21) 768 128 = true := by decide +kernel

theorem s26_21_896 : G33.spanB (G33.checked g26_21 l26_21) 896 128 = true := by decide +kernel

theorem s26_21_1024 : G33.spanB (G33.checked g26_21 l26_21) 1024 128 = true := by decide +kernel

theorem s26_21_1152 : G33.spanB (G33.checked g26_21 l26_21) 1152 128 = true := by decide +kernel

theorem s26_21_1280 : G33.spanB (G33.checked g26_21 l26_21) 1280 128 = true := by decide +kernel

theorem s26_21_1408 : G33.spanB (G33.checked g26_21 l26_21) 1408 128 = true := by decide +kernel

theorem s26_21_1536 : G33.spanB (G33.checked g26_21 l26_21) 1536 128 = true := by decide +kernel

theorem e26_21 : ∀ j, j < 1664 → G33.checked g26_21 l26_21 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s26_21_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s26_21_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s26_21_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s26_21_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s26_21_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s26_21_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s26_21_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s26_21_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s26_21_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s26_21_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s26_21_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s26_21_1408 (by omega) (by omega)
  exact G33.readSpan s26_21_1536 (by omega) (by omega)

theorem shut26_21 : G33.Shut 11 (26, 21) :=
  G33.finish (G33.packCert g26_21 a26_21 e26_21) (by
    intro t ht
    simp [l26_21] at ht)

def g26_22 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 99053997589⟩,
  ⟨37, 31, 10, 29356015634⟩,
  ⟨61, 11, 9, 1899391567901773945⟩,
  ⟨61, 50, 9, 1337717523566825613⟩,
  ⟨73, 27, 9, 215192750293779493250⟩,
  ⟨73, 46, 9, 11309735114307971424⟩,
  ⟨97, 22, 9, 35049380573128481008218290248⟩,
  ⟨97, 75, 9, 1407690537185491805625159889⟩,
  ⟨109, 33, 8, 16642257227175271927845246105698⟩,
  ⟨109, 76, 8, 506501370916866443328265730147665⟩,
  ⟨157, 28, 8, 84943676130053509047824630074375896013963094281⟩,
  ⟨157, 129, 8, 151491938626855916565114084202950293256810202122⟩,
  ⟨181, 19, 8, 1934000914882118693097998265347398407798225989670277205⟩,
  ⟨181, 162, 8, 1647031066376601586481561332022558236661581743269943909⟩,
  ⟨193, 81, 8, 3894130149719934384988764480880185937872142551082232447761⟩,
  ⟨193, 112, 8, 6280645635734246272703049821441382404311180190876548881068⟩,
  ⟨229, 107, 7, 493337086307718424152160507653063146912770798086608952696339937190370⟩]

def l26_22 : List (Nat × Nat) := []

theorem a26_22 : (g26_22).all (G33.approved 26 22 11) = true := by decide +kernel

theorem s26_22_0 : G33.spanB (G33.checked g26_22 l26_22) 0 128 = true := by decide +kernel

theorem s26_22_128 : G33.spanB (G33.checked g26_22 l26_22) 128 128 = true := by decide +kernel

theorem s26_22_256 : G33.spanB (G33.checked g26_22 l26_22) 256 128 = true := by decide +kernel

theorem s26_22_384 : G33.spanB (G33.checked g26_22 l26_22) 384 128 = true := by decide +kernel

theorem s26_22_512 : G33.spanB (G33.checked g26_22 l26_22) 512 128 = true := by decide +kernel

theorem s26_22_640 : G33.spanB (G33.checked g26_22 l26_22) 640 128 = true := by decide +kernel

theorem s26_22_768 : G33.spanB (G33.checked g26_22 l26_22) 768 128 = true := by decide +kernel

theorem s26_22_896 : G33.spanB (G33.checked g26_22 l26_22) 896 128 = true := by decide +kernel

theorem s26_22_1024 : G33.spanB (G33.checked g26_22 l26_22) 1024 128 = true := by decide +kernel

theorem s26_22_1152 : G33.spanB (G33.checked g26_22 l26_22) 1152 128 = true := by decide +kernel

theorem s26_22_1280 : G33.spanB (G33.checked g26_22 l26_22) 1280 128 = true := by decide +kernel

theorem s26_22_1408 : G33.spanB (G33.checked g26_22 l26_22) 1408 128 = true := by decide +kernel

theorem s26_22_1536 : G33.spanB (G33.checked g26_22 l26_22) 1536 128 = true := by decide +kernel

theorem e26_22 : ∀ j, j < 1664 → G33.checked g26_22 l26_22 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s26_22_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s26_22_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s26_22_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s26_22_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s26_22_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s26_22_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s26_22_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s26_22_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s26_22_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s26_22_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s26_22_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s26_22_1408 (by omega) (by omega)
  exact G33.readSpan s26_22_1536 (by omega) (by omega)

theorem shut26_22 : G33.Shut 11 (26, 22) :=
  G33.finish (G33.packCert g26_22 a26_22 e26_22) (by
    intro t ht
    simp [l26_22] at ht)

def g26_23 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 40139601664⟩,
  ⟨37, 31, 10, 104258352273⟩,
  ⟨61, 11, 9, 2186671777297472330⟩,
  ⟨61, 50, 9, 108475105466098852⟩,
  ⟨73, 27, 9, 2068636702444840593927⟩,
  ⟨73, 46, 9, 1296701423000696435908⟩,
  ⟨97, 22, 9, 79315319644837829467618476325⟩,
  ⟨97, 75, 9, 11663419868496300269275219434⟩,
  ⟨109, 33, 8, 381367450436453319373476274618552⟩,
  ⟨109, 76, 8, 206205250904079884900161323837448⟩,
  ⟨157, 28, 8, 116612002691435887632469696966771805399630351220⟩,
  ⟨157, 129, 8, 25872378932048817704008294020171332603486964292⟩,
  ⟨181, 19, 8, 1538727328649916669656289674608527339459437117544110112⟩,
  ⟨181, 162, 8, 1940717558308754276076055025450811572816259999962056369⟩,
  ⟨193, 81, 8, 787420065760734481059375863032784158131516323961670474056⟩,
  ⟨193, 112, 8, 6444645209893645278234295038383054372316310397404535873600⟩,
  ⟨229, 107, 7, 1007491637152092479233686984895699265356038786862221683178321621029⟩,
  ⟨229, 122, 7, 277089961599483759254538234760798377007260484966812560886937806587777⟩]

def l26_23 : List (Nat × Nat) := []

theorem a26_23 : (g26_23).all (G33.approved 26 23 11) = true := by decide +kernel

theorem s26_23_0 : G33.spanB (G33.checked g26_23 l26_23) 0 128 = true := by decide +kernel

theorem s26_23_128 : G33.spanB (G33.checked g26_23 l26_23) 128 128 = true := by decide +kernel

theorem s26_23_256 : G33.spanB (G33.checked g26_23 l26_23) 256 128 = true := by decide +kernel

theorem s26_23_384 : G33.spanB (G33.checked g26_23 l26_23) 384 128 = true := by decide +kernel

theorem s26_23_512 : G33.spanB (G33.checked g26_23 l26_23) 512 128 = true := by decide +kernel

theorem s26_23_640 : G33.spanB (G33.checked g26_23 l26_23) 640 128 = true := by decide +kernel

theorem s26_23_768 : G33.spanB (G33.checked g26_23 l26_23) 768 128 = true := by decide +kernel

theorem s26_23_896 : G33.spanB (G33.checked g26_23 l26_23) 896 128 = true := by decide +kernel

theorem s26_23_1024 : G33.spanB (G33.checked g26_23 l26_23) 1024 128 = true := by decide +kernel

theorem s26_23_1152 : G33.spanB (G33.checked g26_23 l26_23) 1152 128 = true := by decide +kernel

theorem s26_23_1280 : G33.spanB (G33.checked g26_23 l26_23) 1280 128 = true := by decide +kernel

theorem s26_23_1408 : G33.spanB (G33.checked g26_23 l26_23) 1408 128 = true := by decide +kernel

theorem s26_23_1536 : G33.spanB (G33.checked g26_23 l26_23) 1536 128 = true := by decide +kernel

theorem e26_23 : ∀ j, j < 1664 → G33.checked g26_23 l26_23 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s26_23_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s26_23_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s26_23_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s26_23_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s26_23_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s26_23_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s26_23_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s26_23_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s26_23_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s26_23_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s26_23_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s26_23_1408 (by omega) (by omega)
  exact G33.readSpan s26_23_1536 (by omega) (by omega)

theorem shut26_23 : G33.Shut 11 (26, 23) :=
  G33.finish (G33.packCert g26_23 a26_23 e26_23) (by
    intro t ht
    simp [l26_23] at ht)

def g26_24 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 9742504996⟩,
  ⟨37, 31, 10, 71555327024⟩,
  ⟨61, 11, 9, 1764877223814909272⟩,
  ⟨61, 50, 9, 72058043671751936⟩,
  ⟨73, 27, 9, 60571629494693054529⟩,
  ⟨73, 46, 9, 6826606703815942367232⟩,
  ⟨97, 22, 9, 120985367535822317944806848523⟩,
  ⟨97, 75, 9, 3880077524239547239233259908⟩,
  ⟨109, 33, 8, 25569310481363634206547344628769⟩,
  ⟨109, 76, 8, 7731163579137463670203572158854⟩,
  ⟨157, 28, 8, 92081356032988624942651039804139593374809743760⟩,
  ⟨157, 129, 8, 253109451623979422855683630893211514248070214⟩,
  ⟨181, 19, 8, 2305060107113667266099062386305788129014613343850516608⟩,
  ⟨181, 162, 8, 2161605545153936234349178269309810540449399303205614911⟩,
  ⟨193, 81, 8, 1778080162545594493067004857521277551402449373045442732432⟩,
  ⟨193, 112, 8, 219734475749293117151774021906523430239138036861538341008⟩,
  ⟨229, 107, 7, 1059811841241491484434486011727204101441413020625012227786316206184⟩]

def l26_24 : List (Nat × Nat) := []

theorem a26_24 : (g26_24).all (G33.approved 26 24 11) = true := by decide +kernel

theorem s26_24_0 : G33.spanB (G33.checked g26_24 l26_24) 0 128 = true := by decide +kernel

theorem s26_24_128 : G33.spanB (G33.checked g26_24 l26_24) 128 128 = true := by decide +kernel

theorem s26_24_256 : G33.spanB (G33.checked g26_24 l26_24) 256 128 = true := by decide +kernel

theorem s26_24_384 : G33.spanB (G33.checked g26_24 l26_24) 384 128 = true := by decide +kernel

theorem s26_24_512 : G33.spanB (G33.checked g26_24 l26_24) 512 128 = true := by decide +kernel

theorem s26_24_640 : G33.spanB (G33.checked g26_24 l26_24) 640 128 = true := by decide +kernel

theorem s26_24_768 : G33.spanB (G33.checked g26_24 l26_24) 768 128 = true := by decide +kernel

theorem s26_24_896 : G33.spanB (G33.checked g26_24 l26_24) 896 128 = true := by decide +kernel

theorem s26_24_1024 : G33.spanB (G33.checked g26_24 l26_24) 1024 128 = true := by decide +kernel

theorem s26_24_1152 : G33.spanB (G33.checked g26_24 l26_24) 1152 128 = true := by decide +kernel

theorem s26_24_1280 : G33.spanB (G33.checked g26_24 l26_24) 1280 128 = true := by decide +kernel

theorem s26_24_1408 : G33.spanB (G33.checked g26_24 l26_24) 1408 128 = true := by decide +kernel

theorem s26_24_1536 : G33.spanB (G33.checked g26_24 l26_24) 1536 128 = true := by decide +kernel

theorem e26_24 : ∀ j, j < 1664 → G33.checked g26_24 l26_24 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s26_24_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s26_24_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s26_24_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s26_24_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s26_24_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s26_24_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s26_24_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s26_24_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s26_24_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s26_24_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s26_24_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s26_24_1408 (by omega) (by omega)
  exact G33.readSpan s26_24_1536 (by omega) (by omega)

theorem shut26_24 : G33.Shut 11 (26, 24) :=
  G33.finish (G33.packCert g26_24 a26_24 e26_24) (by
    intro t ht
    simp [l26_24] at ht)

def g26_25 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 92646592514⟩,
  ⟨37, 31, 10, 96276644108⟩,
  ⟨61, 11, 9, 703134456154546388⟩,
  ⟨61, 50, 9, 1752474268973154392⟩,
  ⟨73, 27, 9, 2405575522276334126092⟩,
  ⟨73, 46, 9, 5405527654548002844419⟩,
  ⟨97, 22, 9, 11535575195864282903063429448⟩,
  ⟨97, 75, 9, 24784922938697845911251543170⟩,
  ⟨109, 33, 8, 20369549345152198503539020936458⟩,
  ⟨109, 76, 8, 387026203330745492358455927798⟩,
  ⟨157, 28, 8, 91399083060172274306631395310571152585934390785⟩,
  ⟨157, 129, 8, 10834248528147444827066023000016749891110966493⟩,
  ⟨181, 19, 8, 188842700046689311123038176198453683974014080605656389⟩,
  ⟨181, 162, 8, 54235642428971553298404485607279390686091494160358656⟩,
  ⟨193, 81, 8, 1582472690790838842535505875244893180201631818021903696567⟩,
  ⟨193, 112, 8, 4145623481490651212814992264825206784847441811595785392191⟩,
  ⟨229, 107, 7, 14336153608325984597537103450524413296481797427723987070121943529654⟩,
  ⟨229, 122, 7, 472787770697231100331606079048634935648986251264411550421969673389696⟩,
  ⟨241, 64, 7, 1802118566969176543553255458886570165381171683710055809092323788181306657⟩,
  ⟨241, 177, 7, 1680747805324902325497924291326305787496982645600703460230119045699012102⟩,
  ⟨277, 60, 7, 152027654978100406790805193770047358927397488439809664753945251899381718999171203586⟩]

def l26_25 : List (Nat × Nat) := []

theorem a26_25 : (g26_25).all (G33.approved 26 25 11) = true := by decide +kernel

theorem s26_25_0 : G33.spanB (G33.checked g26_25 l26_25) 0 128 = true := by decide +kernel

theorem s26_25_128 : G33.spanB (G33.checked g26_25 l26_25) 128 128 = true := by decide +kernel

theorem s26_25_256 : G33.spanB (G33.checked g26_25 l26_25) 256 128 = true := by decide +kernel

theorem s26_25_384 : G33.spanB (G33.checked g26_25 l26_25) 384 128 = true := by decide +kernel

theorem s26_25_512 : G33.spanB (G33.checked g26_25 l26_25) 512 128 = true := by decide +kernel

theorem s26_25_640 : G33.spanB (G33.checked g26_25 l26_25) 640 128 = true := by decide +kernel

theorem s26_25_768 : G33.spanB (G33.checked g26_25 l26_25) 768 128 = true := by decide +kernel

theorem s26_25_896 : G33.spanB (G33.checked g26_25 l26_25) 896 128 = true := by decide +kernel

theorem s26_25_1024 : G33.spanB (G33.checked g26_25 l26_25) 1024 128 = true := by decide +kernel

theorem s26_25_1152 : G33.spanB (G33.checked g26_25 l26_25) 1152 128 = true := by decide +kernel

theorem s26_25_1280 : G33.spanB (G33.checked g26_25 l26_25) 1280 128 = true := by decide +kernel

theorem s26_25_1408 : G33.spanB (G33.checked g26_25 l26_25) 1408 128 = true := by decide +kernel

theorem s26_25_1536 : G33.spanB (G33.checked g26_25 l26_25) 1536 128 = true := by decide +kernel

theorem e26_25 : ∀ j, j < 1664 → G33.checked g26_25 l26_25 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s26_25_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s26_25_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s26_25_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s26_25_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s26_25_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s26_25_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s26_25_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s26_25_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s26_25_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s26_25_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s26_25_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s26_25_1408 (by omega) (by omega)
  exact G33.readSpan s26_25_1536 (by omega) (by omega)

theorem shut26_25 : G33.Shut 11 (26, 25) :=
  G33.finish (G33.packCert g26_25 a26_25 e26_25) (by
    intro t ht
    simp [l26_25] at ht)

def g26_26 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 73358778790⟩,
  ⟨37, 31, 10, 20804803056⟩,
  ⟨61, 11, 9, 38299706551699844⟩,
  ⟨61, 50, 9, 1373745221078200328⟩,
  ⟨73, 27, 9, 4727213260444483524768⟩,
  ⟨73, 46, 9, 2827013329070809191136⟩,
  ⟨97, 22, 9, 1559541798184799316178179944⟩,
  ⟨97, 75, 9, 91803207086048836858889118804⟩,
  ⟨109, 33, 8, 90325443959182476842817722278800⟩,
  ⟨109, 76, 8, 46220039428172553364249499969042⟩,
  ⟨157, 28, 8, 94222265252988750906292634897054978858224243304⟩,
  ⟨157, 129, 8, 51522389374039025155333607042327527384168544530⟩,
  ⟨181, 19, 8, 2299601510564849980866044387065095914383901652105921026⟩,
  ⟨181, 162, 8, 1944543462224120279229943634319303714696395027375882384⟩,
  ⟨193, 81, 8, 9709988527614225947550211776647866922985171082538433856833⟩,
  ⟨193, 112, 8, 10201490400222569821740169574459876773477898033398795114257⟩,
  ⟨229, 107, 7, 273635954532355648089272093681459069884666147462217535174097334735985⟩,
  ⟨229, 122, 7, 269616541851320114908734438940016737189024769043825502303693878915853⟩]

def l26_26 : List (Nat × Nat) := []

theorem a26_26 : (g26_26).all (G33.approved 26 26 11) = true := by decide +kernel

theorem s26_26_0 : G33.spanB (G33.checked g26_26 l26_26) 0 128 = true := by decide +kernel

theorem s26_26_128 : G33.spanB (G33.checked g26_26 l26_26) 128 128 = true := by decide +kernel

theorem s26_26_256 : G33.spanB (G33.checked g26_26 l26_26) 256 128 = true := by decide +kernel

theorem s26_26_384 : G33.spanB (G33.checked g26_26 l26_26) 384 128 = true := by decide +kernel

theorem s26_26_512 : G33.spanB (G33.checked g26_26 l26_26) 512 128 = true := by decide +kernel

theorem s26_26_640 : G33.spanB (G33.checked g26_26 l26_26) 640 128 = true := by decide +kernel

theorem s26_26_768 : G33.spanB (G33.checked g26_26 l26_26) 768 128 = true := by decide +kernel

theorem s26_26_896 : G33.spanB (G33.checked g26_26 l26_26) 896 128 = true := by decide +kernel

theorem s26_26_1024 : G33.spanB (G33.checked g26_26 l26_26) 1024 128 = true := by decide +kernel

theorem s26_26_1152 : G33.spanB (G33.checked g26_26 l26_26) 1152 128 = true := by decide +kernel

theorem s26_26_1280 : G33.spanB (G33.checked g26_26 l26_26) 1280 128 = true := by decide +kernel

theorem s26_26_1408 : G33.spanB (G33.checked g26_26 l26_26) 1408 128 = true := by decide +kernel

theorem s26_26_1536 : G33.spanB (G33.checked g26_26 l26_26) 1536 128 = true := by decide +kernel

theorem e26_26 : ∀ j, j < 1664 → G33.checked g26_26 l26_26 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s26_26_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s26_26_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s26_26_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s26_26_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s26_26_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s26_26_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s26_26_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s26_26_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s26_26_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s26_26_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s26_26_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s26_26_1408 (by omega) (by omega)
  exact G33.readSpan s26_26_1536 (by omega) (by omega)

theorem shut26_26 : G33.Shut 11 (26, 26) :=
  G33.finish (G33.packCert g26_26 a26_26 e26_26) (by
    intro t ht
    simp [l26_26] at ht)

def g27_0 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 43420090939⟩,
  ⟨37, 31, 10, 43420090939⟩,
  ⟨61, 11, 9, 1239618005210603529⟩,
  ⟨61, 50, 9, 1239618005210603529⟩,
  ⟨73, 27, 9, 1256724517122068481097⟩,
  ⟨73, 46, 9, 1256724517122068481097⟩,
  ⟨97, 22, 9, 1407690537185491805625159889⟩,
  ⟨97, 75, 9, 1407690537185491805625159889⟩,
  ⟨109, 33, 8, 490633186908719840535977849264373⟩,
  ⟨109, 76, 8, 490633186908719840535977849264373⟩,
  ⟨157, 28, 8, 6739851408741242331764316286319873353404395557⟩,
  ⟨157, 129, 8, 6739851408741242331764316286319873353404395557⟩,
  ⟨181, 19, 8, 1595386196118606507400497930032303108720876493180407137⟩,
  ⟨181, 162, 8, 1595386196118606507400497930032303108720876493180407137⟩,
  ⟨193, 81, 8, 3200642567499071051159648242524581474345761425140964926597⟩,
  ⟨193, 112, 8, 3200642567499071051159648242524581474345761425140964926597⟩,
  ⟨229, 107, 7, 33780710952133211790101518789482159828366339022481751695132747169859⟩,
  ⟨229, 122, 7, 33780710952133211790101518789482159828366339022481751695132747169859⟩,
  ⟨241, 64, 7, 1729708444129829509815276260267525073883899298771194353922129456215265347⟩,
  ⟨241, 177, 7, 1729708444129829509815276260267525073883899298771194353922129456215265347⟩,
  ⟨277, 60, 7, 7981321241277537559705140835680905800112875804484685627396698377411427376102899741⟩]

def l27_0 : List (Nat × Nat) := [(13307, 13307), (15494, 13307)]

theorem a27_0 : (g27_0).all (G33.approved 27 0 11) = true := by decide +kernel

theorem s27_0_0 : G33.spanB (G33.checked g27_0 l27_0) 0 128 = true := by decide +kernel

theorem s27_0_128 : G33.spanB (G33.checked g27_0 l27_0) 128 128 = true := by decide +kernel

theorem s27_0_256 : G33.spanB (G33.checked g27_0 l27_0) 256 128 = true := by decide +kernel

theorem s27_0_384 : G33.spanB (G33.checked g27_0 l27_0) 384 128 = true := by decide +kernel

theorem s27_0_512 : G33.spanB (G33.checked g27_0 l27_0) 512 128 = true := by decide +kernel

theorem s27_0_640 : G33.spanB (G33.checked g27_0 l27_0) 640 128 = true := by decide +kernel

theorem s27_0_768 : G33.spanB (G33.checked g27_0 l27_0) 768 128 = true := by decide +kernel

theorem s27_0_896 : G33.spanB (G33.checked g27_0 l27_0) 896 128 = true := by decide +kernel

theorem s27_0_1024 : G33.spanB (G33.checked g27_0 l27_0) 1024 128 = true := by decide +kernel

theorem s27_0_1152 : G33.spanB (G33.checked g27_0 l27_0) 1152 128 = true := by decide +kernel

theorem s27_0_1280 : G33.spanB (G33.checked g27_0 l27_0) 1280 128 = true := by decide +kernel

theorem s27_0_1408 : G33.spanB (G33.checked g27_0 l27_0) 1408 128 = true := by decide +kernel

theorem s27_0_1536 : G33.spanB (G33.checked g27_0 l27_0) 1536 128 = true := by decide +kernel

theorem e27_0 : ∀ j, j < 1664 → G33.checked g27_0 l27_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s27_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s27_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s27_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s27_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s27_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s27_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s27_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s27_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s27_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s27_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s27_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s27_0_1408 (by omega) (by omega)
  exact G33.readSpan s27_0_1536 (by omega) (by omega)

theorem shut27_0 : G33.Shut 11 (27, 0) :=
  G33.finish (G33.packCert g27_0 a27_0 e27_0) (by
    intro t ht
    simp only [l27_0, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl
    · unfold G33.Costs; exact ⟨0, 0, by norm_num, by norm_num⟩
    · unfold G33.Costs; exact ⟨81, 0, by norm_num, by norm_num⟩)

def g27_1 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 51666259040⟩,
  ⟨37, 31, 10, 996165284⟩,
  ⟨61, 11, 9, 1276035479590248621⟩,
  ⟨61, 50, 9, 289180989854859826⟩,
  ⟨73, 27, 9, 2827013329070809191136⟩,
  ⟨73, 46, 9, 6041388139249378920331⟩,
  ⟨97, 22, 9, 43511998684271588259557345938⟩,
  ⟨97, 75, 9, 11663419868496300269275219434⟩,
  ⟨109, 33, 8, 123499867617806487766967459545154⟩,
  ⟨109, 76, 8, 397979161447889630890724368319836⟩,
  ⟨157, 28, 8, 45762680856417707029812792885754855800472642356⟩,
  ⟨157, 129, 8, 102552868538451587513692841731604528369482335267⟩,
  ⟨181, 19, 8, 1532031646654902593147148521239227841220269230801921⟩,
  ⟨181, 162, 8, 1532607465554217686073203018310197479170397791448989827⟩,
  ⟨193, 81, 8, 1232180427019142599926752727194498273762498456306379444608⟩,
  ⟨193, 112, 8, 10038810034455471119810079875965810777545487795758385262932⟩,
  ⟨229, 107, 7, 208098747151491922513702718692469984218292244177861468723768453568738⟩,
  ⟨229, 122, 7, 1898123485152742033307254275204658932933193788013728519346869783964⟩]

def l27_1 : List (Nat × Nat) := []

theorem a27_1 : (g27_1).all (G33.approved 27 1 11) = true := by decide +kernel

theorem s27_1_0 : G33.spanB (G33.checked g27_1 l27_1) 0 128 = true := by decide +kernel

theorem s27_1_128 : G33.spanB (G33.checked g27_1 l27_1) 128 128 = true := by decide +kernel

theorem s27_1_256 : G33.spanB (G33.checked g27_1 l27_1) 256 128 = true := by decide +kernel

theorem s27_1_384 : G33.spanB (G33.checked g27_1 l27_1) 384 128 = true := by decide +kernel

theorem s27_1_512 : G33.spanB (G33.checked g27_1 l27_1) 512 128 = true := by decide +kernel

theorem s27_1_640 : G33.spanB (G33.checked g27_1 l27_1) 640 128 = true := by decide +kernel

theorem s27_1_768 : G33.spanB (G33.checked g27_1 l27_1) 768 128 = true := by decide +kernel

theorem s27_1_896 : G33.spanB (G33.checked g27_1 l27_1) 896 128 = true := by decide +kernel

theorem s27_1_1024 : G33.spanB (G33.checked g27_1 l27_1) 1024 128 = true := by decide +kernel

theorem s27_1_1152 : G33.spanB (G33.checked g27_1 l27_1) 1152 128 = true := by decide +kernel

theorem s27_1_1280 : G33.spanB (G33.checked g27_1 l27_1) 1280 128 = true := by decide +kernel

theorem s27_1_1408 : G33.spanB (G33.checked g27_1 l27_1) 1408 128 = true := by decide +kernel

theorem s27_1_1536 : G33.spanB (G33.checked g27_1 l27_1) 1536 128 = true := by decide +kernel

theorem e27_1 : ∀ j, j < 1664 → G33.checked g27_1 l27_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s27_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s27_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s27_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s27_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s27_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s27_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s27_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s27_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s27_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s27_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s27_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s27_1_1408 (by omega) (by omega)
  exact G33.readSpan s27_1_1536 (by omega) (by omega)

theorem shut27_1 : G33.Shut 11 (27, 1) :=
  G33.finish (G33.packCert g27_1 a27_1 e27_1) (by
    intro t ht
    simp [l27_1] at ht)

def g27_2 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 112495597832⟩,
  ⟨37, 31, 10, 38836324496⟩,
  ⟨61, 11, 9, 216317917686509568⟩,
  ⟨61, 50, 9, 468520613507764870⟩,
  ⟨73, 27, 9, 5405527654548002844419⟩,
  ⟨73, 46, 9, 1337727298461317206153⟩,
  ⟨97, 22, 9, 54481471383953123584844139558⟩,
  ⟨97, 75, 9, 3880077524239547239233259908⟩,
  ⟨109, 33, 8, 15312124179297113903858483540073⟩,
  ⟨109, 76, 8, 270488834809631834163268087287172⟩,
  ⟨157, 28, 8, 51522389374039025155333607042327527384168544530⟩,
  ⟨157, 129, 8, 117080722651824928168735947856846338473521750077⟩,
  ⟨181, 19, 8, 315240062879009645791644426631454663392789808873154060⟩,
  ⟨181, 162, 8, 342310225503285388941857261554363593192032877315226376⟩,
  ⟨193, 81, 8, 6674145292680743567220549664748869080793366556001518840086⟩,
  ⟨193, 112, 8, 7895515830508997807818709571966378424963373891595595844416⟩,
  ⟨229, 107, 7, 539206959761779546438804539769601890458930792786330111612141692322002⟩,
  ⟨229, 122, 7, 232201731103506825005334136813895889594715477646742635087978098312133⟩]

def l27_2 : List (Nat × Nat) := []

theorem a27_2 : (g27_2).all (G33.approved 27 2 11) = true := by decide +kernel

theorem s27_2_0 : G33.spanB (G33.checked g27_2 l27_2) 0 128 = true := by decide +kernel

theorem s27_2_128 : G33.spanB (G33.checked g27_2 l27_2) 128 128 = true := by decide +kernel

theorem s27_2_256 : G33.spanB (G33.checked g27_2 l27_2) 256 128 = true := by decide +kernel

theorem s27_2_384 : G33.spanB (G33.checked g27_2 l27_2) 384 128 = true := by decide +kernel

theorem s27_2_512 : G33.spanB (G33.checked g27_2 l27_2) 512 128 = true := by decide +kernel

theorem s27_2_640 : G33.spanB (G33.checked g27_2 l27_2) 640 128 = true := by decide +kernel

theorem s27_2_768 : G33.spanB (G33.checked g27_2 l27_2) 768 128 = true := by decide +kernel

theorem s27_2_896 : G33.spanB (G33.checked g27_2 l27_2) 896 128 = true := by decide +kernel

theorem s27_2_1024 : G33.spanB (G33.checked g27_2 l27_2) 1024 128 = true := by decide +kernel

theorem s27_2_1152 : G33.spanB (G33.checked g27_2 l27_2) 1152 128 = true := by decide +kernel

theorem s27_2_1280 : G33.spanB (G33.checked g27_2 l27_2) 1280 128 = true := by decide +kernel

theorem s27_2_1408 : G33.spanB (G33.checked g27_2 l27_2) 1408 128 = true := by decide +kernel

theorem s27_2_1536 : G33.spanB (G33.checked g27_2 l27_2) 1536 128 = true := by decide +kernel

theorem e27_2 : ∀ j, j < 1664 → G33.checked g27_2 l27_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s27_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s27_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s27_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s27_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s27_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s27_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s27_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s27_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s27_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s27_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s27_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s27_2_1408 (by omega) (by omega)
  exact G33.readSpan s27_2_1536 (by omega) (by omega)

theorem shut27_2 : G33.Shut 11 (27, 2) :=
  G33.finish (G33.packCert g27_2 a27_2 e27_2) (by
    intro t ht
    simp [l27_2] at ht)

def g27_3 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 6189514833⟩,
  ⟨37, 31, 10, 68766995050⟩,
  ⟨61, 11, 9, 1195726597358092429⟩,
  ⟨61, 50, 9, 12790083061022752⟩,
  ⟨73, 27, 9, 6826606703815942367232⟩,
  ⟨73, 46, 9, 537558683001046698596⟩,
  ⟨97, 22, 9, 52634241268127122303295240880⟩,
  ⟨97, 75, 9, 24784922938697845911251543170⟩,
  ⟨109, 33, 8, 35835295885945669938381756179591⟩,
  ⟨109, 76, 8, 81867544214124593263320411220676⟩,
  ⟨157, 28, 8, 10834248528147444827066023000016749891110966493⟩,
  ⟨157, 129, 8, 148837118838990163529424955224296534006054258690⟩,
  ⟨181, 19, 8, 1544667226939457698503195839408395316871161199612133602⟩,
  ⟨181, 162, 8, 1647031066376601586481561332022558236661581743269943909⟩,
  ⟨193, 81, 8, 1037627094374281382588857057801224379815805964908916969098⟩,
  ⟨193, 112, 8, 6494800004831506968033750453559156985278536602319003425641⟩,
  ⟨229, 107, 7, 338054414611422788311890752505170416447840760219001028415649354224604⟩]

def l27_3 : List (Nat × Nat) := []

theorem a27_3 : (g27_3).all (G33.approved 27 3 11) = true := by decide +kernel

theorem s27_3_0 : G33.spanB (G33.checked g27_3 l27_3) 0 128 = true := by decide +kernel

theorem s27_3_128 : G33.spanB (G33.checked g27_3 l27_3) 128 128 = true := by decide +kernel

theorem s27_3_256 : G33.spanB (G33.checked g27_3 l27_3) 256 128 = true := by decide +kernel

theorem s27_3_384 : G33.spanB (G33.checked g27_3 l27_3) 384 128 = true := by decide +kernel

theorem s27_3_512 : G33.spanB (G33.checked g27_3 l27_3) 512 128 = true := by decide +kernel

theorem s27_3_640 : G33.spanB (G33.checked g27_3 l27_3) 640 128 = true := by decide +kernel

theorem s27_3_768 : G33.spanB (G33.checked g27_3 l27_3) 768 128 = true := by decide +kernel

theorem s27_3_896 : G33.spanB (G33.checked g27_3 l27_3) 896 128 = true := by decide +kernel

theorem s27_3_1024 : G33.spanB (G33.checked g27_3 l27_3) 1024 128 = true := by decide +kernel

theorem s27_3_1152 : G33.spanB (G33.checked g27_3 l27_3) 1152 128 = true := by decide +kernel

theorem s27_3_1280 : G33.spanB (G33.checked g27_3 l27_3) 1280 128 = true := by decide +kernel

theorem s27_3_1408 : G33.spanB (G33.checked g27_3 l27_3) 1408 128 = true := by decide +kernel

theorem s27_3_1536 : G33.spanB (G33.checked g27_3 l27_3) 1536 128 = true := by decide +kernel

theorem e27_3 : ∀ j, j < 1664 → G33.checked g27_3 l27_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s27_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s27_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s27_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s27_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s27_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s27_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s27_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s27_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s27_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s27_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s27_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s27_3_1408 (by omega) (by omega)
  exact G33.readSpan s27_3_1536 (by omega) (by omega)

theorem shut27_3 : G33.Shut 11 (27, 3) :=
  G33.finish (G33.packCert g27_3 a27_3 e27_3) (by
    intro t ht
    simp [l27_3] at ht)

end QEG

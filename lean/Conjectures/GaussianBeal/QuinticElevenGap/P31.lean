import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 24+12i, 24+13i, 24+14i, 24+15i, 24+16i, 24+17i, 24+18i, 24+19i, 24+20i, 24+21i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g24_12 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 9742504996⟩,
  ⟨37, 31, 10, 90415661193⟩,
  ⟨61, 11, 9, 288618383766719267⟩,
  ⟨61, 50, 9, 75278037629529392⟩,
  ⟨73, 27, 9, 153054368656534031105⟩,
  ⟨73, 46, 9, 4792717408779564237459⟩,
  ⟨97, 22, 9, 1245755740652270699663333040⟩,
  ⟨97, 75, 9, 133853029458955238932417910925⟩,
  ⟨109, 33, 8, 15312124179297113903858483540073⟩,
  ⟨109, 76, 8, 83072026981828461281936474768931⟩,
  ⟨157, 28, 8, 84432191300529050790456142222058619865245346273⟩,
  ⟨157, 129, 8, 168599651255192377810703250106842277824866993305⟩,
  ⟨181, 19, 8, 193278478178331054759056252208898764949811171690587181⟩,
  ⟨181, 162, 8, 2299601510564849980866044387065095914383901652105921026⟩,
  ⟨193, 81, 8, 5596682520812991667160552999605373997148301559447587455284⟩,
  ⟨193, 112, 8, 245991774386361312126891803171606780078417923834562268176⟩,
  ⟨229, 107, 7, 195905572195312570371877431058919314270488185872476286374884649650304⟩,
  ⟨229, 122, 7, 36389332265642869509554838214429481216018123856771367215563292419333⟩]

def l24_12 : List (Nat × Nat) := []

theorem a24_12 : (g24_12).all (G33.approved 24 12 11) = true := by decide +kernel

theorem s24_12_0 : G33.spanB (G33.checked g24_12 l24_12) 0 128 = true := by decide +kernel

theorem s24_12_128 : G33.spanB (G33.checked g24_12 l24_12) 128 128 = true := by decide +kernel

theorem s24_12_256 : G33.spanB (G33.checked g24_12 l24_12) 256 128 = true := by decide +kernel

theorem s24_12_384 : G33.spanB (G33.checked g24_12 l24_12) 384 128 = true := by decide +kernel

theorem s24_12_512 : G33.spanB (G33.checked g24_12 l24_12) 512 128 = true := by decide +kernel

theorem s24_12_640 : G33.spanB (G33.checked g24_12 l24_12) 640 128 = true := by decide +kernel

theorem s24_12_768 : G33.spanB (G33.checked g24_12 l24_12) 768 128 = true := by decide +kernel

theorem s24_12_896 : G33.spanB (G33.checked g24_12 l24_12) 896 128 = true := by decide +kernel

theorem s24_12_1024 : G33.spanB (G33.checked g24_12 l24_12) 1024 128 = true := by decide +kernel

theorem s24_12_1152 : G33.spanB (G33.checked g24_12 l24_12) 1152 128 = true := by decide +kernel

theorem s24_12_1280 : G33.spanB (G33.checked g24_12 l24_12) 1280 128 = true := by decide +kernel

theorem s24_12_1408 : G33.spanB (G33.checked g24_12 l24_12) 1408 128 = true := by decide +kernel

theorem s24_12_1536 : G33.spanB (G33.checked g24_12 l24_12) 1536 128 = true := by decide +kernel

theorem e24_12 : ∀ j, j < 1664 → G33.checked g24_12 l24_12 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s24_12_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s24_12_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s24_12_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s24_12_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s24_12_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s24_12_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s24_12_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s24_12_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s24_12_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s24_12_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s24_12_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s24_12_1408 (by omega) (by omega)
  exact G33.readSpan s24_12_1536 (by omega) (by omega)

theorem shut24_12 : G33.Shut 11 (24, 12) :=
  G33.finish (G33.packCert g24_12 a24_12 e24_12) (by
    intro t ht
    simp [l24_12] at ht)

def g24_13 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 92646592514⟩,
  ⟨37, 31, 10, 123621212740⟩,
  ⟨61, 11, 9, 1373745221078200328⟩,
  ⟨61, 50, 9, 2657387869636897⟩,
  ⟨73, 27, 9, 7108071833674472001593⟩,
  ⟨73, 46, 9, 6450925638230548794⟩,
  ⟨97, 22, 9, 7583064110334916469439283667⟩,
  ⟨97, 75, 9, 5539471731418081267142199360⟩,
  ⟨109, 33, 8, 35835295885945669938381756179591⟩,
  ⟨109, 76, 8, 63125421453005259892399314375718⟩,
  ⟨157, 28, 8, 103632829174139907899781660920072638857449216036⟩,
  ⟨157, 129, 8, 48348716319575886385916301087668516671618385784⟩,
  ⟨181, 19, 8, 1245814340686705497697589136049515344814257569184874516⟩,
  ⟨181, 162, 8, 188842700046689311123038176198453683974014080605656389⟩,
  ⟨193, 81, 8, 82613944866327670186869862724916278133351046618231801857⟩,
  ⟨193, 112, 8, 654379147541578283835278772468322960160241981367716637753⟩,
  ⟨229, 107, 7, 8904752790195176109998872044704979758291757530020384027633186280972⟩,
  ⟨229, 122, 7, 278985503646529880821750344573190981785073712230586623067518209634346⟩]

def l24_13 : List (Nat × Nat) := []

theorem a24_13 : (g24_13).all (G33.approved 24 13 11) = true := by decide +kernel

theorem s24_13_0 : G33.spanB (G33.checked g24_13 l24_13) 0 128 = true := by decide +kernel

theorem s24_13_128 : G33.spanB (G33.checked g24_13 l24_13) 128 128 = true := by decide +kernel

theorem s24_13_256 : G33.spanB (G33.checked g24_13 l24_13) 256 128 = true := by decide +kernel

theorem s24_13_384 : G33.spanB (G33.checked g24_13 l24_13) 384 128 = true := by decide +kernel

theorem s24_13_512 : G33.spanB (G33.checked g24_13 l24_13) 512 128 = true := by decide +kernel

theorem s24_13_640 : G33.spanB (G33.checked g24_13 l24_13) 640 128 = true := by decide +kernel

theorem s24_13_768 : G33.spanB (G33.checked g24_13 l24_13) 768 128 = true := by decide +kernel

theorem s24_13_896 : G33.spanB (G33.checked g24_13 l24_13) 896 128 = true := by decide +kernel

theorem s24_13_1024 : G33.spanB (G33.checked g24_13 l24_13) 1024 128 = true := by decide +kernel

theorem s24_13_1152 : G33.spanB (G33.checked g24_13 l24_13) 1152 128 = true := by decide +kernel

theorem s24_13_1280 : G33.spanB (G33.checked g24_13 l24_13) 1280 128 = true := by decide +kernel

theorem s24_13_1408 : G33.spanB (G33.checked g24_13 l24_13) 1408 128 = true := by decide +kernel

theorem s24_13_1536 : G33.spanB (G33.checked g24_13 l24_13) 1536 128 = true := by decide +kernel

theorem e24_13 : ∀ j, j < 1664 → G33.checked g24_13 l24_13 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s24_13_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s24_13_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s24_13_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s24_13_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s24_13_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s24_13_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s24_13_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s24_13_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s24_13_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s24_13_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s24_13_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s24_13_1408 (by omega) (by omega)
  exact G33.readSpan s24_13_1536 (by omega) (by omega)

theorem shut24_13 : G33.Shut 11 (24, 13) :=
  G33.finish (G33.packCert g24_13 a24_13 e24_13) (by
    intro t ht
    simp [l24_13] at ht)

def g24_14 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 73358778790⟩,
  ⟨37, 31, 10, 19891106433⟩,
  ⟨61, 11, 9, 1752474268973154392⟩,
  ⟨61, 50, 9, 1193457612507842957⟩,
  ⟨73, 27, 9, 4836514934569817429824⟩,
  ⟨73, 46, 9, 2595568738776138860936⟩,
  ⟨97, 22, 9, 69614881227398585202097788232⟩,
  ⟨97, 75, 9, 114356197494416779239247005882⟩,
  ⟨109, 33, 8, 357485093366153538551667189002404⟩,
  ⟨109, 76, 8, 203040119791100419818609037750665⟩,
  ⟨157, 28, 8, 63897945229820063372796380673413857417999026180⟩,
  ⟨157, 129, 8, 171365647387128615516524860307622982867351198097⟩,
  ⟨181, 19, 8, 2698797794019514690363029343456484925206068493218089172⟩,
  ⟨181, 162, 8, 2305060107113667266099062386305788129014613343850516608⟩,
  ⟨193, 81, 8, 7928380016931740865137656718749585307208898980914647821067⟩,
  ⟨193, 112, 8, 5957085549353350051637729943252402521389494722635526982416⟩,
  ⟨229, 107, 7, 518174131622386156736705364285688908551040772208795694425934416331424⟩,
  ⟨229, 122, 7, 269917077579150097967630743199110687686335212344029570237657292671216⟩]

def l24_14 : List (Nat × Nat) := []

theorem a24_14 : (g24_14).all (G33.approved 24 14 11) = true := by decide +kernel

theorem s24_14_0 : G33.spanB (G33.checked g24_14 l24_14) 0 128 = true := by decide +kernel

theorem s24_14_128 : G33.spanB (G33.checked g24_14 l24_14) 128 128 = true := by decide +kernel

theorem s24_14_256 : G33.spanB (G33.checked g24_14 l24_14) 256 128 = true := by decide +kernel

theorem s24_14_384 : G33.spanB (G33.checked g24_14 l24_14) 384 128 = true := by decide +kernel

theorem s24_14_512 : G33.spanB (G33.checked g24_14 l24_14) 512 128 = true := by decide +kernel

theorem s24_14_640 : G33.spanB (G33.checked g24_14 l24_14) 640 128 = true := by decide +kernel

theorem s24_14_768 : G33.spanB (G33.checked g24_14 l24_14) 768 128 = true := by decide +kernel

theorem s24_14_896 : G33.spanB (G33.checked g24_14 l24_14) 896 128 = true := by decide +kernel

theorem s24_14_1024 : G33.spanB (G33.checked g24_14 l24_14) 1024 128 = true := by decide +kernel

theorem s24_14_1152 : G33.spanB (G33.checked g24_14 l24_14) 1152 128 = true := by decide +kernel

theorem s24_14_1280 : G33.spanB (G33.checked g24_14 l24_14) 1280 128 = true := by decide +kernel

theorem s24_14_1408 : G33.spanB (G33.checked g24_14 l24_14) 1408 128 = true := by decide +kernel

theorem s24_14_1536 : G33.spanB (G33.checked g24_14 l24_14) 1536 128 = true := by decide +kernel

theorem e24_14 : ∀ j, j < 1664 → G33.checked g24_14 l24_14 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s24_14_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s24_14_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s24_14_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s24_14_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s24_14_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s24_14_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s24_14_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s24_14_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s24_14_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s24_14_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s24_14_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s24_14_1408 (by omega) (by omega)
  exact G33.readSpan s24_14_1536 (by omega) (by omega)

theorem shut24_14 : G33.Shut 11 (24, 14) :=
  G33.finish (G33.packCert g24_14 a24_14 e24_14) (by
    intro t ht
    simp [l24_14] at ht)

def g24_15 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 109003164194⟩,
  ⟨37, 31, 10, 6189514833⟩,
  ⟨61, 11, 9, 72058043671751936⟩,
  ⟨61, 50, 9, 1312208762290969896⟩,
  ⟨73, 27, 9, 5522498513125297529319⟩,
  ⟨73, 46, 9, 485785401994503840768⟩,
  ⟨97, 22, 9, 19885357562818159289841123689⟩,
  ⟨97, 75, 9, 104639783245430526952011351274⟩,
  ⟨109, 33, 8, 498361488248156074004048370613252⟩,
  ⟨109, 76, 8, 93274004336369293244742506709192⟩,
  ⟨157, 28, 8, 51447827469401498658749399391664859596070526241⟩,
  ⟨157, 129, 8, 52813857261836032503677703905384050680340676651⟩,
  ⟨181, 19, 8, 503423014414298073017204255576087166807972859082702896⟩,
  ⟨181, 162, 8, 1538727328649916669656289674608527339459437117544110112⟩,
  ⟨193, 81, 8, 6417334404670056486789171743722706641352014380723989249⟩,
  ⟨193, 112, 8, 883349053876602583646793227288405675150306135932491409969⟩,
  ⟨229, 107, 7, 431367157670672127159841024197262631422430551363432665449898494670869⟩]

def l24_15 : List (Nat × Nat) := []

theorem a24_15 : (g24_15).all (G33.approved 24 15 11) = true := by decide +kernel

theorem s24_15_0 : G33.spanB (G33.checked g24_15 l24_15) 0 128 = true := by decide +kernel

theorem s24_15_128 : G33.spanB (G33.checked g24_15 l24_15) 128 128 = true := by decide +kernel

theorem s24_15_256 : G33.spanB (G33.checked g24_15 l24_15) 256 128 = true := by decide +kernel

theorem s24_15_384 : G33.spanB (G33.checked g24_15 l24_15) 384 128 = true := by decide +kernel

theorem s24_15_512 : G33.spanB (G33.checked g24_15 l24_15) 512 128 = true := by decide +kernel

theorem s24_15_640 : G33.spanB (G33.checked g24_15 l24_15) 640 128 = true := by decide +kernel

theorem s24_15_768 : G33.spanB (G33.checked g24_15 l24_15) 768 128 = true := by decide +kernel

theorem s24_15_896 : G33.spanB (G33.checked g24_15 l24_15) 896 128 = true := by decide +kernel

theorem s24_15_1024 : G33.spanB (G33.checked g24_15 l24_15) 1024 128 = true := by decide +kernel

theorem s24_15_1152 : G33.spanB (G33.checked g24_15 l24_15) 1152 128 = true := by decide +kernel

theorem s24_15_1280 : G33.spanB (G33.checked g24_15 l24_15) 1280 128 = true := by decide +kernel

theorem s24_15_1408 : G33.spanB (G33.checked g24_15 l24_15) 1408 128 = true := by decide +kernel

theorem s24_15_1536 : G33.spanB (G33.checked g24_15 l24_15) 1536 128 = true := by decide +kernel

theorem e24_15 : ∀ j, j < 1664 → G33.checked g24_15 l24_15 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s24_15_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s24_15_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s24_15_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s24_15_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s24_15_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s24_15_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s24_15_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s24_15_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s24_15_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s24_15_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s24_15_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s24_15_1408 (by omega) (by omega)
  exact G33.readSpan s24_15_1536 (by omega) (by omega)

theorem shut24_15 : G33.Shut 11 (24, 15) :=
  G33.finish (G33.packCert g24_15 a24_15 e24_15) (by
    intro t ht
    simp [l24_15] at ht)

def g24_16 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 68766995050⟩,
  ⟨37, 31, 10, 112495597832⟩,
  ⟨61, 11, 9, 108475105466098852⟩,
  ⟨61, 50, 9, 1160259719500677144⟩,
  ⟨73, 27, 9, 4429236336294633690828⟩,
  ⟨73, 46, 9, 2728316738730371187913⟩,
  ⟨97, 22, 9, 1551065606736047658585067855⟩,
  ⟨97, 75, 9, 82324330750202977733311627328⟩,
  ⟨109, 33, 8, 21234563475427803035440133499762⟩,
  ⟨109, 76, 8, 94768049934157039347237984145417⟩,
  ⟨157, 28, 8, 97231500344276907375400523525151235598838750179⟩,
  ⟨157, 129, 8, 9038510245344620851761653413970217874957164842⟩,
  ⟨181, 19, 8, 808497592943986612962760419347855823932221679981303904⟩,
  ⟨181, 162, 8, 1934000914882118693097998265347398407798225989670277205⟩,
  ⟨193, 81, 8, 4364810775177051316890511348363686187590220237425250142364⟩,
  ⟨193, 112, 8, 7312752382738812707783086532245837719235098453054689671328⟩]

def l24_16 : List (Nat × Nat) := []

theorem a24_16 : (g24_16).all (G33.approved 24 16 11) = true := by decide +kernel

theorem s24_16_0 : G33.spanB (G33.checked g24_16 l24_16) 0 128 = true := by decide +kernel

theorem s24_16_128 : G33.spanB (G33.checked g24_16 l24_16) 128 128 = true := by decide +kernel

theorem s24_16_256 : G33.spanB (G33.checked g24_16 l24_16) 256 128 = true := by decide +kernel

theorem s24_16_384 : G33.spanB (G33.checked g24_16 l24_16) 384 128 = true := by decide +kernel

theorem s24_16_512 : G33.spanB (G33.checked g24_16 l24_16) 512 128 = true := by decide +kernel

theorem s24_16_640 : G33.spanB (G33.checked g24_16 l24_16) 640 128 = true := by decide +kernel

theorem s24_16_768 : G33.spanB (G33.checked g24_16 l24_16) 768 128 = true := by decide +kernel

theorem s24_16_896 : G33.spanB (G33.checked g24_16 l24_16) 896 128 = true := by decide +kernel

theorem s24_16_1024 : G33.spanB (G33.checked g24_16 l24_16) 1024 128 = true := by decide +kernel

theorem s24_16_1152 : G33.spanB (G33.checked g24_16 l24_16) 1152 128 = true := by decide +kernel

theorem s24_16_1280 : G33.spanB (G33.checked g24_16 l24_16) 1280 128 = true := by decide +kernel

theorem s24_16_1408 : G33.spanB (G33.checked g24_16 l24_16) 1408 128 = true := by decide +kernel

theorem s24_16_1536 : G33.spanB (G33.checked g24_16 l24_16) 1536 128 = true := by decide +kernel

theorem e24_16 : ∀ j, j < 1664 → G33.checked g24_16 l24_16 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s24_16_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s24_16_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s24_16_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s24_16_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s24_16_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s24_16_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s24_16_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s24_16_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s24_16_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s24_16_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s24_16_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s24_16_1408 (by omega) (by omega)
  exact G33.readSpan s24_16_1536 (by omega) (by omega)

theorem shut24_16 : G33.Shut 11 (24, 16) :=
  G33.finish (G33.packCert g24_16 a24_16 e24_16) (by
    intro t ht
    simp [l24_16] at ht)

def g24_17 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 38836324496⟩,
  ⟨37, 31, 10, 51666259040⟩,
  ⟨61, 11, 9, 1337717523566825613⟩,
  ⟨61, 50, 9, 669374406688763217⟩,
  ⟨73, 27, 9, 3394617775697303962242⟩,
  ⟨73, 46, 9, 4209976859513008951333⟩,
  ⟨97, 22, 9, 333780288764204729065763844⟩,
  ⟨97, 75, 9, 40869362154748009321844787276⟩,
  ⟨109, 33, 8, 46220039428172553364249499969042⟩,
  ⟨109, 76, 8, 83670597992894213152881155074425⟩,
  ⟨157, 28, 8, 85664187336782294103337352207290614644667453515⟩,
  ⟨157, 129, 8, 2677516908446715109978901400375893145193358808⟩,
  ⟨181, 19, 8, 677631818506780910068673105407840271305851514321484314⟩,
  ⟨181, 162, 8, 100605586157071638185616472155404489214421919334400⟩,
  ⟨193, 81, 8, 4156896676767008071043589015755370354732020229126230377⟩,
  ⟨193, 112, 8, 8294680119785103068956489649290137098925028446906723801350⟩,
  ⟨229, 107, 7, 107955029854794546534065836838454139780663947108693898516925368744977⟩]

def l24_17 : List (Nat × Nat) := []

theorem a24_17 : (g24_17).all (G33.approved 24 17 11) = true := by decide +kernel

theorem s24_17_0 : G33.spanB (G33.checked g24_17 l24_17) 0 128 = true := by decide +kernel

theorem s24_17_128 : G33.spanB (G33.checked g24_17 l24_17) 128 128 = true := by decide +kernel

theorem s24_17_256 : G33.spanB (G33.checked g24_17 l24_17) 256 128 = true := by decide +kernel

theorem s24_17_384 : G33.spanB (G33.checked g24_17 l24_17) 384 128 = true := by decide +kernel

theorem s24_17_512 : G33.spanB (G33.checked g24_17 l24_17) 512 128 = true := by decide +kernel

theorem s24_17_640 : G33.spanB (G33.checked g24_17 l24_17) 640 128 = true := by decide +kernel

theorem s24_17_768 : G33.spanB (G33.checked g24_17 l24_17) 768 128 = true := by decide +kernel

theorem s24_17_896 : G33.spanB (G33.checked g24_17 l24_17) 896 128 = true := by decide +kernel

theorem s24_17_1024 : G33.spanB (G33.checked g24_17 l24_17) 1024 128 = true := by decide +kernel

theorem s24_17_1152 : G33.spanB (G33.checked g24_17 l24_17) 1152 128 = true := by decide +kernel

theorem s24_17_1280 : G33.spanB (G33.checked g24_17 l24_17) 1280 128 = true := by decide +kernel

theorem s24_17_1408 : G33.spanB (G33.checked g24_17 l24_17) 1408 128 = true := by decide +kernel

theorem s24_17_1536 : G33.spanB (G33.checked g24_17 l24_17) 1536 128 = true := by decide +kernel

theorem e24_17 : ∀ j, j < 1664 → G33.checked g24_17 l24_17 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s24_17_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s24_17_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s24_17_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s24_17_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s24_17_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s24_17_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s24_17_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s24_17_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s24_17_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s24_17_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s24_17_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s24_17_1408 (by omega) (by omega)
  exact G33.readSpan s24_17_1536 (by omega) (by omega)

theorem shut24_17 : G33.Shut 11 (24, 17) :=
  G33.finish (G33.packCert g24_17 a24_17 e24_17) (by
    intro t ht
    simp [l24_17] at ht)

def g24_18 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 996165284⟩,
  ⟨37, 31, 10, 43420090939⟩,
  ⟨61, 11, 9, 1229485310019217672⟩,
  ⟨61, 50, 9, 1000934938590421703⟩,
  ⟨73, 27, 9, 5368146953049295984401⟩,
  ⟨73, 46, 9, 1192342709014253619257⟩,
  ⟨97, 22, 9, 56964747322276977756544207374⟩,
  ⟨97, 75, 9, 1559541798184799316178179944⟩,
  ⟨109, 33, 8, 387026203330745492358455927798⟩,
  ⟨109, 76, 8, 336244874813032752188755113214258⟩,
  ⟨157, 28, 8, 91433243333327859349338779594141128568107307542⟩,
  ⟨157, 129, 8, 12335908458045321267815582980605774743510452242⟩,
  ⟨181, 19, 8, 1749781751203194839966020213955963375300006446606870536⟩,
  ⟨181, 162, 8, 247933682855075169183889267918197221838970172706763564⟩,
  ⟨193, 81, 8, 332585480859667782587200886657650396281003204464527810672⟩,
  ⟨193, 112, 8, 1576172103420878848821837724725813251081237255117873371136⟩,
  ⟨229, 107, 7, 59610555609756551457200371760917665067790961360725042580382378126368⟩,
  ⟨229, 122, 7, 7626280668543138436376631321712689842443552200961788134460961686276⟩]

def l24_18 : List (Nat × Nat) := []

theorem a24_18 : (g24_18).all (G33.approved 24 18 11) = true := by decide +kernel

theorem s24_18_0 : G33.spanB (G33.checked g24_18 l24_18) 0 128 = true := by decide +kernel

theorem s24_18_128 : G33.spanB (G33.checked g24_18 l24_18) 128 128 = true := by decide +kernel

theorem s24_18_256 : G33.spanB (G33.checked g24_18 l24_18) 256 128 = true := by decide +kernel

theorem s24_18_384 : G33.spanB (G33.checked g24_18 l24_18) 384 128 = true := by decide +kernel

theorem s24_18_512 : G33.spanB (G33.checked g24_18 l24_18) 512 128 = true := by decide +kernel

theorem s24_18_640 : G33.spanB (G33.checked g24_18 l24_18) 640 128 = true := by decide +kernel

theorem s24_18_768 : G33.spanB (G33.checked g24_18 l24_18) 768 128 = true := by decide +kernel

theorem s24_18_896 : G33.spanB (G33.checked g24_18 l24_18) 896 128 = true := by decide +kernel

theorem s24_18_1024 : G33.spanB (G33.checked g24_18 l24_18) 1024 128 = true := by decide +kernel

theorem s24_18_1152 : G33.spanB (G33.checked g24_18 l24_18) 1152 128 = true := by decide +kernel

theorem s24_18_1280 : G33.spanB (G33.checked g24_18 l24_18) 1280 128 = true := by decide +kernel

theorem s24_18_1408 : G33.spanB (G33.checked g24_18 l24_18) 1408 128 = true := by decide +kernel

theorem s24_18_1536 : G33.spanB (G33.checked g24_18 l24_18) 1536 128 = true := by decide +kernel

theorem e24_18 : ∀ j, j < 1664 → G33.checked g24_18 l24_18 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s24_18_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s24_18_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s24_18_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s24_18_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s24_18_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s24_18_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s24_18_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s24_18_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s24_18_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s24_18_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s24_18_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s24_18_1408 (by omega) (by omega)
  exact G33.readSpan s24_18_1536 (by omega) (by omega)

theorem shut24_18 : G33.Shut 11 (24, 18) :=
  G33.finish (G33.packCert g24_18 a24_18 e24_18) (by
    intro t ht
    simp [l24_18] at ht)

def g24_19 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 43420090939⟩,
  ⟨37, 31, 10, 996165284⟩,
  ⟨61, 11, 9, 951009107527985⟩,
  ⟨61, 50, 9, 1762044358076399688⟩,
  ⟨73, 27, 9, 7683623140011668966528⟩,
  ⟨73, 46, 9, 8047464833799917815169⟩,
  ⟨97, 22, 9, 95143076018432509207541579824⟩,
  ⟨97, 75, 9, 11535575195864282903063429448⟩,
  ⟨109, 33, 8, 7731163579137463670203572158854⟩,
  ⟨109, 76, 8, 208081685603178895503005664149520⟩,
  ⟨157, 28, 8, 3083814231669728481155921124055361615852212268⟩,
  ⟨157, 129, 8, 23577898658192290303371751937575595535014934064⟩,
  ⟨181, 19, 8, 1538644023625034627948257590240039737542708164906225670⟩,
  ⟨181, 162, 8, 1294394507526691082372975998181775337795730309643044631⟩,
  ⟨193, 81, 8, 5232823652585093364371265604761155913190632262439113232386⟩,
  ⟨193, 112, 8, 3940070286545516874588271057858201045778519806259726059573⟩]

def l24_19 : List (Nat × Nat) := []

theorem a24_19 : (g24_19).all (G33.approved 24 19 11) = true := by decide +kernel

theorem s24_19_0 : G33.spanB (G33.checked g24_19 l24_19) 0 128 = true := by decide +kernel

theorem s24_19_128 : G33.spanB (G33.checked g24_19 l24_19) 128 128 = true := by decide +kernel

theorem s24_19_256 : G33.spanB (G33.checked g24_19 l24_19) 256 128 = true := by decide +kernel

theorem s24_19_384 : G33.spanB (G33.checked g24_19 l24_19) 384 128 = true := by decide +kernel

theorem s24_19_512 : G33.spanB (G33.checked g24_19 l24_19) 512 128 = true := by decide +kernel

theorem s24_19_640 : G33.spanB (G33.checked g24_19 l24_19) 640 128 = true := by decide +kernel

theorem s24_19_768 : G33.spanB (G33.checked g24_19 l24_19) 768 128 = true := by decide +kernel

theorem s24_19_896 : G33.spanB (G33.checked g24_19 l24_19) 896 128 = true := by decide +kernel

theorem s24_19_1024 : G33.spanB (G33.checked g24_19 l24_19) 1024 128 = true := by decide +kernel

theorem s24_19_1152 : G33.spanB (G33.checked g24_19 l24_19) 1152 128 = true := by decide +kernel

theorem s24_19_1280 : G33.spanB (G33.checked g24_19 l24_19) 1280 128 = true := by decide +kernel

theorem s24_19_1408 : G33.spanB (G33.checked g24_19 l24_19) 1408 128 = true := by decide +kernel

theorem s24_19_1536 : G33.spanB (G33.checked g24_19 l24_19) 1536 128 = true := by decide +kernel

theorem e24_19 : ∀ j, j < 1664 → G33.checked g24_19 l24_19 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s24_19_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s24_19_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s24_19_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s24_19_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s24_19_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s24_19_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s24_19_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s24_19_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s24_19_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s24_19_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s24_19_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s24_19_1408 (by omega) (by omega)
  exact G33.readSpan s24_19_1536 (by omega) (by omega)

theorem shut24_19 : G33.Shut 11 (24, 19) :=
  G33.finish (G33.packCert g24_19 a24_19 e24_19) (by
    intro t ht
    simp [l24_19] at ht)

def g24_20 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 51666259040⟩,
  ⟨37, 31, 10, 38836324496⟩,
  ⟨61, 11, 9, 1455791217086302987⟩,
  ⟨61, 50, 9, 217268926794037552⟩,
  ⟨73, 27, 9, 907479021627943821580⟩,
  ⟨73, 46, 9, 8414237359592412046628⟩,
  ⟨97, 22, 9, 20631850488791403607442564644⟩,
  ⟨97, 75, 9, 120985367535822317944806848523⟩,
  ⟨109, 33, 8, 206205250904079884900161323837448⟩,
  ⟨109, 76, 8, 14619146703561740464892956135684⟩,
  ⟨157, 28, 8, 58829742289168403729764340211618335530388853776⟩,
  ⟨157, 129, 8, 91369028157276952060221222706845946505831828481⟩,
  ⟨181, 19, 8, 829983118426033496467124721666344907769751850217588705⟩,
  ⟨181, 162, 8, 2881551553454205597513931913110331792572468116584430745⟩,
  ⟨193, 81, 8, 198460160230098384491853512105580275451547989475601853826⟩,
  ⟨193, 112, 8, 9746779490142104295258355084694100984089053304021805834266⟩,
  ⟨229, 107, 7, 648307783464355114741448415638550939972918756465299439594877996894360⟩,
  ⟨229, 122, 7, 597333945698064759760169899353636903089620030845610239827200272982044⟩,
  ⟨241, 64, 7, 126088160941443324264516055290651650713284144364448615044220940956885196⟩,
  ⟨241, 177, 7, 125202236179953641452157807497114803652165182723504295819798239810196264⟩,
  ⟨277, 60, 7, 15688818982597874364124041625166458617195095580229834559158376420469447709330805942⟩,
  ⟨277, 217, 7, 32389389730684914434210712755762468910623716322344596444654583560125771794047266920⟩,
  ⟨313, 25, 7, 1241702390246593988272254926310957799708525050206811339174682144633835773051596958701610588724⟩,
  ⟨313, 288, 7, 9682689095656001364151424471294549092502653664286486105189458445245563279272997341776073215329⟩]

def l24_20 : List (Nat × Nat) := []

theorem a24_20 : (g24_20).all (G33.approved 24 20 11) = true := by decide +kernel

theorem s24_20_0 : G33.spanB (G33.checked g24_20 l24_20) 0 128 = true := by decide +kernel

theorem s24_20_128 : G33.spanB (G33.checked g24_20 l24_20) 128 128 = true := by decide +kernel

theorem s24_20_256 : G33.spanB (G33.checked g24_20 l24_20) 256 128 = true := by decide +kernel

theorem s24_20_384 : G33.spanB (G33.checked g24_20 l24_20) 384 128 = true := by decide +kernel

theorem s24_20_512 : G33.spanB (G33.checked g24_20 l24_20) 512 128 = true := by decide +kernel

theorem s24_20_640 : G33.spanB (G33.checked g24_20 l24_20) 640 128 = true := by decide +kernel

theorem s24_20_768 : G33.spanB (G33.checked g24_20 l24_20) 768 128 = true := by decide +kernel

theorem s24_20_896 : G33.spanB (G33.checked g24_20 l24_20) 896 128 = true := by decide +kernel

theorem s24_20_1024 : G33.spanB (G33.checked g24_20 l24_20) 1024 128 = true := by decide +kernel

theorem s24_20_1152 : G33.spanB (G33.checked g24_20 l24_20) 1152 128 = true := by decide +kernel

theorem s24_20_1280 : G33.spanB (G33.checked g24_20 l24_20) 1280 128 = true := by decide +kernel

theorem s24_20_1408 : G33.spanB (G33.checked g24_20 l24_20) 1408 128 = true := by decide +kernel

theorem s24_20_1536 : G33.spanB (G33.checked g24_20 l24_20) 1536 128 = true := by decide +kernel

theorem e24_20 : ∀ j, j < 1664 → G33.checked g24_20 l24_20 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s24_20_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s24_20_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s24_20_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s24_20_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s24_20_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s24_20_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s24_20_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s24_20_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s24_20_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s24_20_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s24_20_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s24_20_1408 (by omega) (by omega)
  exact G33.readSpan s24_20_1536 (by omega) (by omega)

theorem shut24_20 : G33.Shut 11 (24, 20) :=
  G33.finish (G33.packCert g24_20 a24_20 e24_20) (by
    intro t ht
    simp [l24_20] at ht)

def g24_21 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 112495597832⟩,
  ⟨37, 31, 10, 68766995050⟩,
  ⟨61, 11, 9, 226451025463193601⟩,
  ⟨61, 50, 9, 541141263267657367⟩,
  ⟨73, 27, 9, 1372442859284095565859⟩,
  ⟨73, 46, 9, 8875507814470579791106⟩,
  ⟨97, 22, 9, 75573892214834200191837556003⟩,
  ⟨97, 75, 9, 79315319644837829467618476325⟩,
  ⟨109, 33, 8, 506501370916866443328265730147665⟩,
  ⟨109, 76, 8, 46933154005087037193667078863360⟩,
  ⟨157, 28, 8, 137440301310598031240919040705824330992325231061⟩,
  ⟨157, 129, 8, 7151518743067414080748117942457207133752035137⟩,
  ⟨181, 19, 8, 24988756246849090777736397533163361998864852236485126⟩,
  ⟨181, 162, 8, 414319820551454278409494391636969083190307394575733300⟩,
  ⟨193, 81, 8, 886069970556479719227245109326580424816140559423462554688⟩,
  ⟨193, 112, 8, 3630875021863926529079486768605214669053063742394415876171⟩,
  ⟨229, 107, 7, 28901707326676171625139627027838054641217925446603807332498768333828⟩,
  ⟨229, 122, 7, 404413071611395505026973607130254922675040906759872350575281939793446⟩]

def l24_21 : List (Nat × Nat) := []

theorem a24_21 : (g24_21).all (G33.approved 24 21 11) = true := by decide +kernel

theorem s24_21_0 : G33.spanB (G33.checked g24_21 l24_21) 0 128 = true := by decide +kernel

theorem s24_21_128 : G33.spanB (G33.checked g24_21 l24_21) 128 128 = true := by decide +kernel

theorem s24_21_256 : G33.spanB (G33.checked g24_21 l24_21) 256 128 = true := by decide +kernel

theorem s24_21_384 : G33.spanB (G33.checked g24_21 l24_21) 384 128 = true := by decide +kernel

theorem s24_21_512 : G33.spanB (G33.checked g24_21 l24_21) 512 128 = true := by decide +kernel

theorem s24_21_640 : G33.spanB (G33.checked g24_21 l24_21) 640 128 = true := by decide +kernel

theorem s24_21_768 : G33.spanB (G33.checked g24_21 l24_21) 768 128 = true := by decide +kernel

theorem s24_21_896 : G33.spanB (G33.checked g24_21 l24_21) 896 128 = true := by decide +kernel

theorem s24_21_1024 : G33.spanB (G33.checked g24_21 l24_21) 1024 128 = true := by decide +kernel

theorem s24_21_1152 : G33.spanB (G33.checked g24_21 l24_21) 1152 128 = true := by decide +kernel

theorem s24_21_1280 : G33.spanB (G33.checked g24_21 l24_21) 1280 128 = true := by decide +kernel

theorem s24_21_1408 : G33.spanB (G33.checked g24_21 l24_21) 1408 128 = true := by decide +kernel

theorem s24_21_1536 : G33.spanB (G33.checked g24_21 l24_21) 1536 128 = true := by decide +kernel

theorem e24_21 : ∀ j, j < 1664 → G33.checked g24_21 l24_21 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s24_21_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s24_21_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s24_21_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s24_21_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s24_21_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s24_21_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s24_21_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s24_21_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s24_21_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s24_21_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s24_21_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s24_21_1408 (by omega) (by omega)
  exact G33.readSpan s24_21_1536 (by omega) (by omega)

theorem shut24_21 : G33.Shut 11 (24, 21) :=
  G33.finish (G33.packCert g24_21 a24_21 e24_21) (by
    intro t ht
    simp [l24_21] at ht)

end QEG
